"""Reproducible benchmark and offline LLM experiment workflows."""

import ast
from collections import Counter, defaultdict
from dataclasses import asdict

import z3

from .cases import Case, PRACTICAL, Family, cases
from .consistency import analyze_contract, check_staging
from .engine import Limits, audit, check_output_uniqueness, repair
from .language import InputError, Problem, expression, parse


def review_imported_spec(family: Family, pre: str, post: str, limits=Limits()):
    """Stage-check an LLM-proposed contract against the frozen family precondition.

    This is the first hook in the LLM import path: reject silent precondition
    changes and trivial posts before the spec enters the corpus.
    """
    if not isinstance(pre, str) or not isinstance(post, str):
        raise InputError("imported specs need string pre and post fields")
    problem = Problem.from_source(family.reference, family.pre, post)
    staging = check_staging(family.pre, pre, post, problem, limits.solver_timeout_ms)
    return {
        "status": "accepted" if staging.ok else "rejected",
        "staging": asdict(staging),
        "frozen_pre": family.pre,
        "proposed_pre": pre,
        "proposed_post": post,
    }


def verify(formula, timeout_ms):
    """Classify the existence of a counterexample for an evaluation check."""
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    solver.add(formula)
    verdict = solver.check()
    if verdict == z3.unknown:
        return "unknown"
    return "counterexample" if verdict == z3.sat else "proved"


def problem_for(case, post=None):
    return Problem.from_source(case.family.reference, case.family.pre,
                               case.post if post is None else post)


def practical_families():
    return {family.reference.split("(")[0].removeprefix("def "): family for family in PRACTICAL}


def corpus(external=(), limits=Limits()):
    entries = {case.id: case for case in cases()}
    practical = practical_families()
    for row in external:
        if not isinstance(row, dict):
            raise InputError("each model spec must be a JSON object")
        name, pre, post = row.get("id"), row.get("pre"), row.get("post")
        if not isinstance(name, str) or name not in practical:
            raise InputError(f"unknown specification prompt ID {name!r}")
        family = practical[name]
        if not isinstance(post, str):
            raise InputError(f"{name}: provide a postcondition string")
        review = review_imported_spec(family, pre if isinstance(pre, str) else "", post, limits)
        if review["status"] != "accepted":
            issues = review["staging"]["detail"].get("issues", [])
            raise InputError(f"{name}: imported spec failed staging ({', '.join(issues) or 'rejected'})")
        case = Case(f"{name}-external", "llm_generated", family, post)
        if case.id in entries:
            raise InputError(f"duplicate external specification {name!r}")
        entries[case.id] = case
    return entries


def witnesses_in(round_, problem, timeout):
    candidates, checks = [], []
    for witness in round_.witnesses:
        alternative = expression(parse(witness.expression, "eval").body, problem.inputs)
        candidates.append(alternative)
        model_matches = (
            problem.at(problem.precondition.value, witness.inputs)
            and problem.at(problem.reference.value, witness.inputs) == witness.reference_output
            and problem.at(alternative.value, witness.inputs) == witness.alternative_output
            and witness.reference_output != witness.alternative_output
        )
        check = verify(z3.And(problem.precondition.value, z3.Not(problem.accepts(alternative))), timeout)
        checks.append(check if model_matches else "bad_evidence")
    return candidates, checks


def held_out(initial, strengthened, alternatives, mutants, timeout):
    header = initial.source.splitlines()[0]
    cases = []
    for text in mutants:
        mutant = initial.candidate(f"{header}\n    return {text}")
        pre = initial.precondition.value
        disagreement = z3.Or(z3.Not(mutant.defined), mutant.value != initial.reference.value)
        if verify(z3.And(pre, disagreement), timeout) != "counterexample":
            continue
        known = [verify(z3.And(pre, z3.Or(z3.Not(mutant.defined), mutant.value != alternative.value)),
                        timeout) for alternative in alternatives]
        if any(verdict != "counterexample" for verdict in known):
            continue
        cases.append({
            "expression": text,
            "original": verify(z3.And(pre, z3.Not(initial.accepts(mutant))), timeout),
            "strengthened": verify(z3.And(pre, z3.Not(strengthened.accepts(mutant))), timeout),
        })
    return cases


def benchmark_case(case, limits):
    problem = problem_for(case)
    strategies = (
        ("baseline", lambda: audit(problem, "baseline", limits)),
        ("cegis", lambda: audit(problem, "cegis", limits)),
        ("extended_audit", lambda: audit(problem, "extended", limits)),
        ("extended_repair", lambda: repair(problem, limits, mutants=case.family.mutants)),
    )
    rows = []
    for strategy, run in strategies:
        report = run()
        current = problem
        seen, checks, repair_checks = [], [], []
        for round_ in report.rounds:
            witnesses, validation = witnesses_in(round_, current, limits.solver_timeout_ms)
            seen.extend(witnesses)
            checks.extend(validation)
            if round_.repair:
                current = problem_for(case, f"({current.post_text}) and ({round_.repair.predicate})")
                repair_checks.append(verify(z3.And(current.precondition.value,
                                                   z3.Not(current.accepts(current.reference))),
                                            limits.solver_timeout_ms))
        mutants = (held_out(problem, current, seen, case.family.mutants, limits.solver_timeout_ms)
                   if strategy == "extended_repair" and report.failure is None else [])
        row = {
            "case": case.id, "category": case.category, "strategy": strategy, "status": report.status,
            **asdict(report.metrics),
            "witnesses": len(checks), "verified_witnesses": checks.count("proved"),
            "unconfirmed_witnesses": checks.count("unknown"),
            "repair_count": len(report.repairs), "verified_repairs": repair_checks.count("proved"),
            "repair_sizes": [step.size for step in report.repairs],
            "held_out": mutants,
            "held_out_rejected_original": sum(m["original"] == "counterexample" for m in mutants),
            "held_out_rejected_after": sum(m["strengthened"] == "counterexample" for m in mutants),
            "held_out_newly_rejected": sum(m["original"] == "proved" and m["strengthened"] == "counterexample"
                                          for m in mutants),
        }
        if strategy == "extended_repair":
            original = check_output_uniqueness(problem, limits)
            strengthened = original if current is problem else check_output_uniqueness(current, limits)
            row["output_uniqueness"] = {
                "original": asdict(original),
                "strengthened": asdict(strengthened),
            }
            original_consistency = analyze_contract(
                problem, tests=case.family.tests, mutants=case.family.mutants, limits=limits,
                frozen_pre=case.family.pre, proposed_pre=problem.pre_text, proposed_post=problem.post_text,
            )
            strengthened_consistency = (
                original_consistency if current is problem
                else analyze_contract(
                    current, tests=case.family.tests, mutants=case.family.mutants, limits=limits,
                    frozen_pre=case.family.pre, proposed_pre=current.pre_text, proposed_post=current.post_text,
                )
            )
            row["consistency"] = {
                "original": original_consistency.as_dict(),
                "strengthened": strengthened_consistency.as_dict(),
            }
        rows.append(row)
    return rows


def benchmark(entries, limits):
    rows = [row for case in entries for row in benchmark_case(case, limits)]
    groups = defaultdict(list)
    for row in rows:
        groups[row["strategy"]].append(row)
    summary = {}
    for strategy, group in groups.items():
        repairable = [row for row in group if row["witnesses"]] if strategy == "extended_repair" else []
        summary[strategy] = {
            "cases": len(group),
            **{field: sum(row[field] for row in group) for field in (
                "seconds", "generated_terms", "program_candidates", "predicate_candidates", "solver_calls",
                "witnesses", "verified_witnesses", "unconfirmed_witnesses", "repair_count", "verified_repairs",
                "held_out_rejected_original", "held_out_rejected_after", "held_out_newly_rejected",
            )},
            "bounded_exhaustions": sum(row["status"] in ("exhausted", "bounded_complete") for row in group),
            "resource_stops": sum(row["status"] in (
                "term_limit", "solver_call_limit", "predicate_limit", "round_limit", "time_limit", "solver_unknown"
            ) for row in group),
            "held_out_checked": sum(len(row["held_out"]) for row in group),
            "repair_success_rate": (sum(bool(row["verified_repairs"]) for row in repairable) / len(repairable)
                                    if repairable else None),
            "bounded_repair_rate": (sum(row["status"] == "bounded_complete" for row in repairable) / len(repairable)
                                    if repairable else None),
        }
        if strategy == "extended_repair":
            checks = [row["output_uniqueness"] for row in group]
            summary[strategy]["output_uniqueness"] = {
                variant: dict(Counter(check[variant]["status"] for check in checks))
                for variant in ("original", "strengthened")
            }
            consistency = [row["consistency"] for row in group]
            summary[strategy]["consistency"] = {
                variant: {
                    "consistent": sum(item[variant]["status"] == "consistent" for item in consistency),
                    "inconsistent": sum(item[variant]["status"] == "inconsistent" for item in consistency),
                    "invalid_reference": sum(item[variant]["status"] == "invalid_reference" for item in consistency),
                }
                for variant in ("original", "strengthened")
            }
            summary[strategy]["spec_source_comparison"] = _spec_source_comparison(group)
    return {"limits": asdict(limits), "summary": summary, "cases": rows}


def _spec_source_comparison(rows):
    """Compare handwritten weakened specs vs LLM-generated ones in the summary."""
    buckets = {"weakened": [], "llm_generated": []}
    for row in rows:
        if row["category"] in buckets:
            buckets[row["category"]].append(row)

    def summarize(group):
        if not group:
            return {"cases": 0}
        original = [row["consistency"]["original"]["status"] for row in group]
        strengthened = [row["consistency"]["strengthened"]["status"] for row in group]
        uniqueness = [row["output_uniqueness"]["original"]["status"] for row in group]
        return {
            "cases": len(group),
            "consistency_rate": original.count("consistent") / len(group),
            "inconsistency_rate": original.count("inconsistent") / len(group),
            "unique_rate": uniqueness.count("unique") / len(group),
            "strengthened_consistency_rate": strengthened.count("consistent") / len(group),
            "avg_repair_count": sum(row["repair_count"] for row in group) / len(group),
            "bounded_repair_rate": (
                sum(row["status"] == "bounded_complete" for row in group) / len(group)
            ),
        }

    weakened = summarize(buckets["weakened"])
    llm = summarize(buckets["llm_generated"])
    delta = None
    if weakened["cases"] and llm["cases"]:
        delta = {
            "consistency_rate": llm["consistency_rate"] - weakened["consistency_rate"],
            "unique_rate": llm["unique_rate"] - weakened["unique_rate"],
            "avg_repair_count": llm["avg_repair_count"] - weakened["avg_repair_count"],
            "strengthened_consistency_rate": (
                llm["strengthened_consistency_rate"] - weakened["strengthened_consistency_rate"]
            ),
        }
    return {"weakened": weakened, "llm_generated": llm, "llm_minus_weakened": delta}


def spec_prompts():
    return [{
        "id": name,
        "prompt": (
            f"Write a formal postcondition for this function. Return one JSON object with "
            f'id "{name}", pre exactly "{family.pre}", and a Boolean Python expression in post. '
            "Use parameter names and result for the output. Use only integer/Boolean literals, "
            "arithmetic, comparisons, Boolean operators and conditional expressions.\n\n"
            f"{family.reference}"
        ),
    } for name, family in practical_families().items()]


def code_prompts(entries, limits):
    result = []
    for case in entries:
        problem = problem_for(case)
        report = repair(problem, limits)
        if report.failure or not report.repairs:
            continue
        header = ast.unparse(parse(problem.source).body[0].args)
        output = "bool" if z3.is_bool(problem.output) else "int"
        for variant, post in (("original", problem.post_text), ("repaired", report.strengthened_postcondition)):
            result.append({
                "case_id": case.id, "variant": variant, "repair_status": report.status,
                "prompt": (
                    f"Implement def {problem.name}({header}) -> {output} in Python. "
                    "Return only one annotated function. Use integer/Boolean operations, assignments, "
                    "conditionals and returns. Do not use calls, imports or loops. "
                    "The precondition describes legal inputs. In the postcondition, result is the function output.\n"
                    f"Precondition: {problem.pre_text}\nPostcondition: {post}"
                ),
            })
    return result


def audit_specs_for_entries(entries, limits=Limits()):
    """Run consistency (including staging) on each case used by an LLM experiment."""
    reports = {}
    for case_id, case in entries.items():
        problem = problem_for(case)
        report = analyze_contract(
            problem,
            tests=case.family.tests,
            mutants=case.family.mutants,
            limits=limits,
            frozen_pre=case.family.pre,
            proposed_pre=case.family.pre,
            proposed_post=case.post,
        )
        reports[case_id] = report.as_dict()
    return reports


def score_code(samples, entries, limits=Limits()):
    rows, pairs = [], defaultdict(dict)
    for sample in samples:
        if not isinstance(sample, dict):
            raise InputError("each code sample must be a JSON object")
        case_id, variant, source = (sample.get(field) for field in ("case_id", "variant", "source"))
        model, trial = sample.get("model"), sample.get("sample", 1)
        if (not isinstance(case_id, str) or case_id not in entries or variant not in ("original", "repaired")
                or not isinstance(source, str) or not isinstance(model, str) or not model
                or type(trial) is not int or trial < 1):
            raise InputError("code samples need case_id, variant, source, model and an optional positive sample number")
        key = model, case_id, trial
        if variant in pairs[key]:
            raise InputError(f"duplicate {variant} sample for {key}")
        case = entries[case_id]
        problem = problem_for(case)
        row = {"case_id": case_id, "variant": variant, "model": model, "sample": trial,
               "passed": 0, "total": len(case.family.tests), "error": None}
        try:
            candidate = problem.candidate(source)
            for args, expected in case.family.tests:
                inputs = dict(zip(problem.inputs, args))
                if problem.at(candidate.defined, inputs) and problem.at(candidate.value, inputs) == expected:
                    row["passed"] += 1
        except InputError as exc:
            row["error"] = str(exc)
        pairs[key][variant] = row
        rows.append(row)
    if not pairs:
        raise InputError("provide at least one pair of code samples")
    if any(len(pair) != 2 for pair in pairs.values()):
        raise InputError("each model, case and sample number needs both original and repaired code")
    totals = {}
    for variant in ("original", "repaired"):
        group = [row for row in rows if row["variant"] == variant]
        passed, total = (sum(row[field] for row in group) for field in ("passed", "total"))
        totals[variant] = {"passed_tests": passed, "total_tests": total, "test_pass_rate": passed / total,
                           "all_tests_pass": sum(row["passed"] == row["total"] for row in group)}
    changes = [pair["repaired"]["passed"] - pair["original"]["passed"] for pair in pairs.values()]
    used_ids = sorted({row["case_id"] for row in rows})
    consistency = audit_specs_for_entries({case_id: entries[case_id] for case_id in used_ids}, limits)
    return {"summary": totals, "pairs": len(changes), "improved": sum(n > 0 for n in changes),
            "unchanged": changes.count(0), "regressed": sum(n < 0 for n in changes), "samples": rows,
            "consistency": consistency,
            "consistency_summary": {
                "consistent": sum(report["status"] == "consistent" for report in consistency.values()),
                "inconsistent": sum(report["status"] == "inconsistent" for report in consistency.values()),
                "invalid_reference": sum(report["status"] == "invalid_reference" for report in consistency.values()),
            }}
