"""Independent consistency checks for contracts beyond verifier acceptance.

These checks follow the proposal's Zelkova-style story: a contract that the
reference satisfies can still be too permissive. Positive tests, mutant
rejection, output uniqueness / bounded pin-down, and lightweight staging rules
give evidence that does not rely on a single CEGIS run.
"""

from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field

import z3

from .engine import Budget, Limits, StopSearch, audit, check_output_uniqueness, remember, validate_reference
from .grammar import enumerate_terms
from .language import InputError, Problem, Symbolic, literal


@dataclass(frozen=True)
class CheckItem:
    name: str
    status: str
    detail: dict | None = None

    @property
    def ok(self):
        return self.status in ("pass", "unique", "pinned", "accepted", "skipped")


@dataclass
class ConsistencyReport:
    status: str
    checks: list[CheckItem] = field(default_factory=list)
    output_uniqueness: dict | None = None
    summary: dict = field(default_factory=dict)

    def as_dict(self):
        return {
            "status": self.status,
            "checks": [asdict(item) for item in self.checks],
            "output_uniqueness": self.output_uniqueness,
            "summary": self.summary,
        }


def check_positive_tests(problem: Problem, tests, timeout_ms=500):
    """The postcondition must accept every reference expected output."""
    if not tests:
        return CheckItem("positive_tests", "skipped", {"reason": "no_tests"})
    failures = []
    for args, expected in tests:
        inputs = dict(zip(problem.inputs, args))
        try:
            if not problem.at(problem.precondition.defined, inputs):
                failures.append({"inputs": inputs, "reason": "undefined_precondition"})
                continue
            if not problem.at(problem.precondition.value, inputs):
                failures.append({"inputs": inputs, "reason": "precondition_false"})
                continue
            formula = z3.And(problem.postcondition.defined, problem.postcondition.value)
            substitutions = tuple(
                (symbol, literal(inputs[name])) for name, symbol in problem.inputs.items()
            ) + ((problem.output, literal(expected)),)
            simplified = z3.simplify(z3.substitute(formula, *substitutions))
            if z3.is_true(simplified):
                continue
            if z3.is_false(simplified):
                failures.append({"inputs": inputs, "expected": expected, "reason": "post_rejects_expected"})
                continue
            solver = z3.Solver()
            solver.set(timeout=timeout_ms)
            solver.add(z3.Not(simplified))
            verdict = solver.check()
            if verdict == z3.sat:
                failures.append({"inputs": inputs, "expected": expected, "reason": "post_rejects_expected"})
            elif verdict == z3.unknown:
                failures.append({"inputs": inputs, "expected": expected, "reason": "solver_unknown"})
        except Exception as exc:
            failures.append({"inputs": inputs, "expected": expected, "reason": str(exc)})
    if failures:
        return CheckItem("positive_tests", "fail", {"failures": failures, "total": len(tests)})
    return CheckItem("positive_tests", "pass", {"total": len(tests)})


def check_mutants(problem: Problem, mutants, timeout_ms=500):
    """Incorrect variants that differ from the reference should be rejected by the post."""
    if not mutants:
        return CheckItem("mutant_rejection", "skipped", {"reason": "no_mutants"})
    header = problem.source.splitlines()[0]
    rows = []
    discriminated = 0
    considered = 0
    for text in mutants:
        try:
            mutant = problem.candidate(f"{header}\n    return {text}")
        except InputError as exc:
            rows.append({"expression": text, "status": "unsupported", "detail": str(exc)})
            continue
        pre = problem.precondition.value
        disagreement = z3.Or(z3.Not(mutant.defined), mutant.value != problem.reference.value)
        solver = z3.Solver()
        solver.set(timeout=timeout_ms)
        solver.add(pre, disagreement)
        verdict = solver.check()
        if verdict != z3.sat:
            rows.append({"expression": text, "status": "not_a_mutant" if verdict == z3.unsat else "unknown"})
            continue
        considered += 1
        # Does the post accept this mutant on some legal input where it differs?
        accepts_mutant = problem.accepts(mutant)
        solver = z3.Solver()
        solver.set(timeout=timeout_ms)
        solver.add(pre, disagreement, accepts_mutant)
        allowed = solver.check()
        if allowed == z3.unsat:
            discriminated += 1
            rows.append({"expression": text, "status": "rejected"})
        elif allowed == z3.sat:
            model = solver.model()
            rows.append({
                "expression": text,
                "status": "accepted",
                "inputs": problem.model_input(model),
            })
        else:
            rows.append({"expression": text, "status": "unknown"})
    if considered == 0:
        return CheckItem("mutant_rejection", "skipped", {"rows": rows, "reason": "no_differing_mutants"})
    if any(row["status"] == "accepted" for row in rows):
        status = "fail"
    elif any(row["status"] == "unknown" for row in rows):
        status = "unknown"
    elif discriminated == considered:
        status = "pass"
    else:
        status = "fail"
    return CheckItem("mutant_rejection", status, {
        "considered": considered,
        "discriminated": discriminated,
        "rows": rows,
    })


def check_pin_down(problem: Problem, limits=Limits()):
    """Pin-down: outputs unique under the contract, and no bounded grammar witness."""
    uniqueness = check_output_uniqueness(problem, limits)
    uniqueness_dict = asdict(uniqueness)
    if uniqueness.status == "invalid_reference":
        return CheckItem("pin_down", "fail", {
            "reason": "invalid_reference",
            "output_uniqueness": uniqueness_dict,
        }), uniqueness

    report = audit(problem, mode="extended", limits=limits)
    witnesses = [asdict(w) for round_ in report.rounds for w in round_.witnesses]
    if uniqueness.status == "unique" and not witnesses and report.status in ("exhausted", "bounded_complete"):
        status = "pinned"
    elif uniqueness.status == "unique" and not witnesses:
        status = "pass"
    else:
        status = "fail"
    return CheckItem("pin_down", status, {
        "output_uniqueness": uniqueness.status,
        "bounded_audit_status": report.status,
        "bounded_witnesses": len(witnesses),
        "witnesses": witnesses[:5],
    }), uniqueness


def check_spec_to_code(problem: Problem, tests, limits=Limits()):
    """Clover-style pin-down: synthesize code from the spec alone, compare on tests.

    Candidates are enumerated from the program grammar and kept only if they satisfy
    the contract. If any such program disagrees with the reference expected output on
    a held-out test, the specification does not pin down the intended behavior.
    """
    if not tests:
        return CheckItem("spec_to_code", "skipped", {"reason": "no_tests"})

    test_cases = []
    for args, expected in tests:
        inputs = dict(zip(problem.inputs, args))
        if not problem.at(problem.precondition.defined, inputs):
            return CheckItem("spec_to_code", "fail", {
                "reason": "undefined_precondition_on_test",
                "inputs": inputs,
            })
        if not problem.at(problem.precondition.value, inputs):
            continue
        test_cases.append((inputs, expected))
    if not test_cases:
        return CheckItem("spec_to_code", "skipped", {"reason": "no_tests_under_precondition"})

    budget = Budget(limits)
    examples = [inputs for inputs, _ in test_cases]
    satisfying = 0
    agreeing = 0
    mismatch = None
    stop_status = "exhausted"
    try:
        for term in enumerate_terms(
            problem, limits.constants, limits.program_size, budget.charge_term, canonical=True,
        ):
            budget.metrics.program_candidates += 1
            accepts = problem.accepts(Symbolic(term.expr))
            if any(not problem.at(accepts, inputs) for inputs in examples):
                budget.metrics.sample_rejections += 1
                continue
            model = budget.counterexample(z3.And(problem.precondition.value, z3.Not(accepts)))
            if model is not None:
                remember(examples, problem.model_input(model))
                continue

            satisfying += 1
            disagreements = []
            for inputs, expected in test_cases:
                if not problem.at(Symbolic(term.expr).defined, inputs):
                    disagreements.append({
                        "inputs": inputs,
                        "expected": expected,
                        "reason": "undefined_on_test",
                    })
                    continue
                got = problem.at(term.expr, inputs)
                if got != expected:
                    disagreements.append({
                        "inputs": inputs,
                        "expected": expected,
                        "got": got,
                    })
            if disagreements:
                mismatch = {
                    "expression": term.text,
                    "size": term.size,
                    "disagreements": disagreements,
                }
                stop_status = "mismatch"
                break
            agreeing += 1
    except StopSearch as exc:
        stop_status = exc.status

    if mismatch is not None:
        return CheckItem("spec_to_code", "fail", {
            "status": stop_status,
            "satisfying_programs": satisfying,
            "agreeing_on_tests": agreeing,
            "mismatch": mismatch,
            "metrics": asdict(budget.metrics),
        })
    if stop_status == "exhausted":
        status = "pass"
    else:
        status = "unknown"
    return CheckItem("spec_to_code", status, {
        "status": stop_status,
        "satisfying_programs": satisfying,
        "agreeing_on_tests": agreeing,
        "metrics": asdict(budget.metrics),
    })


def _mentions_result(expression: str) -> bool:
    try:
        tree = ast.parse(expression, mode="eval")
    except SyntaxError:
        return "result" in expression
    return any(isinstance(node, ast.Name) and node.id == "result" for node in ast.walk(tree))


# Soft findings (e.g. result-independent weak posts) are listed in escape_hatches
# but omitted from hard rejects; pin-down / uniqueness cover them.
_HARD_ESCAPE_HATCHES = frozenset({
    "postcondition_syntactic_escape",
    "postcondition_literal_true",
    "postcondition_ignores_result",
    "postcondition_trivial",
})


def detect_escape_hatches(proposed_post: str, candidate: Problem | None = None, timeout_ms=500):
    """Flag syntactic and semantic posts that evade meaningful constraints."""
    findings = []
    normalized = " ".join(proposed_post.strip().lower().split())
    syntactic = {
        "true", "(true)", "not false", "(not false)",
        "result == result", "(result == result)",
        "result != result",
        "1 == 1", "0 == 0", "true or false", "false or true",
    }
    if normalized in syntactic or normalized.startswith("true or ") or normalized.endswith(" or true"):
        findings.append("postcondition_syntactic_escape")
    if normalized in {"true", "(true)"}:
        findings.append("postcondition_literal_true")

    if not _mentions_result(proposed_post):
        findings.append("postcondition_ignores_result")

    if candidate is None:
        return findings

    # Fully trivial: every legal input accepts every defined result.
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    solver.add(candidate.precondition.value, z3.Not(z3.And(
        candidate.postcondition.defined, candidate.postcondition.value
    )))
    if solver.check() == z3.unsat:
        findings.append("postcondition_trivial")

    # Result-independent weak posts (soft): some legal input admits two accepted results.
    other = z3.Const(f"{candidate.output.decl().name()}_alt", candidate.output.sort())
    post_on = lambda value: z3.substitute(
        z3.And(candidate.postcondition.defined, candidate.postcondition.value),
        (candidate.output, value),
    )
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    solver.add(
        candidate.precondition.value,
        post_on(candidate.output),
        post_on(other),
        candidate.output != other,
    )
    if solver.check() == z3.sat and "postcondition_trivial" not in findings:
        findings.append("postcondition_result_independent")
    return findings


def check_staging(frozen_pre: str, proposed_pre: str, proposed_post: str,
                  problem: Problem | None = None, timeout_ms=500):
    """Lightweight anti-cheat: freeze precondition; reject escape-hatch posts."""
    issues = []
    if proposed_pre.strip() != frozen_pre.strip():
        # allow Z3 equivalence if a problem is provided
        equivalent = False
        if problem is not None:
            try:
                other = Problem.from_source(problem.source, proposed_pre, proposed_post)
                solver = z3.Solver()
                solver.set(timeout=timeout_ms)
                solver.add(z3.Xor(problem.precondition.value, other.precondition.value))
                equivalent = solver.check() == z3.unsat
            except InputError as exc:
                issues.append(f"precondition_change:{exc}")
        if not equivalent:
            issues.append("precondition_not_frozen")

    try:
        candidate = Problem.from_source(
            problem.source if problem is not None else "def f() -> int:\n    return 0",
            proposed_pre,
            proposed_post,
        ) if problem is not None else None
    except InputError as exc:
        return CheckItem("staging", "fail", {"issues": [f"invalid_proposed_contract:{exc}"]})

    escape_hatches = detect_escape_hatches(proposed_post, candidate, timeout_ms)
    hard = [tag for tag in escape_hatches if tag in _HARD_ESCAPE_HATCHES]
    issues.extend(hard)

    trivial = bool(hard)
    status = "accepted" if not issues else "fail"
    return CheckItem("staging", status, {
        "frozen_pre": frozen_pre,
        "proposed_pre": proposed_pre,
        "trivial_post": trivial,
        "escape_hatches": escape_hatches,
        "issues": issues,
    })


def analyze_contract(problem: Problem, tests=(), mutants=(), limits=Limits(),
                     frozen_pre: str | None = None, proposed_pre: str | None = None,
                     proposed_post: str | None = None):
    """Run the full consistency suite and return a single report."""
    checks: list[CheckItem] = []
    budget = Budget(limits)
    failure = validate_reference(problem, budget)
    if failure is not None:
        report = ConsistencyReport("invalid_reference", [
            CheckItem("reference", "fail", asdict(failure)),
        ])
        report.summary = {"ok": False, "passed": 0, "failed": 1}
        return report

    checks.append(CheckItem("reference", "pass"))
    checks.append(check_positive_tests(problem, tests, limits.solver_timeout_ms))
    checks.append(check_mutants(problem, mutants, limits.solver_timeout_ms))
    pin_item, uniqueness = check_pin_down(problem, limits)
    checks.append(pin_item)
    checks.append(check_spec_to_code(problem, tests, limits))

    if frozen_pre is not None and proposed_pre is not None and proposed_post is not None:
        checks.append(check_staging(frozen_pre, proposed_pre, proposed_post, problem, limits.solver_timeout_ms))
    elif frozen_pre is not None:
        checks.append(check_staging(frozen_pre, problem.pre_text, problem.post_text, problem, limits.solver_timeout_ms))

    failed = [item for item in checks if item.status in ("fail", "unknown")]
    status = "consistent" if not failed else "inconsistent"
    # uniqueness non_unique alone already makes pin_down fail
    report = ConsistencyReport(
        status=status,
        checks=checks,
        output_uniqueness=asdict(uniqueness),
        summary={
            "ok": not failed,
            "passed": sum(1 for item in checks if item.ok),
            "failed": len(failed),
            "check_names_failed": [item.name for item in failed],
        },
    )
    return report
