"""Command-line interface. Reports print JSON for reproducible comparisons."""

import argparse
import json
import sys
from dataclasses import asdict
from pathlib import Path

from .consistency import analyze_contract
from .engine import Limits, audit, check_output_uniqueness, repair
from .evaluation import benchmark, code_prompts, corpus, score_code, spec_prompts
from .human import format_human
from .language import InputError, Problem


EVALUATION_LIMITS = Limits(program_size=3, predicate_size=7, max_terms=12_000,
                           max_predicates=350, timeout=1.5, solver_timeout_ms=250)


def add_limits(parser, defaults):
    for name in ("program_size", "predicate_size", "max_terms", "max_solver_calls",
                 "max_predicates", "witnesses_per_round", "max_rounds", "timeout", "solver_timeout_ms"):
        value = getattr(defaults, name)
        parser.add_argument("--" + name.replace("_", "-"), type=type(value), default=value,
                            help=f"default: {value}")
    parser.add_argument("--constant", type=int, action="append", dest="constants",
                        help="add an integer terminal to the synthesis grammars (repeatable)")


def limits_from(args):
    values = {name: getattr(args, name) for name in asdict(Limits())}
    values["constants"] = tuple(dict.fromkeys((*Limits().constants, *(values["constants"] or []))))
    return Limits(**values)


def load_json(path):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (ValueError, OSError) as exc:
        raise InputError(f"{path}: {exc}") from exc


def load_list(path):
    value = load_json(path)
    if not isinstance(value, list):
        raise InputError(f"{path}: expected a JSON array")
    return value


def load_problem(path):
    value = load_json(path)
    if not isinstance(value, dict) or "source" not in value:
        raise InputError(f"{path}: expected a JSON object with source, pre and post")
    return Problem.from_source(value["source"], value.get("pre", "True"), value.get("post", "True")), value


def parse_embedded_tests(value):
    tests = value.get("tests", [])
    mutants = value.get("mutants", [])
    if tests is None:
        tests = []
    if mutants is None:
        mutants = []
    if not isinstance(tests, list) or not isinstance(mutants, list):
        raise InputError("tests and mutants must be JSON arrays when present")
    parsed = []
    for item in tests:
        if not (isinstance(item, (list, tuple)) and len(item) == 2 and isinstance(item[0], (list, tuple))):
            raise InputError("each test must be [[args...], expected]")
        parsed.append((tuple(item[0]), item[1]))
    if not all(isinstance(text, str) for text in mutants):
        raise InputError("mutants must be an array of expression strings")
    return parsed, mutants


def selected(entries, ids):
    if ids:
        missing = set(ids) - entries.keys()
        if missing:
            raise InputError(f"unknown benchmark case(s): {', '.join(sorted(missing))}")
        return [entries[id_] for id_ in dict.fromkeys(ids)]
    return list(entries.values())


def add_human_flag(sub):
    sub.add_argument(
        "--human",
        action="store_true",
        help="print a plain-language summary instead of JSON",
    )


def parser():
    cli = argparse.ArgumentParser(description="Audit and repair specifications for loop-free Python")
    commands = cli.add_subparsers(dest="command", required=True)
    for command, help_ in (("audit", "look for alternative implementations"),
                           ("repair", "iteratively strengthen a contract")):
        sub = commands.add_parser(command, help=help_)
        sub.add_argument("case", help="JSON file with source, pre and post")
        if command == "audit":
            sub.add_argument("--mode", choices=("baseline", "cegis", "extended"), default="extended")
        add_human_flag(sub)
        add_limits(sub, Limits())
    check = commands.add_parser("check", help="check whether a contract permits a wrong output")
    check.add_argument("case", help="JSON file with source, pre and post")
    check.add_argument("--timeout", type=float, default=Limits().timeout)
    check.add_argument("--solver-timeout-ms", type=int, default=Limits().solver_timeout_ms)
    add_human_flag(check)
    consistency = commands.add_parser(
        "consistency",
        help="run positive, mutant, pin-down and staging checks on a contract",
    )
    consistency.add_argument("case", nargs="?", help="JSON file with source, pre and post")
    consistency.add_argument("--case-id", help="benchmark case ID from the bundled corpus")
    consistency.add_argument("--frozen-pre", help="frozen precondition for staging (default: case pre)")
    consistency.add_argument("--proposed-pre", help="proposed precondition to stage-check")
    consistency.add_argument("--proposed-post", help="proposed postcondition to stage-check")
    add_human_flag(consistency)
    add_limits(consistency, EVALUATION_LIMITS)
    for command, help_ in (
        ("benchmark", "compare search and repair on the benchmark suite"),
        ("llm-code-prompts", "export paired implementation prompts for cases with repairs"),
    ):
        sub = commands.add_parser(command, help=help_)
        sub.add_argument("--case", action="append", help="benchmark case ID (repeatable, default: all)")
        sub.add_argument("--llm-specs", help="optional JSON array of external model contracts")
        add_limits(sub, EVALUATION_LIMITS)
    commands.add_parser("cases", help="list bundled benchmark case IDs")
    commands.add_parser("llm-spec-prompts", help="export practical-function contract prompts")
    score = commands.add_parser("llm-score", help="score paired model implementations using independent test cases")
    score.add_argument("samples", help="JSON array with case_id, variant, source, model and optional sample number")
    score.add_argument("--llm-specs", help="same optional external-contract array used to prepare the prompts")
    add_limits(score, EVALUATION_LIMITS)
    return cli


def main(argv=None):
    args = parser().parse_args(argv)
    exit_code = 0
    try:
        if args.command == "check":
            limits = Limits(timeout=args.timeout, solver_timeout_ms=args.solver_timeout_ms)
            problem, _ = load_problem(args.case)
            report = check_output_uniqueness(problem, limits)
            result = asdict(report)
            exit_code = int(report.failure is not None)
        elif args.command == "consistency":
            if bool(args.case) == bool(args.case_id):
                raise InputError("provide exactly one of a JSON case file or --case-id")
            limits = limits_from(args)
            if args.case_id:
                entries = corpus()
                if args.case_id not in entries:
                    raise InputError(f"unknown benchmark case {args.case_id!r}")
                case = entries[args.case_id]
                problem = Problem.from_source(case.family.reference, case.family.pre, case.post)
                tests, mutants = case.family.tests, case.family.mutants
                frozen = args.frozen_pre or case.family.pre
            else:
                problem, raw = load_problem(args.case)
                tests, mutants = parse_embedded_tests(raw)
                frozen = args.frozen_pre or problem.pre_text
            proposed_pre = args.proposed_pre if args.proposed_pre is not None else problem.pre_text
            proposed_post = args.proposed_post if args.proposed_post is not None else problem.post_text
            report = analyze_contract(
                problem, tests=tests, mutants=mutants, limits=limits,
                frozen_pre=frozen, proposed_pre=proposed_pre, proposed_post=proposed_post,
            )
            result = report.as_dict()
            exit_code = int(not report.summary.get("ok", False))
        elif args.command in ("audit", "repair"):
            problem, _ = load_problem(args.case)
            limits = limits_from(args)
            report = audit(problem, args.mode, limits) if args.command == "audit" else repair(problem, limits)
            result = asdict(report)
            exit_code = int(report.failure is not None)
        elif args.command == "llm-spec-prompts":
            result = spec_prompts()
        elif args.command == "cases":
            result = [{"id": case.id, "category": case.category} for case in corpus().values()]
        else:
            limits = limits_from(args)
            entries = corpus(load_list(args.llm_specs) if args.llm_specs else (), limits)
            if args.command == "llm-score":
                result = score_code(load_list(args.samples), entries, limits)
            else:
                group = selected(entries, args.case)
                result = benchmark(group, limits) if args.command == "benchmark" else code_prompts(group, limits)
    except InputError as exc:
        print(f"specaudit: {exc}", file=sys.stderr)
        return 2
    if getattr(args, "human", False):
        text = format_human(args.command, result)
        if text is None:
            print(
                f"specaudit: --human is not supported for {args.command}; printing JSON instead",
                file=sys.stderr,
            )
            print(json.dumps(result, indent=2, allow_nan=False))
        else:
            print(text)
    else:
        print(json.dumps(result, indent=2, allow_nan=False))
    return exit_code
