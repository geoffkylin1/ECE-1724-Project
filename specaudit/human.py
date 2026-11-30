"""Plain-language report formatting for interactive demo use."""

from __future__ import annotations


def _inputs(values: dict) -> str:
    return ", ".join(f"{name}={value}" for name, value in values.items())


def format_audit(report: dict) -> str:
    lines = [
        "SpecAudit audit",
        "",
        "Contract",
        f"  original post: {report['original_postcondition']}",
        f"  status: {report['status']}",
    ]
    witnesses = [w for round_ in report.get("rounds", []) for w in round_.get("witnesses", [])]
    if report.get("failure"):
        failure = report["failure"]
        lines += ["", "Reference failure", f"  reason: {failure['reason']}"]
        if failure.get("inputs"):
            lines.append(f"  inputs: {_inputs(failure['inputs'])}")
        return "\n".join(lines)
    if not witnesses:
        lines += ["", "Finding", "  No alternative implementations found within the search bounds."]
        return "\n".join(lines)
    lines += ["", "Findings (contract satisfied, but output differs from the reference):"]
    for index, witness in enumerate(witnesses, start=1):
        lines += [
            f"  {index}. alternative: return {witness['expression']}",
            f"     input: {_inputs(witness['inputs'])}",
            f"     reference output: {witness['reference_output']}",
            f"     alternative output: {witness['alternative_output']}",
        ]
    lines += ["", "Verdict", "  The contract is too loose: at least one wrong program still satisfies it."]
    return "\n".join(lines)


def format_repair(report: dict) -> str:
    lines = [
        "SpecAudit repair",
        "",
        "Contract",
        f"  original: {report['original_postcondition']}",
        f"  strengthened: {report['strengthened_postcondition']}",
        f"  status: {report['status']}",
    ]
    repairs = [
        round_["repair"]
        for round_ in report.get("rounds", [])
        if round_.get("repair") is not None
    ]
    if repairs:
        lines += ["", "Added conditions:"]
        for index, step in enumerate(repairs, start=1):
            excluded = ", ".join(step.get("excluded_alternatives") or []) or "(none listed)"
            lines.append(f"  {index}. {step['predicate']}  (excludes: {excluded})")
    else:
        lines += ["", "Added conditions:", "  (none)"]
    lines += ["", "Verdict"]
    if report["original_postcondition"] != report["strengthened_postcondition"]:
        lines.append("  The postcondition was strengthened to rule out discovered wrong programs.")
    else:
        lines.append("  No strengthening was applied within the current search bounds.")
    return "\n".join(lines)


def format_check(report: dict) -> str:
    lines = [
        "SpecAudit check",
        "",
        f"Status: {report['status']}",
    ]
    if report.get("failure"):
        failure = report["failure"]
        lines += ["", "Reference failure", f"  reason: {failure['reason']}"]
        return "\n".join(lines)
    cex = report.get("counterexample")
    if report["status"] == "unique":
        lines += ["", "Verdict", "  The contract does not allow any wrong output on legal inputs."]
    elif cex:
        lines += [
            "",
            "Counterexample",
            f"  input: {_inputs(cex['inputs'])}",
            f"  reference output: {cex['reference_output']}",
            f"  also allowed: {cex['allowed_output']}",
            "",
            "Verdict",
            "  The contract is too loose: a wrong output is still permitted.",
        ]
    else:
        lines += ["", "Verdict", f"  Check finished with status {report['status']}."]
    return "\n".join(lines)


def format_consistency(report: dict) -> str:
    lines = [
        "SpecAudit consistency",
        "",
        f"Overall: {report['status']}",
        "",
        "Checks:",
    ]
    for item in report.get("checks", []):
        lines.append(f"  - {item['name']}: {item['status']}")
    summary = report.get("summary") or {}
    failed = summary.get("check_names_failed") or []
    lines += ["", "Verdict"]
    if report["status"] == "consistent":
        lines.append("  All requested consistency checks passed.")
    elif failed:
        lines.append(f"  Failed checks: {', '.join(failed)}")
    else:
        lines.append("  The contract did not pass the consistency suite.")
    return "\n".join(lines)


def format_human(command: str, report: dict) -> str | None:
    """Return a human report for supported commands, else None (caller keeps JSON)."""
    if command == "audit":
        return format_audit(report)
    if command == "repair":
        return format_repair(report)
    if command == "check":
        return format_check(report)
    if command == "consistency":
        return format_consistency(report)
    return None
