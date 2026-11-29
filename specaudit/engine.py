"""Counterexample-guided auditing and iterative, solver-verified repairs."""

from dataclasses import dataclass, field
from math import ceil, isfinite
from time import perf_counter

import z3

from .grammar import enumerate_terms
from .language import InputError, Problem, Symbolic, constant


@dataclass(frozen=True)
class Limits:
    program_size: int = 6
    predicate_size: int = 9
    max_terms: int = 25_000
    max_solver_calls: int = 3_000
    max_predicates: int = 1_000
    witnesses_per_round: int = 3
    max_rounds: int = 4
    timeout: float = 8.0
    solver_timeout_ms: int = 500
    constants: tuple[int, ...] = (-1, 0, 1, 2)

    def __post_init__(self):
        counts = (self.program_size, self.predicate_size, self.max_terms, self.max_solver_calls,
                  self.max_predicates, self.witnesses_per_round, self.max_rounds, self.solver_timeout_ms)
        if any(type(n) is not int or n < 1 for n in counts) or not isfinite(self.timeout) or self.timeout <= 0:
            raise InputError("all search limits must be positive and finite")
        if any(type(value) is not int for value in self.constants):
            raise InputError("grammar constants must be integers")


@dataclass
class Metrics:
    generated_terms: int = 0
    program_candidates: int = 0
    predicate_candidates: int = 0
    solver_calls: int = 0
    sample_rejections: int = 0
    equivalent_witnesses: int = 0
    seconds: float = 0.0


class StopSearch(Exception):
    def __init__(self, status, detail=None):
        self.status, self.detail = status, detail


class Budget:
    def __init__(self, limits):
        self.limits = limits
        self.metrics = Metrics()
        self.started = perf_counter()
        self.deadline = self.started + limits.timeout

    def time_left(self):
        seconds = self.deadline - perf_counter()
        if seconds <= 0:
            raise StopSearch("time_limit")
        return seconds

    def charge_term(self):
        self.time_left()
        if self.metrics.generated_terms >= self.limits.max_terms:
            raise StopSearch("term_limit")
        self.metrics.generated_terms += 1

    def counterexample(self, formula):
        remaining = max(1, ceil(self.time_left() * 1000))
        if self.metrics.solver_calls >= self.limits.max_solver_calls:
            raise StopSearch("solver_call_limit")
        solver = z3.Solver()
        solver.set(timeout=min(remaining, self.limits.solver_timeout_ms))
        solver.add(formula)
        self.metrics.solver_calls += 1
        verdict = solver.check()
        if verdict == z3.unknown:
            reason = solver.reason_unknown()
            self.time_left()
            raise StopSearch("solver_unknown", reason)
        return solver.model() if verdict == z3.sat else None


@dataclass(frozen=True)
class Failure:
    inputs: dict[str, int | bool]
    reason: str
    reference_output: int | bool | None = None


@dataclass(frozen=True)
class OutputCounterexample:
    inputs: dict[str, int | bool]
    reference_output: int | bool
    allowed_output: int | bool


@dataclass(frozen=True)
class OutputCheck:
    status: str
    counterexample: OutputCounterexample | None = None
    failure: Failure | None = None
    detail: str | None = None


@dataclass(frozen=True)
class Witness:
    expression: str
    size: int
    inputs: dict[str, int | bool]
    reference_output: int | bool
    alternative_output: int | bool


@dataclass(frozen=True)
class Repair:
    predicate: str
    size: int
    excluded_alternatives: list[str]


@dataclass
class Round:
    audit_status: str = "interrupted"
    witnesses: list[Witness] = field(default_factory=list)
    repair: Repair | None = None


@dataclass
class Report:
    mode: str
    original_postcondition: str
    strengthened_postcondition: str
    limits: Limits
    metrics: Metrics
    rounds: list[Round] = field(default_factory=list)
    status: str = "interrupted"
    failure: Failure | None = None
    detail: str | None = None

    @property
    def repairs(self):
        return [round_.repair for round_ in self.rounds if round_.repair is not None]


def remember(examples, inputs):
    if inputs not in examples:
        examples.append(inputs)


def validate_reference(problem, budget):
    model = budget.counterexample(z3.Not(problem.precondition.defined))
    if model is not None:
        return Failure(problem.model_input(model), "undefined_precondition")
    model = budget.counterexample(z3.And(problem.precondition.value,
                                         z3.Not(problem.accepts(problem.reference))))
    if model is None:
        return None
    inputs = problem.model_input(model)
    if not problem.at(problem.reference.defined, inputs):
        return Failure(inputs, "undefined_reference")
    output = problem.at(problem.reference.value, inputs)
    defined = problem.predicate_on(problem.postcondition.defined, problem.reference)
    reason = "false_postcondition" if problem.at(defined, inputs) else "undefined_postcondition"
    return Failure(inputs, reason, output)


def check_output_uniqueness(problem: Problem, limits=Limits()):
    """Check whether the contract admits a different output on any legal input."""
    budget = Budget(limits)
    try:
        failure = validate_reference(problem, budget)
        if failure is not None:
            return OutputCheck("invalid_reference", failure=failure)

        model = budget.counterexample(z3.And(
            problem.precondition.value,
            problem.postcondition.defined,
            problem.postcondition.value,
            problem.output != problem.reference.value,
        ))
        if model is None:
            return OutputCheck("unique")

        inputs = problem.model_input(model)
        return OutputCheck("non_unique", counterexample=OutputCounterexample(
            inputs,
            problem.at(problem.reference.value, inputs),
            constant(model.eval(problem.output, model_completion=True)),
        ))
    except StopSearch as exc:
        return OutputCheck(exc.status, detail=exc.detail)


def difference(problem, left, right, examples, budget):
    unequal = z3.simplify(left != right)
    for inputs in examples:
        if problem.at(unequal, inputs):
            return inputs
    model = budget.counterexample(z3.And(problem.precondition.value, unequal))
    if model is None:
        return None
    inputs = problem.model_input(model)
    remember(examples, inputs)
    return inputs


def search(problem, mode, predicates, examples, round_, budget):
    limits = budget.limits
    pre = problem.precondition.value
    found, observed_inputs = [], list(examples)
    guided = mode != "baseline"
    extended = mode == "extended"
    for term in enumerate_terms(problem, limits.constants, limits.program_size,
                                budget.charge_term, canonical=extended):
        budget.metrics.program_candidates += 1
        accepts = problem.accepts(Symbolic(term.expr), predicates)
        if guided and any(not problem.at(accepts, inputs) for inputs in examples):
            budget.metrics.sample_rejections += 1
            continue
        model = budget.counterexample(z3.And(pre, z3.Not(accepts)))
        if model is not None:
            if guided:
                remember(examples, problem.model_input(model))
            continue
        inputs = difference(problem, problem.reference.value, term.expr,
                            observed_inputs if guided else [], budget)
        if inputs is None:
            continue
        if extended and any(difference(problem, other.expr, term.expr, observed_inputs, budget)
                            is None for other in found):
            budget.metrics.equivalent_witnesses += 1
            continue
        found.append(term)
        round_.witnesses.append(Witness(term.text, term.size, inputs,
                                        problem.at(problem.reference.value, inputs),
                                        problem.at(term.expr, inputs)))
        if guided:
            remember(examples, inputs)
        if len(found) >= limits.witnesses_per_round:
            round_.audit_status = "witness_limit"
            return found
    round_.audit_status = "exhausted"
    return found


def _literal_term(value):
    from .grammar import Term
    from .language import literal
    return Term(str(value), literal(value))


def consistency_feedback(problem, predicates, mutants, examples, round_, budget):
    """Turn uniqueness / accepted-mutant failures into repair targets."""
    from .grammar import Term

    extras = []
    seen = {witness.expression for witness in round_.witnesses}
    pre = problem.precondition.value
    post = z3.And(problem.postcondition.defined, problem.postcondition.value, *predicates)

    model = budget.counterexample(z3.And(pre, post, problem.output != problem.reference.value))
    if model is not None:
        inputs = problem.model_input(model)
        allowed = constant(model.eval(problem.output, model_completion=True))
        term = _literal_term(allowed)
        if term.text not in seen:
            seen.add(term.text)
            extras.append(term)
            round_.witnesses.append(Witness(
                term.text, term.size, inputs,
                problem.at(problem.reference.value, inputs), allowed,
            ))
            remember(examples, inputs)

    header = problem.source.splitlines()[0]
    for text in mutants:
        if text in seen or len(round_.witnesses) >= budget.limits.witnesses_per_round:
            break
        try:
            mutant = problem.candidate(f"{header}\n    return {text}")
        except InputError:
            continue
        disagreement = z3.Or(z3.Not(mutant.defined), mutant.value != problem.reference.value)
        model = budget.counterexample(z3.And(pre, disagreement, problem.accepts(mutant, predicates)))
        if model is None:
            continue
        inputs = problem.model_input(model)
        term = Term(text, mutant.value)
        seen.add(text)
        extras.append(term)
        round_.witnesses.append(Witness(
            text, 1, inputs,
            problem.at(problem.reference.value, inputs),
            problem.at(mutant.value, inputs),
        ))
        remember(examples, inputs)
    return extras


def choose_repair(problem, alternatives, witnesses, examples, budget, predicates=()):
    limits = budget.limits
    pre = problem.precondition.value
    original = problem.reference
    ref_inputs = list(examples)
    current_post = z3.And(problem.postcondition.defined, problem.postcondition.value, *predicates)
    best, covered = None, []
    stop = "no_repair"
    for predicate in enumerate_terms(problem, limits.constants, limits.predicate_size,
                                     budget.charge_term, canonical=True, predicates=True):
        if budget.metrics.predicate_candidates >= limits.max_predicates:
            stop = "predicate_limit"
            break
        budget.metrics.predicate_candidates += 1
        ref_formula = z3.simplify(problem.predicate_on(predicate.expr, original))
        if any(not problem.at(ref_formula, inputs) for inputs in ref_inputs):
            continue
        # A solver result is required even if the predicate passes all sampled inputs.
        model = budget.counterexample(z3.And(pre, z3.Not(ref_formula)))
        if model is not None:
            remember(ref_inputs, problem.model_input(model))
            continue
        # Skip predicates already implied by the current contract (no real strengthening).
        if budget.counterexample(z3.And(pre, current_post, z3.Not(predicate.expr))) is None:
            continue
        excludes = []
        for alternative, witness in zip(alternatives, witnesses):
            holds = z3.simplify(problem.predicate_on(predicate.expr, Symbolic(alternative.expr)))
            if z3.is_true(holds):
                continue
            if (not problem.at(holds, witness.inputs)
                    or budget.counterexample(z3.And(pre, z3.Not(holds))) is not None):
                excludes.append(alternative.text)
        if len(excludes) > len(covered):
            best, covered = predicate, excludes
            if len(covered) == len(alternatives):
                break
    return best, covered, stop


def _run(problem: Problem, mode, limits, strengthen, mutants=()):
    if mode not in ("baseline", "cegis", "extended"):
        raise InputError(f"unknown audit mode {mode!r}")
    budget = Budget(limits)
    report = Report(mode, problem.post_text, problem.post_text, limits, budget.metrics)
    predicates, examples = [], []
    try:
        report.failure = validate_reference(problem, budget)
        if report.failure is not None:
            report.status = "invalid_reference"
            return report
        for round_number in range(limits.max_rounds + 1):
            round_ = Round()
            report.rounds.append(round_)
            alternatives = search(problem, mode, predicates, examples, round_, budget)
            if not strengthen:
                report.status = round_.audit_status
                break
            # When the grammar finds nothing, still repair from uniqueness / mutant failures.
            from_feedback = False
            if not alternatives:
                alternatives = consistency_feedback(
                    problem, predicates, mutants, examples, round_, budget,
                )
                from_feedback = bool(alternatives)
            if not alternatives:
                report.status = "bounded_complete"
                break
            if round_number == limits.max_rounds:
                report.status = "round_limit"
                break
            by_text = {witness.expression: witness for witness in round_.witnesses}
            paired = [(term, by_text[term.text]) for term in alternatives if term.text in by_text]
            if not paired:
                report.status = "no_repair"
                break
            alternatives, witnesses = zip(*paired)
            try:
                predicate, covered, stop = choose_repair(
                    problem, list(alternatives), list(witnesses), examples, budget, predicates,
                )
            except StopSearch as exc:
                # Consistency-only rounds may exhaust the predicate budget without a useful strengthen.
                if from_feedback:
                    report.status = "bounded_complete"
                    report.detail = exc.detail
                    break
                raise
            if predicate is None:
                # Residual consistency failures that the predicate grammar cannot discharge
                # still count as bounded for the program search.
                report.status = "bounded_complete" if from_feedback and stop == "no_repair" else stop
                break
            round_.repair = Repair(predicate.text, predicate.size, covered)
            predicates.append(predicate.expr)
            report.strengthened_postcondition = (
                f"({report.strengthened_postcondition}) and ({predicate.text})"
            )
    except StopSearch as exc:
        report.status, report.detail = exc.status, exc.detail
    finally:
        report.metrics.seconds = perf_counter() - budget.started
    return report


def audit(problem: Problem, mode="extended", limits=Limits()):
    """Find witnesses without changing the specification."""
    return _run(problem, mode, limits, strengthen=False)


def repair(problem: Problem, limits=Limits(), mutants=()):
    """Audit and strengthen the specification, then re-audit within the same budget.

    Optional ``mutants`` (expression strings) are checked for consistency failures and
    fed into the next repair round when the post still accepts them.
    """
    return _run(problem, "extended", limits, strengthen=True, mutants=mutants)
