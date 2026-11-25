"""Typed bottom-up expression generation, based on the Assignment 3 enumerator."""

import operator
from dataclasses import dataclass
from itertools import product

import z3

from .language import literal


@dataclass(frozen=True)
class Term:
    text: str
    expr: z3.ExprRef
    size: int = 1


@dataclass(frozen=True)
class Rule:
    op: str
    arguments: tuple[str, ...]


OPERATORS = {
    "+": operator.add, "-": operator.sub, "*": operator.mul,
    "<": operator.lt, "<=": operator.le, ">=": operator.ge, "==": operator.eq,
    "and": z3.And, "or": z3.Or, "not": z3.Not, "ite": z3.If,
    "implies": z3.Implies,
}
COMMUTATIVE = {"+", "*", "==", "and", "or"}


def application(op, children):
    args = [child.text for child in children]
    match op:
        case "not":
            text = f"(not {args[0]})"
        case "ite":
            text = f"({args[1]} if {args[0]} else {args[2]})"
        case "implies":
            text = f"((not {args[0]}) or {args[1]})"
        case _:
            text = f"({args[0]} {op} {args[1]})"
    return Term(text, OPERATORS[op](*(child.expr for child in children)),
                1 + sum(child.size for child in children))


def compositions(total, arity):
    """Ordered partitions into positive sizes, as in MiniSyGuS Part 2."""
    if arity == 1:
        if total >= 1:
            yield (total,)
    else:
        for first in range(1, total - arity + 2):
            for rest in compositions(total - first, arity - 1):
                yield (first, *rest)


def grammar(problem, constants, predicates=False):
    leaves = {
        "int": [Term(name, expr) for name, expr in problem.inputs.items() if z3.is_int(expr)]
               + [Term(str(value), literal(value)) for value in constants],
        "bool": [Term(name, expr) for name, expr in problem.inputs.items() if z3.is_bool(expr)]
                + [Term(str(value), literal(value)) for value in (False, True)],
    }
    rules = {
        "int": [Rule(op, ("int", "int")) for op in ("+", "-", "*")],
        "bool": [Rule(op, ("int", "int")) for op in ("<", "<=", "==")]
                + [Rule(op, ("bool", "bool")) for op in ("and", "or")]
                + [Rule("not", ("bool",))],
    }
    if not predicates:
        rules["int"].append(Rule("ite", ("bool", "int", "int")))
        rules["bool"].append(Rule("ite", ("bool", "bool", "bool")))
        return leaves, rules, "bool" if z3.is_bool(problem.output) else "int"

    leaves["output"] = [Term("result", problem.output)]
    leaves["relation"] = []
    rules["output"] = []
    if z3.is_int(problem.output):
        relations = [Rule(op, ("output", "int")) for op in ("==", "<=", ">=")]
    else:
        leaves["relation"].append(leaves["output"][0])
        relations = [Rule("==", ("output", "bool"))]
    rules["relation"] = relations + [
        Rule("not", ("relation",)),
        Rule("implies", ("bool", "relation")),
        Rule("and", ("relation", "relation")),
        Rule("or", ("relation", "relation")),
    ]
    return leaves, rules, "relation"


def enumerate_terms(problem, constants, bound, charge, canonical, predicates=False):
    leaves, rules, start = grammar(problem, constants, predicates)
    bank = {sort: {} for sort in leaves}
    seen = {sort: set() for sort in leaves}

    def terms_for(sort, size):
        if size == 1:
            yield from leaves[sort]
        for rule in rules[sort]:
            for sizes in compositions(size - 1, len(rule.arguments)):
                options = [bank[child][n] for child, n in zip(rule.arguments, sizes)]
                for children in product(*options):
                    if (rule.op in COMMUTATIVE and rule.arguments[0] == rule.arguments[1]
                            and children[0].text > children[1].text):
                        continue
                    charge()
                    yield application(rule.op, children)

    for size in range(1, bound + 1):
        for sort in leaves:
            current = bank[sort][size] = []
            for term in terms_for(sort, size):
                if size == 1:
                    charge()
                if canonical:
                    key = z3.simplify(term.expr).sexpr()
                    if key in seen[sort]:
                        continue
                    seen[sort].add(key)
                current.append(term)
                if sort == start:
                    yield term
