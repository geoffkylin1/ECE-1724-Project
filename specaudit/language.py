"""Translate the supported Python subset without executing supplied code."""

import ast
import operator
from dataclasses import dataclass

import z3


class InputError(ValueError):
    """The supplied function or contract is outside the supported language."""


@dataclass(frozen=True)
class Symbolic:
    value: z3.ExprRef
    defined: z3.BoolRef = z3.BoolVal(True)


def require(node, condition, message):
    if not condition:
        line = getattr(node, "lineno", None)
        raise InputError(f"line {line}: {message}" if line else message)


def parse(source, mode="exec"):
    try:
        return ast.parse(source, mode=mode)
    except SyntaxError as exc:
        raise InputError(f"line {exc.lineno}: {exc.msg}") from exc


def literal(value):
    return z3.BoolVal(value) if type(value) is bool else z3.IntVal(value)


def constant(expr):
    if z3.is_true(expr) or z3.is_false(expr):
        return z3.is_true(expr)
    if z3.is_int_value(expr):
        return expr.as_long()
    raise RuntimeError(f"Expected a concrete int or bool, got {expr}")


def same_sort(left, right):
    return left.sort().eq(right.sort())


ARITHMETIC = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}
COMPARISONS = {
    ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
    ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge,
}


def arithmetic(node, left, right):
    require(node, z3.is_int(left.value) and z3.is_int(right.value),
            "arithmetic operands must be int")
    op = type(node.op)
    defined = z3.And(left.defined, right.defined)
    if op in ARITHMETIC:
        return Symbolic(ARITHMETIC[op](left.value, right.value), defined)
    require(node, op in (ast.FloorDiv, ast.Mod), "unsupported arithmetic operator")
    a, b = left.value, right.value
    quotient = z3.If(b > 0, a / b, (-a) / (-b))
    return Symbolic(quotient if op is ast.FloorDiv else a - b * quotient,
                    z3.And(defined, b != 0))


def comparison(node, env):
    left = expression(node.left, env)
    passed, defined = z3.BoolVal(True), left.defined
    for op, operand in zip(node.ops, node.comparators):
        right = expression(operand, env)
        kind = type(op)
        require(node, kind in COMPARISONS, "unsupported comparison operator")
        require(node, same_sort(left.value, right.value), "comparison operands must share a type")
        require(node, kind in (ast.Eq, ast.NotEq) or z3.is_int(left.value),
                "ordering comparisons require integers")
        defined = z3.And(defined, z3.Implies(passed, right.defined))
        passed = z3.And(passed, COMPARISONS[kind](left.value, right.value))
        left = right
    return Symbolic(passed, defined)


def expression(node, env):
    if isinstance(node, ast.Constant) and type(node.value) in (int, bool):
        return Symbolic(literal(node.value))
    if isinstance(node, ast.Name):
        require(node, node.id in env, f"unknown or unassigned variable {node.id!r}")
        return Symbolic(env[node.id])
    if isinstance(node, ast.BinOp):
        return arithmetic(node, expression(node.left, env), expression(node.right, env))
    if isinstance(node, ast.UnaryOp):
        child = expression(node.operand, env)
        if isinstance(node.op, ast.Not):
            require(node, z3.is_bool(child.value), "'not' requires a bool")
            return Symbolic(z3.Not(child.value), child.defined)
        require(node, isinstance(node.op, (ast.UAdd, ast.USub)) and z3.is_int(child.value),
                "expected unary + or - on an int")
        return Symbolic(-child.value if isinstance(node.op, ast.USub) else child.value,
                        child.defined)
    if isinstance(node, ast.Compare):
        return comparison(node, env)
    if isinstance(node, ast.BoolOp):
        is_and = isinstance(node.op, ast.And)
        value, defined = z3.BoolVal(is_and), z3.BoolVal(True)
        combine = z3.And if is_and else z3.Or
        for part in node.values:
            child = boolean(part, env)
            reached = value if is_and else z3.Not(value)
            defined = z3.And(defined, z3.Implies(reached, child.defined))
            value = combine(value, child.value)
        return Symbolic(value, defined)
    if isinstance(node, ast.IfExp):
        test = boolean(node.test, env)
        yes, no = expression(node.body, env), expression(node.orelse, env)
        require(node, same_sort(yes.value, no.value), "conditional branches must share a type")
        return Symbolic(z3.If(test.value, yes.value, no.value),
                        z3.And(test.defined, z3.If(test.value, yes.defined, no.defined)))
    raise InputError(f"line {node.lineno}: unsupported expression {type(node).__name__}")


def boolean(node, env):
    term = expression(node, env)
    require(node, z3.is_bool(term.value), "expected a Boolean expression")
    return term


def annotation(node):
    require(node, isinstance(node, ast.Name) and node.id in ("int", "bool"),
            "parameters and return value need int or bool annotations")
    return z3.IntSort() if node.id == "int" else z3.BoolSort()


def function_header(source):
    body = parse(source).body
    require(None, len(body) == 1 and isinstance(body[0], ast.FunctionDef),
            "provide exactly one plain function definition")
    function = body[0]
    args = function.args
    require(function, not (function.decorator_list or getattr(function, "type_params", [])
                           or args.vararg or args.kwarg or args.kwonlyargs or args.defaults),
            "decorators, generics, defaults and variadic or keyword-only parameters are unsupported")
    params = args.posonlyargs + args.args
    names = [param.arg for param in params]
    require(function, len(set(names)) == len(names) and "result" not in names,
            "parameter names must be unique and cannot be 'result'")
    return function, {param.arg: z3.Const(param.arg, annotation(param.annotation))
                      for param in params}, annotation(function.returns)


def function_body(function, inputs, output_sort):
    returns = []
    statements = function.body
    if ast.get_docstring(function, clean=False) is not None:
        statements = statements[1:]

    def block(body, states):
        for stmt in body:
            require(stmt, isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.If, ast.Return, ast.Pass)),
                    f"unsupported statement {type(stmt).__name__}")
            next_states = []
            for env, path in states:
                if isinstance(stmt, ast.Return):
                    require(stmt, stmt.value is not None, "return must have a value")
                    term = expression(stmt.value, env)
                    require(stmt, term.value.sort().eq(output_sort), "return type does not match annotation")
                    returns.append((z3.And(path, term.defined), term.value))
                elif isinstance(stmt, ast.If):
                    test = boolean(stmt.test, env)
                    branch = z3.And(path, test.defined)
                    next_states.extend(block(stmt.body, [(env, z3.And(branch, test.value))]))
                    next_states.extend(block(stmt.orelse, [(env, z3.And(branch, z3.Not(test.value)))]))
                elif isinstance(stmt, (ast.Assign, ast.AnnAssign)):
                    targets = stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target]
                    require(stmt, len(targets) == 1 and isinstance(targets[0], ast.Name)
                            and stmt.value is not None, "expected assignment to a single variable")
                    term = expression(stmt.value, env)
                    if isinstance(stmt, ast.AnnAssign):
                        require(stmt, term.value.sort().eq(annotation(stmt.annotation)),
                                "assignment does not match its annotation")
                    next_states.append(({**env, targets[0].id: term.value}, z3.And(path, term.defined)))
                else:
                    next_states.append((env, path))
                require(stmt, len(next_states) + len(returns) <= 512, "too many symbolic paths")
            states = next_states
        return states

    block(statements, [(inputs, z3.BoolVal(True))])
    value = literal(False if output_sort.eq(z3.BoolSort()) else 0)
    for path, output in reversed(returns):
        value = z3.If(path, output, value)
    return Symbolic(z3.simplify(value), z3.simplify(z3.Or(*(path for path, _ in returns))))


@dataclass(frozen=True)
class Problem:
    name: str
    source: str
    inputs: dict[str, z3.ExprRef]
    output: z3.ExprRef
    reference: Symbolic
    precondition: Symbolic
    postcondition: Symbolic
    pre_text: str
    post_text: str

    @classmethod
    def from_source(cls, source, pre="True", post="True"):
        if not all(isinstance(text, str) for text in (source, pre, post)):
            raise InputError("source, pre and post must be strings")
        function, inputs, output_sort = function_header(source)
        output = z3.Const("result", output_sort)
        return cls(function.name, source, inputs, output, function_body(function, inputs, output_sort),
                   boolean(parse(pre, "eval").body, inputs),
                   boolean(parse(post, "eval").body, {**inputs, "result": output}),
                   pre, post)

    def candidate(self, source):
        function, inputs, sort = function_header(source)
        if list(inputs) != list(self.inputs) or not sort.eq(self.output.sort()) or any(
                not same_sort(symbol, self.inputs[name]) for name, symbol in inputs.items()):
            raise InputError("candidate needs the same parameter names, types and return type")
        return function_body(function, self.inputs, sort)

    def accepts(self, term, predicates=()):
        relation = z3.And(self.postcondition.defined, self.postcondition.value, *predicates)
        return z3.simplify(z3.And(term.defined, z3.substitute(relation, (self.output, term.value))))

    def model_input(self, model):
        return {name: constant(model.eval(symbol, model_completion=True))
                for name, symbol in self.inputs.items()}

    def at(self, formula, inputs):
        substitutions = tuple((symbol, literal(inputs[name])) for name, symbol in self.inputs.items())
        return constant(z3.simplify(z3.substitute(formula, *substitutions)))

    def predicate_on(self, predicate, term):
        return z3.substitute(predicate, (self.output, term.value))
