"""Fixed contracts, independent input/output tests, and held-out mutants."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Family:
    reference: str
    pre: str
    posts: tuple[str, str, str]
    mutants: tuple[str, ...]
    tests: tuple[tuple[tuple[int | bool, ...], int | bool], ...]


MATH = (
    Family("def absolute(x: int) -> int:\n    return x if x >= 0 else -x",
           "True", ("result >= 0 and (result == x or result == -x)", "result >= 0", "result >= x"),
           ("x if x >= 0 else 1 - x", "x * x"), (((-3,), 3), ((0,), 0), ((4,), 4))),
    Family("def lesser(x: int, y: int) -> int:\n    return x if x <= y else y",
           "True", ("result <= x and result <= y and (result == x or result == y)",
                    "result <= x", "result == x or result == y"),
           ("(x if x <= y else y) - 1", "x if x > y else y"),
           (((-2, 4), -2), ((5, 1), 1), ((3, 3), 3))),
    Family("def greater(x: int, y: int) -> int:\n    return x if x >= y else y",
           "True", ("result >= x and result >= y and (result == x or result == y)",
                    "result >= y", "result >= x and result >= y"),
           ("(x if x >= y else y) + 1", "x"),
           (((-2, 4), 4), ((5, 1), 5), ((3, 3), 3))),
    Family("def clamp(x: int) -> int:\n    if x < 0:\n        return 0\n    if x > 2:\n        return 2\n    return x",
           "True", ("result == (0 if x < 0 else 2 if x > 2 else x)",
                    "0 <= result <= 2", "result == x if 0 <= x <= 2 else True"),
           ("x if x >= 0 else 0", "1 if x < 0 else (x if x <= 2 else 2)"),
           (((-3,), 0), ((0,), 0), ((1,), 1), ((2,), 2), ((8,), 2))),
    Family("def total(x: int, y: int) -> int:\n    return x + y",
           "x >= 0 and y >= 0", ("result == x + y", "result >= 0", "result >= x"),
           ("x + y + 1", "x - y"), (((0, 0), 0), ((0, 2), 2), ((2, 3), 5))),
    Family("def both_nonnegative(x: int, y: int) -> bool:\n    return x >= 0 and y >= 0",
           "True", ("result == (x >= 0 and y >= 0)", "not result or x >= 0",
                    "not result or y >= 0"),
           ("x >= 0 or y >= 0", "x > 0 and y > 0"),
           (((-1, 0), False), ((0, 0), True), ((5, -1), False), ((1, 1), True))),
    Family("def remainder(x: int) -> int:\n    return x % 2",
           "True", ("0 <= result < 2 and (x - result) % 2 == 0",
                    "0 <= result < 2", "result >= 0"),
           ("1 - (x % 2)", "x % 3"), (((-3,), 1), ((-2,), 0), ((1,), 1), ((4,), 0))),
    Family("def square(x: int) -> int:\n    return x * x",
           "True", ("result == x * x", "result >= 0", "result >= x"),
           ("x * x + 1", "x if x >= 0 else -x"), (((-2,), 4), ((0,), 0), ((3,), 9))),
)


# The last two contracts in each practical family were authored by Codex for
# this implementation as model-generated examples. They are a fixed corpus.
PRACTICAL = (
    Family("def shipping_fee(items: int, member: bool) -> int:\n    if member or items >= 3:\n        return 0\n    return 2",
           "items >= 0", ("result >= 0", "result == 0 or result == 2", "not member or result == 0"),
           ("0 if member else 2", "0 if member or items > 3 else 2"),
           (((0, False), 2), ((2, False), 2), ((3, False), 0), ((1, True), 0))),
    Family("def sale_price(price: int, discount: int) -> int:\n    net = price - discount\n    return net if net >= 0 else 0",
           "price >= 0 and discount >= 0", ("result <= price", "0 <= result <= price",
                                            "result == price - discount if discount <= price else result >= 0"),
           ("price", "price - discount"), (((0, 0), 0), ((10, 3), 7), ((2, 5), 0), ((4, 4), 0))),
    Family("def valid_quantity(qty: int) -> bool:\n    return 1 <= qty <= 10",
           "True", ("not result or qty >= 1", "not result or 0 < qty <= 10",
                    "result == False if qty < 0 else True"),
           ("0 <= qty <= 10", "1 <= qty < 10"),
           (((-1,), False), ((0,), False), ((1,), True), ((10,), True), ((11,), False))),
    Family("def may_edit(owner: bool, editor: bool, locked: bool) -> bool:\n    return (owner or editor) and not locked",
           "True", ("not result or not locked", "not result or owner or editor",
                    "not result if locked else True"),
           ("owner or (editor and not locked)", "owner and not locked"),
           (((True, False, True), False), ((False, True, False), True),
            ((False, False, False), False), ((True, False, False), True))),
    Family("def remaining_stock(stock: int, requested: int) -> int:\n    if requested >= stock:\n        return 0\n    return stock - requested",
           "stock >= 0 and requested >= 0", ("result >= 0", "0 <= result <= stock",
                                            "result == 0 if requested >= stock else result <= stock"),
           ("stock", "stock - requested"),
           (((0, 0), 0), ((7, 2), 5), ((2, 7), 0), ((3, 3), 0))),
    Family("def units_per_box(units: int, boxes: int) -> int:\n    return units // boxes",
           "units >= 0 and boxes > 0", ("result >= 0", "0 <= result <= units",
                                       "result * boxes <= units and result >= 0"),
           ("(units + boxes - 1) // boxes", "units"),
           (((0, 2), 0), ((1, 2), 0), ((6, 3), 2), ((7, 3), 2))),
    Family("def loyalty_points(amount: int, bonus: bool) -> int:\n    points = amount\n    if bonus:\n        points = points + 1\n    return points",
           "amount >= 0", ("result >= amount", "amount <= result <= amount + 1",
                           "result == amount if not bonus else result >= amount"),
           ("amount + 2 if bonus else amount", "amount"),
           (((0, False), 0), ((0, True), 1), ((5, False), 5), ((5, True), 6))),
    Family("def overdue_fee(days: int) -> int:\n    return 0 if days <= 0 else 2 * days",
           "True", ("result >= 0", "result == 0 if days < 0 else result >= 0",
                    "result >= days if days > 0 else result == 0"),
           ("0 if days <= 0 else days", "0 if days < 0 else 2 * days + 1"),
           (((-1,), 0), ((0,), 0), ((1,), 2), ((3,), 6))),
)


@dataclass(frozen=True)
class Case:
    id: str
    category: str
    family: Family
    post: str


def cases():
    for families, categories in (
        (MATH, ("mathematical", "weakened", "weakened")),
        (PRACTICAL, ("weakened", "llm_generated", "llm_generated")),
    ):
        for family in families:
            name = family.reference.split("(")[0].removeprefix("def ")
            for index, (category, post) in enumerate(zip(categories, family.posts), start=1):
                yield Case(f"{name}-{index}", category, family, post)
