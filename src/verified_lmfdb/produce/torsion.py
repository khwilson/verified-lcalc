"""Propose rational point orders and a torsion bound from good reduction."""

from collections.abc import Sequence
from fractions import Fraction
from itertools import combinations
from math import gcd

from verified_lmfdb.produce.equation import Equation, primes

type Point = tuple[Fraction, Fraction]


def add(e: Equation, left: Point, right: Point) -> Point | None:
    """Add two affine points, returning None for the point at infinity."""
    x, y = left
    u, v = right
    if x == u:
        if y + v + e.a1 * x + e.a3 == 0:
            return None
        slope = (3 * x * x + 2 * e.a2 * x + e.a4 - e.a1 * y) / (2 * y + e.a1 * x + e.a3)
    else:
        slope = (v - y) / (u - x)
    w = slope * slope + e.a1 * slope - e.a2 - x - u
    return w, -(slope + e.a1) * w - (y - slope * x) - e.a3


def point_order(e: Equation, xyz: Sequence[int | str], limit: int) -> int | None:
    """Try successive multiples of a supplied point, up to a producer bound."""
    a, b, c = map(int, xyz)
    if not c:
        return None
    x, y = Fraction(a, c**2), Fraction(b, c**3)
    if y * (y + e.a1 * x + e.a3) != x**3 + e.a2 * x * x + e.a4 * x + e.a6:
        return None
    point = x, y
    multiple = point
    for n in range(2, limit + 1):
        candidate = add(e, multiple, point)
        if candidate is None:
            return n
        multiple = candidate
    return None


def torsion_bound(e: Equation) -> dict[str, int] | None:
    """Find a small pair of odd good primes with a low gcd of point counts."""
    counts = [(p, p + 1 - e.ap(p)) for p in primes(99) if p != 2 and e.discriminant % p]
    candidates = ((gcd(a, b), p, q) for (p, a), (q, b) in combinations(counts, 2))
    best = min(candidates, default=None)
    if best is None:
        return None
    bound, first, second = best
    return {"first_prime": first, "second_prime": second, "bound": bound}
