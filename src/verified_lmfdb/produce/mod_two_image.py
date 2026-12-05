"""Untrusted finite proposals for the two-division cubic and its Galois image."""

from fractions import Fraction
from math import isqrt

from verified_lmfdb.produce.equation import Equation, primes

ODD_PRIMES = tuple(p for p in primes(97) if p != 2)


def rational_root(b: int, c: int, d: int) -> Fraction | None:
    """Look for a root of 4 X³ + b X² + c X + d by signed divisors."""
    if d == 0:
        return Fraction(0)
    bound = abs(d)
    for candidate in range(1, min(100_000, isqrt(bound)) + 1):
        if bound % candidate:
            continue
        for divisor in (candidate, bound // candidate):
            for numerator in (divisor, -divisor):
                for denominator in (1, 2, 4):
                    if (
                        4 * numerator**3
                        + b * numerator**2 * denominator
                        + c * numerator * denominator**2
                        + d * denominator**3
                        == 0
                    ):
                        return Fraction(numerator, denominator)
    return None


def square_root(value: Fraction) -> Fraction | None:
    """Return a rational square root when the numerator and denominator are squares."""
    if value < 0:
        return None
    numerator, denominator = isqrt(value.numerator), isqrt(value.denominator)
    if numerator**2 != value.numerator or denominator**2 != value.denominator:
        return None
    return Fraction(numerator, denominator)


def propose_mod_two_image(
    equation: Equation,
) -> dict[str, str | int | list[str]] | None:
    """Propose a cubic case and label using only the input equation."""
    if equation.discriminant == 0:
        return None
    b, c, d = equation.b2, 2 * equation.b4, equation.b6
    discriminant = equation.discriminant
    label = (
        "2Cn" if discriminant > 0 and isqrt(discriminant) ** 2 == discriminant else "2G"
    )
    for p in ODD_PRIMES:
        if all(((4 * x + b) * x * x + c * x + d) % p for x in range(p)):
            return {"case": "irreducible", "reduction_prime": p, "label": label}
    root = rational_root(b, c, d)
    if root is None:
        # Lean's exhaustive divisor test scans the constant coefficient's divisors.
        if abs(d) > 4096:
            return None
        return {"case": "irreducible", "label": label}
    qb = b + 4 * root
    qc = c + qb * root
    sqrt = square_root(qb**2 - 16 * qc)
    if sqrt is None:
        return {"case": "linear_quadratic", "root": str(root), "label": "2B"}
    roots = sorted((root, (-qb + sqrt) / 8, (-qb - sqrt) / 8))
    return {"case": "split", "roots": [str(value) for value in roots], "label": "2Cs"}
