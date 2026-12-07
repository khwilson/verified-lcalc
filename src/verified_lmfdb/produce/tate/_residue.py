"""Propose residue roots and Bézout data in the terminal Tamagawa JSON format."""

from itertools import zip_longest
from typing import Literal, TypedDict, overload

# Coefficients run from constant to leading term. The zero polynomial is ().
type Polynomial = tuple[int, ...]
_ROOT_SEARCH_LIMIT = 10_000


class RootWitness(TypedDict):
    """One root of the terminal residue quadratic."""

    root: int


class AllRootsWitness(TypedDict):
    """Distinct roots and Bézout coefficients for the remaining factor."""

    roots: list[int]
    bezout_left: list[int]
    bezout_right: list[int]


def _trim(coeffs: list[int]) -> Polynomial:
    while coeffs and not coeffs[-1]:
        coeffs.pop()
    return tuple(coeffs)


def _sub(a: Polynomial, b: Polynomial, p: int) -> Polynomial:
    return _trim([(x - y) % p for x, y in zip_longest(a, b, fillvalue=0)])


def _mul(a: Polynomial, b: Polynomial, p: int) -> Polynomial:
    if not a or not b:
        return ()
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] = (result[i + j] + x * y) % p
    return _trim(result)


def _divmod(a: Polynomial, b: Polynomial, p: int) -> tuple[Polynomial, Polynomial]:
    if len(a) < len(b):
        return (), a
    quotient = [0] * (len(a) - len(b) + 1)
    remainder = list(a)
    inverse = pow(b[-1], -1, p)
    for offset in range(len(quotient) - 1, -1, -1):
        coefficient = remainder[offset + len(b) - 1] * inverse % p
        quotient[offset] = coefficient
        for j, y in enumerate(b):
            remainder[offset + j] = (remainder[offset + j] - coefficient * y) % p
    return _trim(quotient), _trim(remainder)


def _frobenius_remainder(f: Polynomial, p: int) -> Polynomial:
    """Compute (X^p - X) modulo f without expanding X^p."""
    x = (0, 1)
    value = (1,)
    for bit in bin(p)[2:]:
        value = _divmod(_mul(value, value, p), f, p)[1]
        if bit == "1":
            value = _divmod(_mul(value, x, p), f, p)[1]
    return _divmod(_sub(value, x, p), f, p)[1]


def _extended_gcd(
    a: Polynomial, b: Polynomial, p: int
) -> tuple[Polynomial, Polynomial, Polynomial]:
    left, next_left = (1,), ()
    right, next_right = (), (1,)
    while b:
        quotient, remainder = _divmod(a, b, p)
        a, b = b, remainder
        left, next_left = next_left, _sub(left, _mul(quotient, next_left, p), p)
        right, next_right = next_right, _sub(right, _mul(quotient, next_right, p), p)
    scale = (pow(a[-1], -1, p),)
    return _mul(a, scale, p), _mul(left, scale, p), _mul(right, scale, p)


def _eval(f: Polynomial, x: int, p: int) -> int:
    value = 0
    for coefficient in reversed(f):
        value = (value * x + coefficient) % p
    return value


def _roots(f: Polynomial, p: int) -> list[int] | None:
    """Find roots in a known split squarefree factor, within the search budget."""
    roots: list[int] = []
    for x in range(min(p, _ROOT_SEARCH_LIMIT)):
        if len(f) <= 2:
            break
        if _eval(f, x, p) == 0:
            roots.append(x)
            f, _ = _divmod(f, (-x % p, 1), p)
    if len(f) == 2:
        roots.append(-f[0] * pow(f[1], -1, p) % p)
    return sorted(roots) if len(f) <= 2 else None


@overload
def residue_evidence(
    coefficients: Polynomial, p: int, *, all_roots: Literal[True]
) -> AllRootsWitness | None: ...


@overload
def residue_evidence(
    coefficients: Polynomial, p: int, *, all_roots: Literal[False]
) -> RootWitness | AllRootsWitness | None: ...


def residue_evidence(
    coefficients: Polynomial, p: int, *, all_roots: bool
) -> RootWitness | AllRootsWitness | None:
    """Propose a split quadratic root or a complete list with a root-free cofactor."""
    f = tuple(coefficient % p for coefficient in coefficients)
    split_part, left, right = _extended_gcd(f, _frobenius_remainder(f, p), p)
    if len(split_part) == 1:
        return AllRootsWitness(
            roots=[], bezout_left=list(left), bezout_right=list(right)
        )

    roots = _roots(split_part, p)
    if roots is None:
        return None
    if not all_roots:
        return RootWitness(root=roots[0])

    # Terminal cubics are squarefree, so strip one copy for each distinct root.
    for root in roots:
        f, _ = _divmod(f, (-root % p, 1), p)
    gcd, left, right = _extended_gcd(f, _frobenius_remainder(f, p), p)
    if gcd != (1,):
        return None
    return AllRootsWitness(
        roots=roots, bezout_left=list(left), bezout_right=list(right)
    )
