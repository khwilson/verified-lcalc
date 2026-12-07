"""Propose scale-one Tate terminal models and residue data for Lean replay."""

from dataclasses import dataclass
from itertools import product
from math import gcd
from typing import NotRequired, TypedDict

from verified_lmfdb.produce.equation import Equation, valuation
from verified_lmfdb.produce.tate._residue import (
    AllRootsWitness,
    RootWitness,
    residue_evidence,
)
from verified_lmfdb.produce.tate.transcripts import divisible, double_root


@dataclass(frozen=True)
class BadReductionFact:
    """Projected data from Lean for a globally minimal equation and its bad primes."""

    equation: Equation
    primes: tuple[int, ...] | None


class LocalTamagawaWitness(TypedDict):
    """One rational-variable-change proposal in the terminal Tate JSON format."""

    prime: int
    tamagawa_number: int
    kodaira_symbol: int
    u: int
    r: int
    s: int
    t: int
    residue: NotRequired[RootWitness | AllRootsWitness]


@dataclass(frozen=True)
class _Model:
    equation: Equation
    r: int = 0
    s: int = 0
    t: int = 0

    def translate(self, r: int = 0, s: int = 0, t: int = 0) -> _Model:
        # Compose the new translation with the change from the original equation.
        return _Model(
            self.equation.translate(r, s, t),
            self.r + r,
            self.s + s,
            self.t + t + self.s * r,
        )

    def row(
        self,
        p: int,
        symbol: int,
        value: int,
        residue: RootWitness | AllRootsWitness | None = None,
    ) -> LocalTamagawaWitness:
        witness = LocalTamagawaWitness(
            prime=p,
            tamagawa_number=value,
            kodaira_symbol=symbol,
            u=1,
            r=self.r,
            s=self.s,
            t=self.t,
        )
        if residue is not None:
            witness["residue"] = residue
        return witness

    def quadratic_row(
        self,
        p: int,
        symbol: int,
        polynomial: tuple[int, int, int],
        split_value: int,
        nonsplit_value: int,
    ) -> LocalTamagawaWitness | None:
        c, b, a = polynomial
        inverse = pow(a, -1, p)
        evidence = residue_evidence((c * inverse, b * inverse, 1), p, all_roots=False)
        if evidence is None:
            return None
        return self.row(
            p, symbol, split_value if "root" in evidence else nonsplit_value, evidence
        )


def _repeated_cubic(a: int, b: int, c: int, p: int) -> int | None:
    """A repeated root of X³ + aX² + bX + c, if it has one."""
    if p <= 3:
        candidates = range(p)
    else:
        denominator = 2 * (a * a - 3 * b) % p
        # The linear subresultant gives the double root. Its vanishing
        # leaves the possible triple root, obtained from the X² coefficient.
        x = (
            (9 * c - a * b) * pow(denominator, -1, p)
            if denominator
            else -a * pow(3, -1, p)
        )
        candidates = (x % p,)
    return next(
        (
            x
            for x in candidates
            if (x**3 + a * x**2 + b * x + c) % p == (3 * x**2 + 2 * a * x + b) % p == 0
        ),
        None,
    )


def _repeated_quadratic(polynomial: tuple[int, int, int], p: int) -> int | None:
    c, b, a = polynomial
    if p == 2:
        return double_root(p, a, b, c)
    if (b * b - 4 * a * c) % p:
        return None
    return -b * pow(2 * a, -1, p) % p


def _at_singularity(equation: Equation, p: int, additive: bool) -> _Model | None:
    weights = (1, 1, 1, 1, 1) if additive else (0, 0, 1, 1, 1)
    initial = _Model(equation)
    if p <= 3:
        slopes = range(p) if additive else (0,)
        return next(
            (
                model
                for r, s, t in product(range(p), slopes, range(p))
                if divisible((model := initial.translate(r, s, t)).equation, p, weights)
            ),
            None,
        )
    quarter = pow(4, -1, p)
    r = _repeated_cubic(
        equation.b2 * quarter, 2 * equation.b4 * quarter, equation.b6 * quarter, p
    )
    if r is None:
        return None
    half = pow(2, -1, p)
    s = -equation.a1 * half % p if additive else 0
    t = -(equation.a3 + r * equation.a1) * half % p
    model = initial.translate(r, s, t)
    return model if divisible(model.equation, p, weights) else None


def _ordinate(equation: Equation, p: int, level: int) -> tuple[int, int, int]:
    return -(equation.a6 // p ** (2 * level)), equation.a3 // p**level, 1


def _abscissa(equation: Equation, p: int, level: int) -> tuple[int, int, int]:
    return (
        equation.a6 // p ** (2 * level + 1),
        equation.a4 // p ** (level + 1),
        equation.a2 // p,
    )


def _positive_star(
    model: _Model, p: int, disc_order: int
) -> LocalTamagawaWitness | None:
    """Alternate the ordinate and abscissa translations of a double cubic root."""
    for level in range(2, disc_order + 2):
        if not divisible(model.equation, p, (1, 1, level, level + 1, 2 * level)):
            return None
        ordinate = _ordinate(model.equation, p, level)
        root = _repeated_quadratic(ordinate, p)
        if root is None:
            return model.quadratic_row(p, -(2 * level + 1), ordinate, 4, 2)
        model = model.translate(t=root * p**level)
        if not divisible(
            model.equation, p, (1, 1, level + 1, level + 1, 2 * level + 1)
        ):
            return None
        abscissa = _abscissa(model.equation, p, level)
        root = _repeated_quadratic(abscissa, p)
        if root is None:
            return model.quadratic_row(p, -(2 * level + 2), abscissa, 4, 2)
        model = model.translate(r=root * p**level)
    return None


def _triple_star(model: _Model, p: int) -> LocalTamagawaWitness | None:
    if not divisible(model.equation, p, (1, 2, 2, 3, 4)):
        return None
    ordinate = _ordinate(model.equation, p, 2)
    root = _repeated_quadratic(ordinate, p)
    if root is None:
        return model.quadratic_row(p, -4, ordinate, 3, 1)
    model = model.translate(t=root * p**2)
    if not divisible(model.equation, p, (1, 2, 3, 3, 5)):
        return None
    if model.equation.a4 % p**4:
        return model.row(p, -3, 2)
    if model.equation.a6 % p**6:
        return model.row(p, -2, 1)
    return None


def _starred(model: _Model, p: int, disc_order: int) -> LocalTamagawaWitness | None:
    root = _repeated_quadratic(_ordinate(model.equation, p, 1), p)
    if root is None:
        return None
    model = model.translate(t=root * p)
    e = model.equation
    if not divisible(e, p, (1, 1, 2, 2, 3)):
        return None
    a, b, c = e.a2 // p, e.a4 // p**2, e.a6 // p**3
    root = _repeated_cubic(a, b, c, p)
    if root is None:
        evidence = residue_evidence((c, b, a, 1), p, all_roots=True)
        if evidence is None:
            return None
        return model.row(p, -1, 1 + len(evidence["roots"]), evidence)
    model = model.translate(r=root * p)
    if (a + 3 * root) % p:
        return _positive_star(model, p, disc_order)
    return _triple_star(model, p)


def _propose(equation: Equation, p: int) -> LocalTamagawaWitness | None:
    additive = equation.c4 % p == 0
    model = _at_singularity(equation, p, additive)
    if model is None:
        return None
    e = model.equation
    disc_order = valuation(e.discriminant, p)
    if not additive:
        if disc_order <= 2:
            return model.row(p, disc_order + 4, disc_order)
        return model.quadratic_row(
            p, disc_order + 4, (-e.a2, e.a1, 1), disc_order, gcd(2, disc_order)
        )
    if e.a6 % p**2:
        return model.row(p, 2, 1)
    if e.b8 % p**3:
        return model.row(p, 3, 2)
    if e.b6 % p**3:
        return model.quadratic_row(p, 4, _ordinate(e, p, 1), 3, 1)
    return _starred(model, p, disc_order)


def generate_tamagawa_numbers(
    equation: Equation, bad_reduction: BadReductionFact
) -> list[LocalTamagawaWitness]:
    """Propose rows for the matching complete roster, leaving unresolved primes out."""
    if (
        equation != bad_reduction.equation
        or bad_reduction.primes is None
        or not equation.discriminant
    ):
        return []
    return [
        witness
        for p in bad_reduction.primes
        if p > 1 and equation.discriminant % p == 0
        if (witness := _propose(equation, p)) is not None
    ]
