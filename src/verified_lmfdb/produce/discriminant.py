"""Propose exact discriminant data for the existing Lean certificate checker."""

from dataclasses import dataclass
from typing import Any, TypedDict

from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.pari import session

PRATT_LEAF_LIMIT = 4096


class PrattNode(TypedDict):
    """The JSON encoding of a primitive-root proposal and its dependencies."""

    prime: int
    root: int
    factors: list[tuple[int, int]]


class PrattMinimality(TypedDict):
    """A repeated discriminant factor list with an ordered Lucas certificate."""

    primes: list[int]
    pratt: list[PrattNode]


class MinimalityInconclusive(ValueError):
    """The checker has no applicable local minimality criterion for this input."""


def prime_factors(value: int) -> list[int]:
    """Propose ascending repeated prime factors of a positive integer."""
    if value < 1:
        raise ValueError("Expected a positive absolute discriminant")
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors.append(divisor)
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        factors.append(value)
    return factors


@dataclass(frozen=True)
class Discriminant:
    """Candidate data computed independently of stored curve claims."""

    value: int
    factors: list[int]

    @classmethod
    def propose(cls, ainvs: list[int]) -> Discriminant:
        """Factor the supplied equation's discriminant and test witness availability."""
        equation = Equation(*ainvs)
        value = equation.discriminant
        if value == 0:
            raise ValueError("singular_input")
        factors = prime_factors(abs(value))
        require_minimality(equation, factors)
        return cls(value, factors)

    def witness(self) -> dict[str, int | list[int]]:
        """Encode the checked absolute-value and sign routes with shared minimality."""
        return {
            "minimality": self.factors,
            "absD": abs(self.value),
            "signD": 1 if self.value > 0 else -1,
        }


def require_minimality(equation: Equation, factors: list[int]) -> None:
    """Reject inputs outside the available local minimality criteria."""
    for p in dict.fromkeys(factors):
        if not equation.minimality_candidate(p):
            raise MinimalityInconclusive(f"Local minimality is inconclusive at {p}")


def pari_factors(pari: Any, value: int) -> list[tuple[int, int]]:
    """Read the prime and multiplicity columns of PARI's factor proposal."""
    primes, exponents = pari.factor(value)
    return [(int(p), int(e)) for p, e in zip(primes, exponents, strict=True)]


def propose_pratt(ainvs: list[int]) -> dict[str, int | list[int] | PrattMinimality]:
    """Propose discriminant factors and dependency-ordered Lucas nodes with PARI."""
    equation = Equation(*ainvs)
    value = equation.discriminant
    if value == 0:
        raise ValueError("singular_input")
    cypari, pari = session()
    nodes: dict[int, PrattNode] = {}

    def add_node(p: int) -> None:
        if p <= PRATT_LEAF_LIMIT or p in nodes:
            return
        factors = pari_factors(pari, p - 1)
        if any(not 2 <= q < p for q, _ in factors):
            raise ValueError("PARI returned an invalid Lucas dependency")
        for q, _ in factors:
            add_node(q)
        nodes[p] = {
            "prime": p,
            "root": int(pari.znprimroot(p).lift()),
            "factors": factors,
        }

    try:
        factors = [
            prime
            for prime, count in pari_factors(pari, abs(value))
            for _ in range(count)
        ]
        require_minimality(equation, factors)
        for p in dict.fromkeys(factors):
            add_node(p)
    except cypari.PariError as error:
        raise ValueError(f"PARI primality proposal failed: {error}") from error
    ordinary = Discriminant(value, factors).witness()
    if not nodes:
        return dict(ordinary)
    return {
        **ordinary,
        "minimality": {"primes": factors, "pratt": list(nodes.values())},
    }
