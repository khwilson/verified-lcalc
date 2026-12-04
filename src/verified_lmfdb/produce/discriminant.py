"""Propose exact discriminant data for the existing Lean certificate checker."""

from dataclasses import dataclass

from verified_lmfdb.produce.equation import Equation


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
        for p in dict.fromkeys(factors):
            if not equation.minimality_candidate(p):
                raise MinimalityInconclusive(f"Local minimality is inconclusive at {p}")
        return cls(value, factors)

    def witness(self) -> dict[str, int | list[int]]:
        """Encode the checked absolute-value and sign routes with shared minimality."""
        return {
            "minimality": self.factors,
            "absD": abs(self.value),
            "signD": 1 if self.value > 0 else -1,
        }
