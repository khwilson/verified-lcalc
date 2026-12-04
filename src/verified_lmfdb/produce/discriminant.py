"""Propose exact discriminant data for the existing Lean certificate checker."""

from dataclasses import dataclass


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
        a1, a2, a3, a4, a6 = ainvs
        b2 = a1**2 + 4 * a2
        b4 = a1 * a3 + 2 * a4
        b6 = a3**2 + 4 * a6
        b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
        value = -(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
        if value == 0:
            raise ValueError("singular_input")
        factors = prime_factors(abs(value))
        c4 = b2**2 - 24 * b4
        c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
        # These are preflight conditions for the existing modelMinimalAt checker.
        # Lean checks them again along with primality and the full factor product.
        for p in dict.fromkeys(factors):
            if value % p**12 or (p == 2 and c4 % 128 == 64) or c4 % p**4 or c6 % p**6:
                continue
            raise MinimalityInconclusive(f"Local minimality is inconclusive at {p}")
        return cls(value, factors)

    def witness(self) -> dict[str, int | list[int]]:
        """Encode the checked absolute-value and sign routes with shared minimality."""
        return {
            "minimality": self.factors,
            "absD": abs(self.value),
            "signD": 1 if self.value > 0 else -1,
        }
