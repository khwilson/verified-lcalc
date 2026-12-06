"""Exact arithmetic for untrusted proposals on integral Weierstrass equations."""

from dataclasses import dataclass
from functools import cached_property
from math import isqrt


def primes(limit: int) -> list[int]:
    """List primes through the requested inclusive endpoint."""
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def valuation(value: int, p: int) -> int:
    """Count factors of p in a nonzero integer."""
    if not value:
        raise ValueError("Expected nonzero input to valuation")
    count = 0
    while value % p == 0:
        value //= p
        count += 1
    return count


@dataclass(frozen=True)
class Equation:
    """An equation used only to compute proposed witness data."""

    a1: int
    a2: int
    a3: int
    a4: int
    a6: int

    @cached_property
    def b2(self) -> int:
        return self.a1**2 + 4 * self.a2

    @cached_property
    def b4(self) -> int:
        return self.a1 * self.a3 + 2 * self.a4

    @cached_property
    def b6(self) -> int:
        return self.a3**2 + 4 * self.a6

    @cached_property
    def b8(self) -> int:
        return (
            self.a1**2 * self.a6
            + 4 * self.a2 * self.a6
            - self.a1 * self.a3 * self.a4
            + self.a2 * self.a3**2
            - self.a4**2
        )

    @cached_property
    def discriminant(self) -> int:
        return (
            -(self.b2**2) * self.b8
            - 8 * self.b4**3
            - 27 * self.b6**2
            + 9 * self.b2 * self.b4 * self.b6
        )

    @cached_property
    def c4(self) -> int:
        return self.b2**2 - 24 * self.b4

    @cached_property
    def c6(self) -> int:
        return -(self.b2**3) + 36 * self.b2 * self.b4 - 216 * self.b6

    def minimality_candidate(self, p: int) -> bool:
        """Mirror the checker's sufficient finite criteria for proposal selection."""
        return bool(
            self.discriminant % p**12
            or (p == 2 and self.c4 % 128 == 64)
            or self.c4 % p**4
            or self.c6 % p**6
        )

    def translate(self, r: int = 0, s: int = 0, t: int = 0) -> Equation:
        """Substitute x = x' + r and y = y' + s*x' + t."""
        a1, a2, a3, a4, a6 = self.a1, self.a2, self.a3, self.a4, self.a6
        return Equation(
            a1 + 2 * s,
            a2 - s * a1 + 3 * r - s**2,
            a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r**2 - 2 * s * t,
            a6 + r * a4 + r**2 * a2 + r**3 - t * a3 - r * t * a1 - t**2,
        )

    def affine_residual(self, x: int, y: int) -> int:
        """Evaluate the difference of the two sides of the affine equation."""
        return y * (y + self.a1 * x + self.a3) - (
            x**3 + self.a2 * x**2 + self.a4 * x + self.a6
        )

    def ap(self, p: int) -> int:
        """Propose p+1 minus the count of all reduced points, including infinity."""
        if p == 2:
            return 2 - sum(
                self.affine_residual(x, y) % 2 == 0 for x in range(2) for y in range(2)
            )
        squares = {x * x % p for x in range(1, p)}
        trace = 0
        for x in range(p):
            disc = (4 * x**3 + self.b2 * x**2 + 2 * self.b4 * x + self.b6) % p
            if disc:
                trace += -1 if disc in squares else 1
        return trace

    def an(
        self, limit: int, *, prime_traces: dict[int, int] | None = None
    ) -> list[int]:
        """Propose the native Dirichlet prefix, including a_0 when requested."""
        coefficients = [0, 1][:limit]
        if prime_traces is None:
            prime_traces = (
                {p: self.ap(p) for p in primes(limit - 1)} if limit > 2 else {}
            )
        for n in range(2, limit):
            p = next(p for p in prime_traces if n % p == 0)
            m = n // p
            value = prime_traces[p] * coefficients[m]
            if self.discriminant % p and m % p == 0:
                value -= p * coefficients[m // p]
            coefficients.append(value)
        return coefficients
