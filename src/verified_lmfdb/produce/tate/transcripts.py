"""Propose wild Tate paths and supported tame Tamagawa translations."""

from itertools import product

from verified_lmfdb.produce.equation import Equation, valuation

type Transcript = dict[str, int | list[int]]
type EncodedTranscript = dict[str, str | list[str]]
type TameEvidence = tuple[str, dict[str, int]]


def divisible(e: Equation, p: int, weights: tuple[int, int, int, int, int]) -> bool:
    """Test the divisibilities used at a proposed step of Tate's algorithm."""
    return all(
        a % p**k == 0
        for a, k in zip((e.a1, e.a2, e.a3, e.a4, e.a6), weights, strict=True)
    )


def double_root(p: int, a: int, b: int, c: int) -> int | None:
    """Find a repeated residue root of a quadratic."""
    return next(
        (
            x
            for x in range(p)
            if (a * x * x + b * x + c) % p == (2 * a * x + b) % p == 0
        ),
        None,
    )


def star_chain(e: Equation, p: int, max_steps: int) -> list[int] | None:
    """Follow the alternating I_n* quadratic residues."""
    chain = []
    k = 2
    for step in range(max_steps):
        if step % 2 == 0:
            if e.a3 % p**k or e.a6 % p ** (2 * k):
                return None
            root = double_root(p, 1, e.a3 // p**k, -(e.a6 // p ** (2 * k)))
            if root is None:
                return chain
            e = e.translate(t=root * p**k)
        else:
            if e.a4 % p ** (k + 1) or e.a6 % p ** (2 * k + 1):
                return None
            root = double_root(
                p, e.a2 // p, e.a4 // p ** (k + 1), e.a6 // p ** (2 * k + 1)
            )
            if root is None:
                return chain
            e = e.translate(r=root * p**k)
            k += 1
        chain.append(root)
    return None


def wild_transcript(e: Equation, p: int) -> Transcript | None:
    """Propose a wild additive Tate path on the original equation."""
    v = valuation(e.discriminant, p)
    first = next(
        (
            (r, s, t, m)
            for r, s, t in product(range(p), repeat=3)
            if divisible(m := e.translate(r, s, t), p, (1, 1, 1, 1, 1))
        ),
        None,
    )
    if first is None:
        return None
    r, s, t, a = first
    candidate: Transcript = dict(
        r=r, s=s, t=t, starT=0, cubicRoot=0, quadraticRoot=0, chain=[], kodaira=2
    )
    if a.a6 % p**2:
        return candidate if v > 0 else None
    if a.b8 % p**3:
        return {**candidate, "kodaira": 3} if v > 1 else None
    if a.b6 % p**3:
        return {**candidate, "kodaira": 4} if v > 2 else None
    star = next(
        (
            (x, m)
            for x in range(p)
            if divisible(m := a.translate(t=x * p), p, (1, 1, 2, 2, 3))
        ),
        None,
    )
    if star is None:
        return None
    st, b = star
    candidate["starT"] = st
    aa, bb, cc = b.a2 // p, b.a4 // p**2, b.a6 // p**3
    x = next(
        (
            x
            for x in range(p)
            if (x**3 + aa * x * x + bb * x + cc) % p
            == (3 * x * x + 2 * aa * x + bb) % p
            == 0
        ),
        None,
    )
    if x is None:
        return {**candidate, "kodaira": -1} if v > 4 else None
    c = b.translate(r=x * p)
    candidate["cubicRoot"] = x
    if (aa + 3 * x) % p:
        chain = star_chain(c, p, v + 1)
        if chain is not None and v > 5 + len(chain):
            return {**candidate, "chain": chain, "kodaira": -(5 + len(chain))}
        return None
    if not divisible(c, p, (1, 2, 2, 3, 4)):
        return None
    y = double_root(p, 1, c.a3 // p**2, -(c.a6 // p**4))
    if y is None:
        return {**candidate, "kodaira": -4} if v > 6 else None
    d = c.translate(t=y * p**2)
    if not divisible(d, p, (1, 2, 3, 3, 5)):
        return None
    if d.a4 % p**4:
        return {**candidate, "quadraticRoot": y, "kodaira": -3} if v > 7 else None
    if d.a6 % p**6 and v > 8:
        return {**candidate, "quadraticRoot": y, "kodaira": -2}
    return None


def wild_data(e: Equation) -> dict[str, EncodedTranscript | None] | None:
    """Propose the pair of wild transcripts, omitting nonadditive primes."""
    data = {}
    for p, key in ((2, "at_two"), (3, "at_three")):
        data[key] = None
        if e.discriminant % p == e.c4 % p == 0:
            transcript = wild_transcript(e, p)
            if transcript is None:
                return None
            data[key] = {
                field: [str(root) for root in value]
                if isinstance(value, list)
                else str(value)
                for field, value in transcript.items()
            }
    return data


def tame_tamagawa(e: Equation, p: int) -> TameEvidence | None:
    """Propose scale-one evidence for the currently checked tame II, III and IV routes."""
    if p <= 3 or e.discriminant % p or e.c4 % p:
        return None
    r = -e.b2 * pow(12, -1, p) % p
    t = -(e.a3 + r * e.a1) * pow(2, -1, p) % p
    model = e.translate(r=r, t=t)
    if model.b2 % p or not divisible(model, p, (0, 0, 1, 1, 1)):
        return None
    shift = {"r": r, "s": 0, "t": t}
    if model.a6 % p**2:
        return "tamagawa_type_ii", shift
    if model.b8 % p**3:
        return "tamagawa_type_iii", shift
    if model.b6 % p**3 == 0:
        return None
    b, c = model.a3 // p, model.a6 // p**2
    euler = pow(b * b + 4 * c, (p - 1) // 2, p)
    if euler == p - 1:
        return "tamagawa_type_iv", {**shift, "nonsplit_euler_power": euler}
    for y in range(min(p, 10_000)):
        if (y * y + b * y - c) % p == 0:
            return "tamagawa_type_iv", {**shift, "residue_root": y}
    return None
