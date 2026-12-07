"""Propose numerical witnesses from the equation and replay them in Lean."""

import json
import re
import tempfile
from decimal import Decimal, localcontext
from fractions import Fraction
from math import prod
from pathlib import Path
from typing import Annotated, Any

import typer

from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.class_one import check_destinations, load_reference
from verified_lmfdb.produce.discriminant import (
    Discriminant,
    MinimalityInconclusive,
    PrattMinimality,
    prime_factors,
    require_minimality,
)
from verified_lmfdb.produce.ec_witness import atomic_write, invoke
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.knowl import Status, reference_rational
from verified_lmfdb.produce.numeric_recipe import choose_rank_recipe, encode_rat
from verified_lmfdb.produce.pari import CYPARI_VERSION, PARI_VERSION, session
from verified_lmfdb.produce.real_period_one_root import propose_one_root_enclosure
from verified_lmfdb.produce.real_period_three_roots import propose_three_root_enclosure
from verified_lmfdb.produce.tate import wild_data

RANK, SPECIAL, ABC = "ec.q.analytic_rank", "ec.special_value", "ec.q.abc_quality"
REAL_PERIOD = "ec.q.real_period"
SLOTS = {
    RANK: "analyticRank",
    SPECIAL: "specialValue",
    ABC: "abcQuality",
    REAL_PERIOD: "realPeriod",
}
CLAIM_FIELDS = {
    RANK: "analytic_rank",
    SPECIAL: "special_value",
    ABC: "abc_quality",
    REAL_PERIOD: "real_period",
}
PROPOSAL_FIELDS = {
    RANK: {"analytic_rank", "analytic_witness", "ap", "local_data", "minimality"},
    SPECIAL: {"special_value", "special_value_evidence"},
    ABC: {"abc_quality", "abc_quality_evidence"},
    REAL_PERIOD: {"real_period", "real_period_evidence", "minimality"},
}
PERIOD_BRACKETS = {"real_period_one_root", "real_period_three_roots"}
ATTACHMENTS = {
    "ec.q.faltings_height": "needs_lean_proof_attachment: IntegralCurveProofs.periodGeometry",
    "ec.regulator": "needs_checked_algebraic_rank_zero_or_certified_basis_and_regulator",
    "ec.q.analytic_sha_value": "needs_lean_proof_attachment: IntegralCurveProofs.analyticSha",
}
FACTOR_LIMIT = 10**12
DIGITS = 15


class NotAttempted(ValueError):
    """A recipe is outside this producer's supported domain."""


def decimal_center(value: Fraction) -> tuple[str, Fraction]:
    """Choose a decimal center and retain its exact value for the error radius."""
    scale = 10**DIGITS
    integer = round(value * scale)
    sign = "-" if integer < 0 else ""
    whole, rest = divmod(abs(integer), scale)
    return f"{sign}{whole}.{rest:0{DIGITS}d}", Fraction(integer, scale)


def propose_analytic(ainvs: list[int]) -> tuple[dict[str, Any], dict[str, Any]]:
    """Use independent arithmetic and exact interval recipes for orders 0 and 1."""
    e = Equation(*ainvs)
    if abs(e.discriminant) > FACTOR_LIMIT:
        raise NotAttempted("minimality_factorization_budget")
    try:
        factors = Discriminant.propose(ainvs.copy()).factors
    except MinimalityInconclusive as error:
        raise NotAttempted(str(error)) from error
    local = wild_data(e)
    if local is None:
        raise NotAttempted("no_supported_wild_tate_transcript")
    cypari, pari = session()
    try:
        curve = pari.ellinit(ainvs.copy())
        conductor = int(pari.ellglobalred(curve)[0])
        sign = int(pari.ellrootno(curve))
    except cypari.PariError as error:
        raise ValueError(f"PARI arithmetic proposal failed: {error}") from error
    recipe = choose_rank_recipe(ainvs, conductor, sign)
    if recipe is None:
        raise NotAttempted(
            "no_nonzero_order_zero_or_one_enclosure_within_recipe_budget"
        )
    lo, hi = recipe.special_bounds
    text, center = decimal_center((lo + hi) / 2)
    return {
        "minimality": factors,
        "local_data": local,
        "ap": recipe.prime_rows,
        "analytic_witness": recipe.body,
        "analytic_rank": recipe.order,
    }, {
        "special_value": text,
        "special_value_evidence": {"error": encode_rat(max(center - lo, hi - center))},
    }


def propose_abc(e: Equation) -> dict[str, Any]:
    """Factor the reduced abc triple and propose a decimal with a generous radius."""
    t = Fraction(e.c4**3, 1728 * e.discriminant)
    if t in (0, 1):
        raise NotAttempted("abc_quality_undefined_at_j_zero_or_1728")
    a, c = t.numerator, t.denominator
    b = c - a
    product = abs(a * b * c)
    if product > FACTOR_LIMIT:
        raise NotAttempted("abc_factorization_budget")
    factors = prime_factors(product)
    radical = prod(set(factors))
    with localcontext() as context:
        context.prec = 50
        approximation = Decimal(max(abs(a), abs(b), c)).ln() / Decimal(radical).ln()
    text, _ = decimal_center(Fraction(approximation))
    return {
        "abc_quality": text,
        "abc_quality_evidence": {"error": "1/1000000000000", "factors": factors},
    }


def propose_real_period(
    equation: Equation, staged_minimality: list[int] | PrattMinimality | None = None
) -> dict[str, Any]:
    """Propose the root bracket and period, reusing compatible minimality input."""
    discriminant = equation.discriminant
    if discriminant == 0:
        raise NotAttempted("singular_equation")
    if staged_minimality is None:
        if abs(discriminant) > FACTOR_LIMIT:
            raise NotAttempted("minimality_factorization_budget")
        factors = prime_factors(abs(discriminant))
    else:
        factors = (
            staged_minimality
            if isinstance(staged_minimality, list)
            else staged_minimality["primes"]
        )
        if any(p < 2 for p in factors) or prod(factors) != abs(discriminant):
            raise NotAttempted("incompatible_staged_minimality")
    try:
        require_minimality(equation, factors)
    except MinimalityInconclusive as error:
        raise NotAttempted(str(error)) from error
    if discriminant < 0:
        key, proposal = "real_period_one_root", propose_one_root_enclosure(equation)
    else:
        key, proposal = (
            "real_period_three_roots",
            propose_three_root_enclosure(equation),
        )
    if proposal is None:
        raise NotAttempted(f"{key}_inconclusive")
    bracket, report = proposal
    return {
        "minimality": factors if staged_minimality is None else staged_minimality,
        key: bracket,
        "real_period": report.reported,
        "real_period_evidence": {"error": encode_rat(report.error)},
    }


def witness(
    ainvs: tuple[int, ...], fields: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Combine numerical fragments and bind them to the original input equation."""
    candidate: dict[str, Any] = {}
    for fragment in fields.values():
        candidate.update(fragment)
    return {**candidate, "ainvs": list(ainvs)}


def verify(candidate: dict[str, Any], knowls: list[str]) -> str:
    """Replay the JSON and require each typed certificate projection."""
    with tempfile.TemporaryDirectory(prefix="produce-class-two-") as directory:
        work = Path(directory)
        (work / "witness.json").write_text(json.dumps(candidate), encoding="utf-8")
        commands = [
            "import VerifiedLmfdb.Tactic.CertifyEC",
            "set_option Elab.async false",
            '#time certify_ec Recipe from_json "witness.json"',
        ]
        commands.extend(
            f"example : Recipe.certificate.{SLOTS[knowl]}.isSome = true := rfl"
            for knowl in knowls
        )
        check = work / "Check.lean"
        check.write_text("\n".join(commands) + "\n", encoding="utf-8")
        return invoke([str(check)])


def exact_decimal(value: object) -> Fraction:
    """Read a finite JSON decimal or Sage real literal without rounding."""
    if isinstance(value, dict):
        tag, precision = value.get("__RealLiteral__"), value.get("prec")
        if (
            type(tag) is not int
            or tag != 0
            or type(precision) is not int
            or precision < 0
        ):
            raise ValueError("Invalid Sage real literal")
        value = value.get("data")
        if not isinstance(value, str):
            raise ValueError("Invalid Sage real literal")
    if type(value) is not int and not isinstance(value, str):
        raise ValueError("Expected an exact decimal")
    text = str(value)
    if len(text) > 512 or not re.fullmatch(
        r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]{1,3})?", text
    ):
        raise ValueError("Invalid or oversized decimal")
    return Fraction(text)


def comparison_claim(knowl: str, fields: dict[str, Any]) -> tuple[Fraction, Fraction]:
    """Decode a route's claim before replay, independently of the other fragments."""
    required = PROPOSAL_FIELDS[knowl]
    if not isinstance(fields, dict):
        raise ValueError(f"Expected an object of {knowl} proposal fields")
    routes = fields.keys() & PERIOD_BRACKETS if knowl == REAL_PERIOD else set()
    if fields.keys() != required | routes or len(routes) != int(knowl == REAL_PERIOD):
        raise ValueError(f"Expected exactly the {knowl} proposal fields")
    key = CLAIM_FIELDS[knowl]
    if knowl == RANK:
        rank = reference_rational(fields[key])
        if rank not in (0, 1):
            raise ValueError("Expected analytic order zero or one")
        return rank, Fraction(0)
    evidence = fields[f"{key}_evidence"]
    if not isinstance(evidence, dict):
        raise ValueError(f"Expected an error evidence object for {key}")
    radius = reference_rational(evidence.get("error"))
    if radius < 0:
        raise ValueError(f"Expected a nonnegative error radius for {key}")
    return exact_decimal(fields[key]), radius


def report_reference(
    value: object, center: Fraction, radius: Fraction
) -> dict[str, str]:
    """Compare the native reference after verification, using the accepted error bound."""
    if value is None:
        return {"status": "not_provided"}
    try:
        supplied = exact_decimal(value)
    except ValueError:
        return {"status": "invalid"}
    return {
        "status": (
            "within_verified_bound" if abs(supplied - center) <= radius else "mismatch"
        ),
        "supplied": encode_rat(supplied),
        "center": encode_rat(center),
        "error": encode_rat(radius),
    }


def propose_curve(
    ainvs: tuple[int, ...],
    *,
    staged_minimality: list[int] | PrattMinimality | None = None,
) -> tuple[
    dict[str, dict[str, Any]],
    dict[str, dict[str, Any]],
    dict[str, tuple[Fraction, Fraction]],
]:
    """Propose the numerical claims and report omissions without invoking Lean."""
    e = Equation(*ainvs)
    if not e.discriminant:
        raise ValueError("singular_input")

    results: dict[str, dict[str, Any]] = {
        k: {"status": Status.NOT_ATTEMPTED, "reason": reason}
        for k, reason in ATTACHMENTS.items()
    }
    proposals: dict[str, dict[str, Any]] = {}
    comparisons: dict[str, tuple[Fraction, Fraction]] = {}
    for knowls, propose in (
        ((RANK, SPECIAL), lambda: propose_analytic(list(ainvs))),
        ((ABC,), lambda: (propose_abc(e),)),
        ((REAL_PERIOD,), lambda: (propose_real_period(e, staged_minimality),)),
    ):
        try:
            fragments = propose()
        except ValueError as error:
            status = (
                Status.NOT_ATTEMPTED
                if isinstance(error, NotAttempted)
                else Status.GENERATION_FAILED
            )
            for knowl in knowls:
                results[knowl] = {"status": status, "reason": str(error)}
        else:
            for knowl, fields in zip(knowls, fragments, strict=True):
                if knowl == SPECIAL and RANK not in proposals:
                    results[knowl] = {
                        "status": Status.NOT_ATTEMPTED,
                        "reason": "analytic_proposal_is_invalid",
                    }
                    continue
                try:
                    comparisons[knowl] = comparison_claim(knowl, fields)
                except ValueError as error:
                    results[knowl] = {
                        "status": Status.GENERATION_FAILED,
                        "reason": str(error),
                    }
                else:
                    proposals[knowl] = fields

    return proposals, results, comparisons


def generate(source: Path, output: Path) -> dict[str, Any]:
    """Propose independently, isolate rejected routes, and publish checked JSON."""
    check_destinations([source], [output])
    reference = load_reference(source)
    raw = reference.get("ainvs")
    if (
        not isinstance(raw, list)
        or len(raw) != 5
        or any(type(a) is not int for a in raw)
    ):
        raise ValueError("Expected five integer Weierstrass coefficients in ainvs")
    ainvs = tuple(raw)
    proposals, results, comparisons = propose_curve(ainvs)

    accepted = proposals
    if proposals:
        try:
            verify(witness(ainvs, proposals), list(proposals))
        except ValueError:
            accepted = {}
            for knowl, fields in proposals.items():
                if knowl == SPECIAL and RANK not in accepted:
                    results[knowl] = {
                        "status": Status.NOT_ATTEMPTED,
                        "reason": "analytic_payload_did_not_verify",
                    }
                    continue
                attempt = {**accepted, knowl: fields}
                try:
                    verify(witness(ainvs, attempt), list(attempt))
                except ValueError as error:
                    results[knowl] = {
                        "status": Status.REJECTED_BY_CHECKER,
                        "reason": str(error),
                    }
                else:
                    accepted = attempt

    report: dict[str, Any] = {"input": str(source), "knowls": results}
    if not accepted:
        return {**report, "error": "No class 2 projection verified"}
    candidate = witness(ainvs, accepted)
    for knowl in accepted:
        provenance = {"kind": "computed"}
        if knowl in (RANK, SPECIAL):
            provenance = {
                "kind": "oracle",
                "function": "ellglobalred, ellrootno",
                "pari": PARI_VERSION,
                "cypari2": CYPARI_VERSION,
            }
        results[knowl] = {
            "status": Status.VERIFIED,
            "reason": f"Lean emitted {SLOTS[knowl]}",
            "provenance": provenance,
        }
        results[knowl]["reference"] = report_reference(
            reference.get(CLAIM_FIELDS[knowl]), *comparisons[knowl]
        )
    check_destinations([source], [output])
    atomic_write(output, (json.dumps(candidate, indent=2) + "\n").encode("utf-8"))
    return {**report, "output": str(output)}


def main(
    input: Annotated[Path, typer.Argument()],
    output: Annotated[Path, typer.Option()],
) -> None:
    """Generate and verify the supported numerical knowls for a curve."""
    checkout()
    report: dict[str, Any]
    try:
        report = generate(input, output)
    except (OSError, ValueError) as error:
        report = {"error": str(error)}
    typer.echo(json.dumps(report, sort_keys=True))
    failures = {Status.GENERATION_FAILED, Status.REJECTED_BY_CHECKER}
    if "error" in report or any(
        result["status"] in failures for result in report["knowls"].values()
    ):
        raise typer.Exit(1)
