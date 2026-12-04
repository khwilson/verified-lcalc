"""Project display values from the exact candidate of a completed batch check."""

import json
from decimal import Decimal, DecimalException, localcontext
from typing import Any

from verified_lmfdb.produce.class_one import LOCAL_PROJECTIONS, MINIMAL, PROJECTIONS
from verified_lmfdb.produce.class_two import ABC, CLAIM_FIELDS, SPECIAL

FIELD_LABELS = {
    "absD": "Absolute minimal discriminant",
    "ainvs": "Globally minimal coefficients",
    "anlist": "Coefficients aₙ starting at n = 1",
    "ap": "Prime and coefficient pairs (p, aₚ)",
    "bad_primes": "Bad primes",
    "global_root_number": "Global root number",
    "intrinsic_torsion": "Intrinsic torsion order",
    "jinv": "j-invariant",
    "local_data": "Local arithmetic transcripts",
    "num_bad_primes": "Number of bad primes",
    "potential_good_reduction": "Everywhere potentially good reduction",
    "signD": "Discriminant sign",
    "squarefree_disc": "Absolute discriminant is squarefree",
    "torsion": "Torsion order",
    "torsion_bound": "Torsion divisor and good-reduction primes",
    "torsion_generator_orders": "Exact orders of submitted torsion points",
    "torsion_generators": "Submitted torsion points",
}


def display_value(label: str, value: Any) -> dict[str, str]:
    """Serialize before sending values to JavaScript to preserve exact large numbers."""
    if isinstance(value, str):
        text = value
    elif isinstance(value, bool):
        text = "Yes" if value else "No"
    else:
        text = json.dumps(value, ensure_ascii=False)
    result = {"label": label, "text": text}
    if isinstance(value, list) and len(value) > 8:
        prefix = json.dumps(value[:5], ensure_ascii=False)
        result["preview"] = f"{prefix[:-1]}, …] ({len(value)} entries)"
    if isinstance(value, str) and len(value) > 48 and "/" in value:
        try:
            result["preview"] = f"≈ {rounded_preview(value)}"
        except DecimalException:
            pass
    return result


def checked_values(knowl: str, witness: dict[str, Any]) -> list[dict[str, str]]:
    """Read values bound by the batch runner's checked projection for this knowl."""
    if knowl in CLAIM_FIELDS:
        key = CLAIM_FIELDS[knowl]
        captured = []
        if key in witness:
            captured.append(
                display_value(key.replace("_", " ").capitalize(), witness[key])
            )
        if knowl in (SPECIAL, ABC):
            error = witness.get(f"{key}_evidence", {}).get("error")
            if error is not None:
                captured.append(display_value("Maximum absolute error", error))
        return captured
    if local := LOCAL_PROJECTIONS.get(knowl):
        field, _ = local
        rows = [row for row in witness.get("local_invariants", []) if field in row]
        values = (
            [row["prime"] for row in rows]
            if field == "prime"
            else [[row["prime"], row[field]] for row in rows]
        )
        title = (
            "Local primes"
            if field == "prime"
            else f"Prime and {field.replace('_', ' ')} pairs"
        )
        return [display_value(title, values)] if rows else []
    if contract := PROJECTIONS.get(knowl):
        if knowl == MINIMAL:
            return [display_value(FIELD_LABELS["ainvs"], witness["ainvs"])]
        return [
            display_value(
                FIELD_LABELS.get(key, key.replace("_", " ").capitalize()),
                witness[key][1:] if key == "anlist" else witness[key],
            )
            for key in (*contract.fields, *contract.optional)
            if key in witness
        ]
    return []


def rounded_preview(value: str) -> str:
    """Render an approximate decimal without passing the rational through a float."""
    numerator, _, denominator = value.partition("/")
    with localcontext() as context:
        context.prec = 8
        return format(Decimal(numerator) / Decimal(denominator or "1"), ".8g")


def rank_precision(witness: dict[str, Any]) -> list[dict[str, str]]:
    """Show the evaluator payload checked as part of this rank route."""
    rank = witness.get("analytic_witness")
    if not isinstance(rank, dict) or rank.get("schema") != "lcalc.ec-rank.v1":
        return []
    params = rank["parameters"]
    central = str(rank["rank"]) == "0"
    rows = [
        display_value("Precision policy (bits)", params["precision_bits"]),
        display_value("Dirichlet coefficients used", params["terms"]),
    ]
    if not central:
        rows.extend(
            [
                display_value(
                    "Quadrature cells per unit interval", params["steps_per_unit"]
                ),
                display_value("Quadrature cutoff", params["cutoff"]),
            ]
        )
    lower, upper = rank["enclosure"]["real"]
    tail = rank["evaluator"]["tail"]
    label = (
        "Central value enclosure"
        if central
        else "Normalized derivative integral enclosure"
    )
    rows.extend(
        [
            {"label": label, "text": f"[{lower}, {upper}]"},
            {"label": "Omitted tail bound", "text": tail},
        ]
    )
    try:
        rows[-2]["preview"] = f"≈ [{rounded_preview(lower)}, {rounded_preview(upper)}]"
        rows[-1]["preview"] = f"≈ {rounded_preview(tail)}"
    except DecimalException:
        pass
    return rows
