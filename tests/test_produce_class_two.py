"""Check the numerical proposer and require replay through the public Lean API."""

import json
import os
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from verified_lmfdb.produce import class_two
from verified_lmfdb.produce.class_two import (
    ABC,
    ATTACHMENTS,
    RANK,
    REAL_PERIOD,
    SPECIAL,
)
from verified_lmfdb.produce.equation import primes
from verified_lmfdb.produce.knowl import Status
from verified_lmfdb.produce.numeric_recipe import choose_rank_recipe, rank_recipe

ROOT = Path(__file__).resolve().parents[1]
LEAN_REQUIRED = pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
CURVES = {
    "11a1": [0, -1, 1, -10, -20],
    "37a1": [0, 0, 1, -1, 0],
    "112a2": [0, 1, 0, 0, 4],
}
RANK_ONE_286_B1 = [1, 1, 0, -33, 61]


@pytest.mark.parametrize("label", CURVES)
def test_exact_recipe_matches_existing_lean_payload(label: str) -> None:
    golden = json.loads((ROOT / "data" / "witnesses" / f"{label}.json").read_text())
    params = golden["parameters"]
    recipe = rank_recipe(
        CURVES[label],
        int(golden["subject"]["conductor"]),
        1 if golden["rank"] == "0" else -1,
        int(params["terms"]),
        int(params["steps_per_unit"]),
        int(params["cutoff"]),
    )
    assert recipe is not None
    assert recipe.body == {key: golden[key] for key in recipe.body}
    assert recipe.prime_rows == [
        [p, int(golden["coefficients"][p - 1])] for p in primes(int(params["terms"]))
    ]


def test_reference_decimal_parsing() -> None:
    assert (
        class_two.report_reference(
            {"__RealLiteral__": 0, "prec": 53, "data": "1.001e0"},
            Fraction(1),
            Fraction(1, 1000),
        )["status"]
        == "within_verified_bound"
    )
    assert class_two.report_reference("1e1000000", Fraction(1), Fraction(0)) == {
        "status": "invalid"
    }


def test_rank_one_schedule_above_old_conductor_range() -> None:
    recipe = choose_rank_recipe(RANK_ONE_286_B1, 286, -1)
    assert recipe is not None
    assert recipe.order == 1
    assert recipe.special_bounds[0] > 0
    assert int(recipe.body["parameters"]["cutoff"]) < 33


@LEAN_REQUIRED
def test_replay_recovered_rank_one_and_special_value() -> None:
    rank, special = class_two.propose_analytic(RANK_ONE_286_B1)
    assert rank["analytic_rank"] == 1
    candidate = class_two.witness(
        tuple(RANK_ONE_286_B1), {RANK: rank, SPECIAL: special}
    )
    class_two.verify(candidate, [RANK, SPECIAL])


def test_keeps_independent_abc_when_analytic_route_rejects(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source, output = tmp_path / "input.json", tmp_path / "output.json"
    source.write_text(json.dumps({"ainvs": CURVES["112a2"]}))
    monkeypatch.setattr(
        class_two,
        "propose_analytic",
        lambda _: (
            {
                "analytic_rank": 1,
                "analytic_witness": {},
                "ap": [],
                "local_data": {},
                "minimality": [],
            },
            {"special_value": "1", "special_value_evidence": {"error": "0/1"}},
        ),
    )

    def verify(candidate: dict[str, Any], knowls: list[str]) -> str:
        if RANK in knowls:
            raise ValueError("bad payload")
        assert knowls in ([ABC], [ABC, REAL_PERIOD])
        assert candidate["ainvs"] == CURVES["112a2"]
        return ""

    monkeypatch.setattr(class_two, "verify", verify)
    result = class_two.generate(source, output)
    assert result["knowls"][RANK]["status"] == Status.REJECTED_BY_CHECKER
    assert result["knowls"][SPECIAL]["status"] == Status.NOT_ATTEMPTED
    assert result["knowls"][ABC]["status"] == Status.VERIFIED
    assert "analytic_rank" not in json.loads(output.read_text())


@LEAN_REQUIRED
@pytest.mark.parametrize(
    ("label", "order", "value"),
    [("11a1", 0, "0.2538418608559107"), ("37a1", 1, "0.305999773834")],
)
def test_blind_rank_and_value(
    label: str, order: int, value: str, tmp_path: Path
) -> None:
    source, output = tmp_path / "input.json", tmp_path / "output.json"
    reference = {"ainvs": CURVES[label], "analytic_rank": order, "special_value": value}
    source.write_text(json.dumps(reference))
    result = class_two.generate(source, output)
    assert result["knowls"][RANK]["reference"]["status"] == "within_verified_bound"
    assert result["knowls"][SPECIAL]["reference"]["status"] == "within_verified_bound"
    assert all(
        result["knowls"][knowl]["status"] == Status.NOT_ATTEMPTED
        for knowl in ATTACHMENTS
    )
    observed = output.read_bytes()

    reference.update(analytic_rank=9, special_value="-100")
    source.write_text(json.dumps(reference))
    altered = class_two.generate(source, output)
    assert altered["knowls"][RANK]["reference"]["status"] == "mismatch"
    assert altered["knowls"][SPECIAL]["reference"]["status"] == "mismatch"
    assert output.read_bytes() == observed

    corrupted = json.loads(observed)
    corrupted["analytic_witness"]["evaluator"]["tail"] = "0/1"
    with pytest.raises(ValueError, match="decide"):
        class_two.verify(corrupted, [RANK])

    corrupted = json.loads(observed)
    rows = corrupted["ap"]
    assert [p for p, _ in rows] == primes(
        int(corrupted["analytic_witness"]["parameters"]["terms"])
    )
    rows[-1][1] += 1
    with pytest.raises(ValueError, match="prime_coefficients_valid"):
        class_two.verify(corrupted, [RANK])


@LEAN_REQUIRED
def test_missing_rank_claim_keeps_independent_abc(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source, output = tmp_path / "input.json", tmp_path / "output.json"
    source.write_text(json.dumps({"ainvs": CURVES["112a2"]}))
    propose = class_two.propose_analytic

    def omit_rank(ainvs: list[int]) -> tuple[dict[str, Any], dict[str, Any]]:
        rank, special = propose(ainvs)
        del rank["analytic_rank"]
        return rank, special

    monkeypatch.setattr(class_two, "propose_analytic", omit_rank)
    result = class_two.generate(source, output)
    assert result["knowls"][RANK]["status"] == Status.GENERATION_FAILED
    assert result["knowls"][SPECIAL]["status"] == Status.NOT_ATTEMPTED
    assert result["knowls"][ABC]["status"] == Status.VERIFIED
    saved = json.loads(output.read_text())
    assert {"ainvs", "abc_quality", "abc_quality_evidence"} <= saved.keys()
    assert "analytic_rank" not in saved and "special_value" not in saved


@LEAN_REQUIRED
def test_abc_from_the_equation_with_ratio_pair(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    propose = class_two.propose_abc

    def pair_error(e: class_two.Equation) -> dict[str, Any]:
        candidate = propose(e)
        candidate["abc_quality_evidence"]["error"] = [1, 10**12]
        return candidate

    monkeypatch.setattr(class_two, "propose_abc", pair_error)
    source, output = tmp_path / "input.json", tmp_path / "output.json"
    source.write_text(json.dumps({"ainvs": CURVES["112a2"], "abc_quality": "-1"}))
    result = class_two.generate(source, output)
    assert result["knowls"][ABC]["status"] == Status.VERIFIED
    assert result["knowls"][ABC]["reference"]["status"] == "mismatch"
    assert result["knowls"][ABC]["reference"]["error"] == "1/1000000000000"
    assert result["knowls"][RANK]["status"] == Status.VERIFIED
    assert result["knowls"][SPECIAL]["status"] == Status.VERIFIED
    assert json.loads(output.read_text())["abc_quality_evidence"]["factors"] == [
        2,
        2,
        2,
        2,
        3,
        3,
        3,
        5,
        5,
        7,
        11,
        11,
    ]
