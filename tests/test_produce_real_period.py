"""Generate and replay equation-only real-period reports in the bulk path."""

import json
import os
import sqlite3
from contextlib import closing
from fractions import Fraction
from pathlib import Path

import pytest

from verified_lmfdb.bench import witness_pipeline
from verified_lmfdb.produce import class_one, class_two, populate_store
from verified_lmfdb.produce.discriminant import Discriminant
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.knowl import Status
from verified_lmfdb.produce.real_period import GlobalMinimalityFact
from verified_lmfdb.produce.real_period_one_root import generate_real_period_one_root
from verified_lmfdb.produce.real_period_three_roots import (
    generate_real_period_three_roots,
)

PERIOD = class_two.REAL_PERIOD
CURVES = {
    "11.a2": ((0, -1, 1, -10, -20), 11, "real_period_one_root"),
    "17.a2": ((1, -1, 1, -6, -4), 17, "real_period_three_roots"),
}


def test_period_routes_require_the_same_equation() -> None:
    one = Equation(*CURVES["11.a2"][0])
    three = Equation(*CURVES["17.a2"][0])
    for generate, curve in (
        (generate_real_period_one_root, one),
        (generate_real_period_three_roots, three),
    ):
        proposal = generate(curve, GlobalMinimalityFact(curve))
        assert proposal is not None
        witness, report = proposal
        assert witness["precision_bits"] == 64
        assert witness["steps"] == 6
        assert Fraction(report.reported) > 0
        assert 0 < report.error < Fraction(1, 10**12)
    assert generate_real_period_one_root(one, GlobalMinimalityFact(three)) is None
    assert generate_real_period_three_roots(one, GlobalMinimalityFact(one)) is None


def test_omits_an_inconclusive_period_without_discarding_other_routes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(class_two, "propose_one_root_enclosure", lambda _eq: None)
    monkeypatch.setattr(
        class_two,
        "propose_abc",
        lambda _eq: {"abc_quality": "1", "abc_quality_evidence": {"error": "1/1000"}},
    )
    candidates, results, _ = class_two.propose_curve(CURVES["11.a2"][0])
    assert PERIOD not in candidates
    assert results[PERIOD] == {
        "status": Status.NOT_ATTEMPTED,
        "reason": "real_period_one_root_inconclusive",
    }
    assert class_two.ABC in candidates


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_equation_only_periods_replay_and_store_checked_enclosures(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def omit(_equation: object) -> None:
        raise class_two.NotAttempted("independent_route_disabled_in_test")

    monkeypatch.setattr(class_two, "propose_analytic", omit)
    monkeypatch.setattr(class_two, "propose_abc", omit)
    monkeypatch.setattr(class_one, "propose", lambda *_args: class_one.CurveRun())
    candidates = []
    rows = []
    for i, (label, (ainvs, conductor, key)) in enumerate(CURVES.items()):
        reference, output = (
            tmp_path / f"{label}-input.json",
            tmp_path / f"{label}-class2.json",
        )
        reference.write_text(json.dumps({"ainvs": ainvs}), encoding="utf-8")
        result = class_two.generate(reference, output)
        assert result["knowls"][PERIOD]["status"] == Status.VERIFIED
        assert result["knowls"][PERIOD]["reference"] == {"status": "not_provided"}

        candidate = witness_pipeline.generate(
            witness_pipeline.Curve(label, ainvs),
            tmp_path / f"{label}.json",
            None,
            ValueError,
        )
        assert key in json.loads(candidate.path.read_bytes())
        candidates.append(candidate)
        rows.append((i, label, conductor, json.dumps(ainvs), 0, "{}"))

    witness_pipeline.validate(candidates, 0, tmp_path)
    with closing(sqlite3.connect(":memory:")) as database:
        populate_store.seed(database, {}, rows)
        with database:
            populate_store.store_batch(database, candidates)
        for candidate in candidates:
            record = database.execute(
                "SELECT status, detail_json FROM lmfdb_knowl_results_v1 WHERE label = ? AND knowl = ?",
                (candidate.label, PERIOD),
            ).fetchone()
            assert record is not None
            status, detail = record
            witness = json.loads(candidate.path.read_bytes())
            assert status == Status.VERIFIED, detail
            assert json.loads(detail)["enclosure"] == {
                "reported": witness["real_period"],
                "error": witness["real_period_evidence"]["error"],
            }

    one = json.loads(candidates[0].path.read_bytes())
    with pytest.raises(ValueError, match="Unverified Recipe real period"):
        class_two.verify({**one, "real_period_evidence": {"error": "0/1"}}, [PERIOD])
    with pytest.raises(ValueError, match="Unverified Recipe real period"):
        class_two.verify(
            {
                **one,
                "real_period_one_root": {
                    **one["real_period_one_root"],
                    "root": ["0", "1"],
                },
            },
            [PERIOD],
        )


def test_bulk_period_reuses_staged_minimality_above_factorization_budget(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ainvs = (0, 0, 0, 0, 1616615)
    disc = Discriminant.propose(list(ainvs))
    assert abs(disc.value) > class_two.FACTOR_LIMIT
    with pytest.raises(class_two.NotAttempted, match="minimality_factorization_budget"):
        class_two.propose_real_period(Equation(*ainvs))
    with pytest.raises(class_two.NotAttempted, match="incompatible_staged_minimality"):
        class_two.propose_real_period(Equation(*ainvs), disc.factors[1:])

    finite = class_one.CurveRun()
    finite.propose(class_one.MINIMAL, fields={"minimality": disc.factors})
    monkeypatch.setattr(class_one, "propose", lambda *_args: finite)
    candidate = witness_pipeline.generate(
        witness_pipeline.Curve("large-discriminant", ainvs),
        tmp_path / "witness.json",
        None,
        ValueError,
    )
    witness = json.loads(candidate.path.read_bytes())
    assert candidate.checks.get(PERIOD)
    assert witness["minimality"] == disc.factors
    assert "real_period_one_root" in witness
    if os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") == "1":
        witness_pipeline.validate([candidate], 0, tmp_path)
        assert candidate.command_error is None
        assert candidate.outcomes[PERIOD]["status"] == Status.VERIFIED
