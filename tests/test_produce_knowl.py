"""Check that the first knowl generator proposes JSON and Lean verifies the Fact."""

import json
import os
from dataclasses import replace
from pathlib import Path

import pytest
from typer.testing import CliRunner

from verified_lmfdb.cli import app
from verified_lmfdb.produce.knowl import (
    GENERATORS,
    Status,
    compare_reference,
    generate,
    j_invariant,
)

J = "ec.j_invariant"


@pytest.mark.parametrize("ainvs", [[0, 1], [0, 1, 0, False, 4], [0, 1, 0, "0", 4]])
def test_invalid_equation_reports_generation_failure(
    tmp_path: Path, ainvs: list
) -> None:
    source = tmp_path / "input.json"
    output = tmp_path / "output.json"
    source.write_text(json.dumps({"ainvs": ainvs}))
    result = generate(J, source, output)
    assert result.status == Status.GENERATION_FAILED
    assert not output.exists()


def test_unregistered_knowl_is_not_attempted(tmp_path: Path) -> None:
    source = tmp_path / "input.json"
    output = tmp_path / "output.json"
    result = generate("ec.unregistered", source, output)
    assert result.status == Status.NOT_ATTEMPTED
    assert not output.exists()


@pytest.mark.parametrize(
    ("value", "expected"),
    [
        ("-4/7", "match"),
        (["-8", "14"], "match"),
        (0, "mismatch"),
        ([-4, 0], "invalid"),
        (False, "invalid"),
        (None, "not_provided"),
    ],
)
def test_reference_comparison_is_exact(value: object, expected: str) -> None:
    assert compare_reference(value, [-4, 7])["status"] == expected


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_j_invariant_round_trips_and_corruption_is_rejected(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = tmp_path / "input.json"
    output = tmp_path / "output.json"
    command = ["produce", "knowl", J, str(source), "--output", str(output)]
    runner = CliRunner()
    for claim, comparison in (([-4, 7], "match"), ([999, 1], "mismatch")):
        source.write_text(json.dumps({"ainvs": [0, 1, 0, 0, 4], "jinv": claim}))
        result = runner.invoke(app, command)
        assert result.exit_code == 0, result.output
        row = json.loads(result.stdout)[J]
        assert row["status"] == Status.VERIFIED
        assert row["provenance"]["pari"] == "2.19.1"
        assert row["reference"] == {
            "status": comparison,
            "claimed": claim,
            "verified": [-4, 7],
        }
        assert json.loads(output.read_text()) == {
            "ainvs": [0, 1, 0, 0, 4],
            "jinv": [-4, 7],
        }

    original = output.read_bytes()
    monkeypatch.setitem(
        GENERATORS, J, replace(GENERATORS[J], propose=lambda _: {"jinv": [1, 1]})
    )
    rejected = runner.invoke(app, command)
    assert rejected.exit_code == 1, rejected.output
    assert json.loads(rejected.stdout)[J]["status"] == Status.REJECTED_BY_CHECKER
    assert output.read_bytes() == original


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_proposer_cannot_substitute_the_checked_subject(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = tmp_path / "input.json"
    output = tmp_path / "output.json"
    source.write_text(json.dumps({"ainvs": [0, 1, 0, 0, 4]}))
    prior = b'{"ainvs":[0,1,0,0,4],"jinv":[-4,7]}\n'
    output.write_bytes(prior)

    def propose_other_curve(ainvs: list[int]) -> dict[str, list[int]]:
        ainvs[:] = [0, 0, 0, -1, 0]
        candidate = j_invariant(ainvs)
        assert candidate == [1728, 1]
        return {"jinv": candidate}

    monkeypatch.setitem(
        GENERATORS, J, replace(GENERATORS[J], propose=propose_other_curve)
    )
    result = generate(J, source, output)
    assert result.status == Status.REJECTED_BY_CHECKER
    assert output.read_bytes() == prior
