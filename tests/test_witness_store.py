"""Round-trip exact candidates and distinguish historical from fresh Lean audits."""

import json
import os
from pathlib import Path
from typing import Any

import pytest
from typer.testing import CliRunner

from verified_lmfdb.cli import app
from verified_lmfdb.produce import store
from verified_lmfdb.produce.store import Request, StoredWitness, database_session

ROOT = Path(__file__).resolve().parents[1]
MATRIX = ROOT / "tests/VerifiedLmfdbTests/Fixtures/LmfdbCI.lean"
J = "ec.j_invariant"
CONDUCTOR = "ec.q.conductor"
ANALYTIC_RANK = "ec.q.analytic_rank"
MODULARITY = "VerifiedLmfdb.Assumptions.ellipticModularity"
LEAN_REQUIRED = pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)


def test_inputs_are_bound_by_exact_json_values_and_not_object_key_order(
    tmp_path: Path,
) -> None:
    source = tmp_path / "request.json"
    source.write_text(
        '{"ainvs":[0,0,1,-1,0],"inputs":{"x":true,"y":0.1234567890123456789}}'
    )
    request = Request.read(source)
    source.write_text(
        '{"inputs":{"y":0.1234567890123456789,"x":true},"ainvs":[0,0,1,-1,0]}'
    )
    assert Request.read(source).key() == request.key()

    request.bind(b'{"x":true,"y":0.1234567890123456789}')
    for altered in (
        b'{"x":1,"y":0.1234567890123456789}',
        b'{"x":true,"y":"0.1234567890123456789"}',
    ):
        with pytest.raises(ValueError, match="Candidate differs from replay inputs"):
            request.bind(altered)


def test_cli_revalidates_each_reuse_and_preserves_the_historical_report(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    revisions = iter(("put revision", "replay revision", "reuse revision"))
    candidate = b'{"ainvs":[0,0,1,-1,0],"jinv":[110592,37]}'
    provenance = tmp_path / "provenance.json"
    provenance.write_text('{"source":"snapshot","generator_version":2.25}')
    req = tmp_path / "request.json"
    req.write_text('{"ainvs":[0,0,1,-1,0]}')
    witness = tmp_path / "candidate.json"
    witness.write_bytes(candidate)
    db = tmp_path / "witnesses.sqlite"
    output = tmp_path / "replayed.json"

    def audit(data: bytes, ainvs: tuple[int, ...], knowl: str) -> dict[str, Any]:
        assert data == candidate
        assert ainvs == (0, 0, 1, -1, 0)
        assert knowl == J
        return {"verifier_revision": next(revisions), "domain": "finite"}

    monkeypatch.setattr(store, "audit", audit)
    cli = CliRunner()
    options = ["--request", str(req), "--database", str(db)]
    for command, positional, trailing, expected in (
        ("put", [str(witness)], ["--provenance", str(provenance)], "put revision"),
        ("replay", [], [], "replay revision"),
        ("reuse", [], ["--output", str(output)], "reuse revision"),
    ):
        response = cli.invoke(
            app, ["store", command, J, *positional, *options, *trailing]
        )
        assert response.exit_code == 0, response.output
        report = json.loads(response.output)
        assert report["validation"]["verifier_revision"] == expected
        assert report["provenance"] == {"source": "snapshot", "generator_version": 2.25}
        if command != "put":
            assert report["stored_validation"]["verifier_revision"] == "put revision"
    assert output.read_bytes() == candidate

    req.write_text('{"ainvs":[0,0,0,-1,0]}')
    response = cli.invoke(app, ["store", "reuse", J, *options, "--output", str(output)])
    assert response.exit_code == 1
    assert "No stored candidate" in response.output
    assert output.read_bytes() == candidate


def test_replay_rejects_corrupted_database_bytes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    request = Request((0, 0, 1, -1, 0), {})
    candidate = b'{"ainvs":[0,0,1,-1,0],"jinv":[110592,37]}'
    database = tmp_path / "store.sqlite"
    audits = []

    def audit(data: bytes, _: tuple[int, ...], knowl: str) -> dict[str, Any]:
        audits.append(knowl)
        return {"verifier_revision": "recorded", "domain": "finite"}

    monkeypatch.setattr(store, "audit", audit)
    store.save(database, J, request, candidate)
    with database_session(database) as session:
        row = session.get(StoredWitness, (J, request.key()))
        assert row is not None
        row.candidate = b"{}"
        session.commit()
    with pytest.raises(ValueError, match="Stored candidate digest mismatch"):
        store.replay(database, J, request)
    assert audits == [J]


@LEAN_REQUIRED
def test_all_ten_matrix_curves_round_trip(tmp_path: Path) -> None:
    entries = MATRIX.read_text().split(' from_json "../../fixtures/lmfdb/')[1:11]
    assert len(entries) == 10
    db = tmp_path / "store.sqlite"
    for entry in entries:
        fixture = ROOT / "tests/fixtures/lmfdb" / entry.split('"', 1)[0]
        source = json.loads(fixture.read_text())
        request = Request(tuple(source["ainvs"]), {})
        candidate = json.dumps(
            {"ainvs": source["ainvs"], "jinv": source["jinv"]}
        ).encode()
        stored = store.save(db, J, request, candidate)
        replayed, report = store.replay(db, J, request)
        assert replayed == candidate
        assert report["stored_validation"] == stored["validation"]
        current = report["validation"]
        assert current["verifier_revision"]
        assert current["domain"] == "finite"
        assert current["typed_proof"]["project_assumptions"] == []
        assert current["typed_proof"]["explicit_hypotheses"] == []


@LEAN_REQUIRED
def test_mixed_certificate_audits_finite_and_analytic_proofs_independently(
    tmp_path: Path,
) -> None:
    db = tmp_path / "store.sqlite"
    evidence = json.loads((ROOT / "data/witnesses/11a1.json").read_text())
    ainvs = tuple(map(int, evidence["subject"]["ainvs"]))
    candidate = json.dumps(
        {
            "ainvs": ainvs,
            "conductor": 11,
            "analytic_rank": 0,
            "analytic_witness": evidence,
        }
    ).encode()
    request = Request(ainvs, {"conductor": 11})
    finite = store.save(db, CONDUCTOR, request, candidate)["validation"]
    analytic = store.save(db, ANALYTIC_RANK, request, candidate)["validation"]
    assert finite["domain"] == "finite"
    assert analytic["domain"] == "analytic"
    for audit in (finite, analytic):
        assert audit["typed_proof"]["project_assumptions"] == []
        assert any(
            "ArithmeticModularRealization" in hypothesis
            for hypothesis in audit["typed_proof"]["explicit_hypotheses"]
        )
        assert audit["legacy_proof"]["project_assumptions"] == [MODULARITY]
    _, replayed = store.replay(db, ANALYTIC_RANK, request)
    assert replayed["stored_validation"] == analytic
    assert replayed["validation"] == analytic


@LEAN_REQUIRED
def test_present_input_is_not_enough_when_the_typed_fact_is_absent(
    tmp_path: Path,
) -> None:
    db = tmp_path / "store.sqlite"
    request = Request((0, 0, 1, -1, 0), {})
    candidate = b'{"ainvs":[0,0,1,-1,0],"conductor":37}'
    with pytest.raises(ValueError, match="does not provide the requested typed fact"):
        store.save(db, CONDUCTOR, request, candidate)
    assert not db.exists()
