"""Round-trip exact candidates and distinguish historical from fresh Lean audits."""

import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest
from typer.testing import CliRunner

from verified_lmfdb.cli import app
from verified_lmfdb.lean import lock
from verified_lmfdb.produce import store, store_replay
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


@pytest.mark.parametrize("suffix", ["-journal", "-wal", "-shm"])
def test_sqlite_sidecars_are_protected_inputs_and_outputs(
    tmp_path: Path, suffix: str
) -> None:
    database = tmp_path / "w.sqlite"
    sidecar = database.with_name(database.name + suffix)
    request = tmp_path / "request.json"
    request.write_text('{"ainvs":[0,1,0,0,4]}')
    candidate = b'{"ainvs":[0,1,0,0,4],"jinv":[-4,7]}'
    sidecar.write_bytes(candidate)
    options = ["--database", str(database), "--request", str(request)]
    cli = CliRunner()
    for command in (["put", J, str(sidecar)], ["reuse", J, "--output", str(sidecar)]):
        response = cli.invoke(app, ["store", *command, *options])
        assert response.exit_code == 1
        assert "aliases a protected input" in response.output
        assert sidecar.read_bytes() == candidate
        assert not database.exists()


@pytest.mark.parametrize(
    "axiom",
    [MODULARITY, "VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank"],
)
def test_finite_typed_proof_cannot_use_project_axioms(axiom: str) -> None:
    report = {
        "proof_axioms": [axiom],
        "legacy_axioms": [],
        "statement": "",
        "explicit_hypotheses": [],
    }
    with pytest.raises(ValueError, match="Unexpected typed proof axioms"):
        store_replay.validation_report(
            report, store_replay.ROUTES[J], "revision", {}, {}
        )
    report["proof_axioms"], report["legacy_axioms"] = [], [axiom]
    with pytest.raises(ValueError, match="Unexpected legacy proof axioms"):
        store_replay.validation_report(
            report, store_replay.ROUTES[J], "revision", {}, {}
        )
    if axiom != MODULARITY:
        with pytest.raises(ValueError, match="Unexpected legacy proof axioms"):
            store_replay.validation_report(
                report, store_replay.ROUTES[ANALYTIC_RANK], "revision", {}, {}
            )


@LEAN_REQUIRED
def test_grouped_fact_reuse_requires_the_requested_component(tmp_path: Path) -> None:
    db = tmp_path / "store.sqlite"
    request_path = tmp_path / "request.json"
    output = tmp_path / "existing.json"
    candidate_path = tmp_path / "candidate.json"
    equation = [0, 1, 0, 0, 4]
    knowl = "ec.discriminant"
    cli = CliRunner()
    options = ["--database", str(db), "--request", str(request_path)]
    request_path.write_text(json.dumps({"ainvs": equation, "inputs": {"signD": -1}}))
    sign_only = json.dumps({"ainvs": equation, "signD": -1}).encode()
    candidate_path.write_bytes(sign_only)
    response = cli.invoke(app, ["store", "put", knowl, str(candidate_path), *options])
    assert response.exit_code == 0, response.output
    assert json.loads(response.output)["validation"]["components"] == {"signD": -1}
    response = cli.invoke(
        app, ["store", "reuse", knowl, "--output", str(output), *options]
    )
    assert response.exit_code == 0, response.output
    assert output.read_bytes() == sign_only

    request_path.write_text(json.dumps({"ainvs": equation, "inputs": {"absD": 1}}))
    bad = json.dumps({"ainvs": equation, "signD": -1, "absD": 1}).encode()
    candidate_path.write_bytes(bad)
    response = cli.invoke(app, ["store", "put", knowl, str(candidate_path), *options])
    assert response.exit_code == 1
    assert "absolute" in response.output
    # A prior store version could retain this candidate under the absolute-value request.
    request = Request.read(request_path)
    with database_session(db) as session:
        session.add(
            StoredWitness(
                knowl=knowl,
                request_digest=request.key(),
                candidate_digest=store.digest(bad),
                candidate=bad,
                validation={},
                provenance="{}",
            )
        )
        session.commit()
    response = cli.invoke(
        app, ["store", "reuse", knowl, "--output", str(output), *options]
    )
    assert response.exit_code == 1
    assert "absolute" in response.output
    assert output.read_bytes() == sign_only


@LEAN_REQUIRED
def test_replay_rebuilds_stale_artifacts_after_revision_change(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def git(repo: Path, *args: str) -> str:
        return subprocess.check_output(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
            cwd=repo,
            text=True,
        ).strip()

    dependency = tmp_path / "dep-upstream"
    dependency.mkdir()
    (dependency / ".gitignore").write_text("/.lake/\n")
    (dependency / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage ReplayDep\nlean_lib ReplayDep\n"
    )
    dependency_source = "def dependencyAccepts : Bool := true\n"
    (dependency / "ReplayDep.lean").write_text(dependency_source)
    git(dependency, "init", "-q")
    git(dependency, "add", ".")
    git(dependency, "commit", "-qm", "Pin the dependency")
    pin = git(dependency, "rev-parse", "HEAD")

    shutil.copyfile(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    (tmp_path / ".gitignore").write_text("/.lake/\n/dep-upstream/\n")
    (tmp_path / "lakefile.certificates.lean").write_text(
        "import Lake\nopen Lake DSL\npackage store_revision_test\nlean_lib VerifiedLmfdb\n"
        f'require ReplayDep from git "{dependency.as_uri()}" @ "{pin}"\n'
    )
    module = tmp_path / "VerifiedLmfdb" / "Tactic" / "CertifyEC.lean"
    module.parent.mkdir(parents=True)
    module.write_text(
        "import ReplayDep\ndef storeRevisionAllowsJ : Bool := dependencyAccepts\n"
    )
    lake = ["lake", "-f", "lakefile.certificates.lean"]

    git(tmp_path, "init", "-q")
    lock.run(
        [*lake, "update"], root=tmp_path, cwd=tmp_path, capture_output=True, check=True
    )
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "Accept the candidate")
    first = store_replay.revision(tmp_path)
    lean_source = (
        "import VerifiedLmfdb.Tactic.CertifyEC\n"
        "example : storeRevisionAllowsJ = true := rfl\n"
        + "#eval IO.println "
        + json.dumps(
            store_replay.MARKER
            + json.dumps(
                {
                    "proof_axioms": [],
                    "legacy_axioms": [],
                    "statement": "",
                    "explicit_hypotheses": [],
                }
            )
        )
    )

    def invoke(args: list[str]) -> str:
        completed = lock.run(
            [*lake, "env", "lean", *args],
            root=tmp_path,
            cwd=tmp_path,
            capture_output=True,
            text=True,
            check=False,
        )
        if completed.returncode:
            raise ValueError(completed.stdout + completed.stderr)
        return completed.stdout

    def verifier(*_: Any) -> str:
        return lean_source

    monkeypatch.setattr(store_replay, "checkout", lambda: tmp_path)
    monkeypatch.setattr(store_replay, "verifier", verifier)
    monkeypatch.setattr(store_replay, "invoke", invoke)
    data = b'{"ainvs":[0,1,0,0,4],"jinv":[-4,7]}'
    checked = store_replay.audit(data, (0, 1, 0, 0, 4), J)
    assert checked["verifier_revision"] == first
    assert checked["dependency_revisions"] == {"ReplayDep": pin}

    packages = lock.packages_dir(tmp_path)
    cached = packages / "ReplayDep"
    (cached / "ReplayDep.lean").write_text("def dependencyAccepts : Bool := false\n")
    assert store_replay.revision(tmp_path) == first
    with pytest.raises(
        ValueError, match="Lake dependency ReplayDep has uncommitted source changes"
    ):
        store_replay.audit(data, (0, 1, 0, 0, 4), J)
    git(cached, "add", "ReplayDep.lean")
    git(cached, "commit", "-qm", "Change the cached dependency")
    with pytest.raises(
        ValueError, match="Lake dependency ReplayDep is not at its pinned Git revision"
    ):
        store_replay.audit(data, (0, 1, 0, 0, 4), J)
    git(cached, "checkout", "--quiet", "--detach", pin)

    overrides = packages.parent / "package-overrides.json"
    overrides.write_text('{"packages":[]}')
    with pytest.raises(
        ValueError, match="Lake package overrides prevent pinned witness replay"
    ):
        store_replay.audit(data, (0, 1, 0, 0, 4), J)
    overrides.unlink()

    module.write_text("def storeRevisionAllowsJ : Bool := false\n")
    with pytest.raises(ValueError, match="Commit verifier source changes"):
        store_replay.audit(data, (0, 1, 0, 0, 4), J)
    git(tmp_path, "add", str(module))
    git(tmp_path, "commit", "-qm", "Reject the candidate")
    loose_check = tmp_path / "Stale.lean"
    loose_check.write_text(lean_source)
    assert store_replay.MARKER in invoke([str(loose_check)])
    with pytest.raises(ValueError, match="storeRevisionAllowsJ"):
        store_replay.audit(data, (0, 1, 0, 0, 4), J)


@LEAN_REQUIRED
def test_all_ten_matrix_curves_round_trip(tmp_path: Path) -> None:
    entries = MATRIX.read_text().split(' from_json "../../fixtures/lmfdb/')[1:11]
    assert len(entries) == 10
    db = tmp_path / "store.sqlite"
    cli = CliRunner()
    for index, entry in enumerate(entries):
        fixture = ROOT / "tests/fixtures/lmfdb" / entry.split('"', 1)[0]
        source = json.loads(fixture.read_text())
        request = Request(tuple(source["ainvs"]), {})
        candidate = json.dumps(
            {"ainvs": source["ainvs"], "jinv": source["jinv"]}
        ).encode()
        stored = store.save(db, J, request, candidate)
        request_path = tmp_path / f"request-{index}.json"
        request_path.write_text(json.dumps({"ainvs": request.ainvs}))
        output = tmp_path / f"reuse-{index}.json"
        response = cli.invoke(
            app,
            [
                "store",
                "reuse",
                J,
                "--database",
                str(db),
                "--request",
                str(request_path),
                "--output",
                str(output),
            ],
        )
        assert response.exit_code == 0, response.output
        assert output.read_bytes() == candidate
        report = json.loads(response.output)
        assert report["stored_validation"] == stored["validation"]
        current = report["validation"]
        assert current["verifier_revision"]
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        assert current["dependency_revisions"] == {
            entry["name"]: entry["rev"] for entry in manifest["packages"]
        }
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
