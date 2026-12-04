"""Staging and resumption use the committed verifier identity."""

import json
import sqlite3
import subprocess
from collections.abc import Generator
from contextlib import closing, contextmanager, nullcontext
from pathlib import Path

import pytest

from verified_lmfdb.bench.witness_pipeline import Candidate, Curve
from verified_lmfdb.produce import populate_store
from verified_lmfdb.produce.knowl import Status
from verified_lmfdb.produce.store import digest

ROW = (0, "11.a1", 11, "[0,-1,1,-10,-20]", 0, '{"analytic_rank":0}')


def test_staging_and_resume_do_not_require_hydration(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    (tmp_path / "lake-manifest.json").write_text(
        '{"packagesDir":".lake/packages","packages":[{"type":"git","name":"mathlib","rev":"pin"}]}'
    )
    (tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
    database = tmp_path / "snapshot.sqlite"
    snapshot = tmp_path / "snapshot"
    monkeypatch.setattr(populate_store, "ROOT", tmp_path)
    monkeypatch.setattr(populate_store, "revision", lambda _root: "verifier")
    monkeypatch.setattr(
        populate_store,
        "load_snapshot",
        lambda _snapshot: ({"raw_sha256": "source"}, [ROW]),
    )
    monkeypatch.setattr(
        populate_store,
        "session",
        lambda: (type("Pari", (), {"PariError": ValueError}), None),
    )

    def stage(conn: sqlite3.Connection, *_args: object) -> None:
        with conn:
            conn.execute(
                """UPDATE lmfdb_curves_v1 SET status = 'generated', witness_json = '{}'
                WHERE status = 'pending'"""
            )

    monkeypatch.setattr(populate_store, "stage", stage)
    monkeypatch.setattr(populate_store.cpu, "thread_budget", lambda: 2)
    assert populate_store.populate(database, snapshot, 1, True) == {"generated": 1}
    monkeypatch.setattr(populate_store.cpu, "thread_budget", lambda: 1)
    monkeypatch.setattr(populate_store.platform, "platform", lambda: "different-worker")
    assert populate_store.populate(database, snapshot, 1, True) == {"generated": 1}
    with closing(sqlite3.connect(database)) as db:
        metadata = json.loads(
            db.execute("SELECT metadata_json FROM lmfdb_snapshot_v1").fetchone()[0]
        )
        assert metadata["verifier"]["dependencies"] == {"mathlib": "pin"}
        assert metadata["execution"]["lean_threads"] == 1
        assert metadata["execution"]["machine"] == "different-worker"
        assert db.execute("SELECT count(*) FROM lmfdb_curves_v1").fetchone()[0] == 1
    monkeypatch.setattr(populate_store, "revision", lambda _root: "different-verifier")
    with pytest.raises(ValueError, match="different snapshot or verifier"):
        populate_store.populate(database, snapshot, 1, True)


def test_replay_rejects_dependencies_that_differ_from_snapshot(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checks = []

    def actual_pins(_root: Path, *, allow_missing: bool = False) -> dict[str, str]:
        checks.append(allow_missing)
        return {} if allow_missing else {"mathlib": "different-pin"}

    monkeypatch.setattr(populate_store, "revision", lambda _root: "verifier")
    monkeypatch.setattr(populate_store, "pinned_dependencies", actual_pins)
    monkeypatch.setattr(populate_store.lock, "build_lock", lambda *_args: nullcontext())
    monkeypatch.setattr(populate_store.lock, "run", lambda *_args, **_kwargs: None)
    with closing(sqlite3.connect(":memory:")) as db:
        metadata = {
            "verifier": {
                "verifier_revision": "verifier",
                "dependencies": {"mathlib": "pin"},
            }
        }
        populate_store.seed(db, metadata, [ROW])
        with db:
            db.execute("UPDATE lmfdb_curves_v1 SET status = 'generated'")
        with pytest.raises(ValueError, match="dependencies differ"):
            populate_store.replay(
                db, [ROW], tmp_path, None, ValueError, 1, metadata["verifier"]
            )
        assert checks == [True, False]
        assert db.execute("SELECT status FROM lmfdb_curves_v1").fetchone() == (
            "generated",
        )


@pytest.mark.parametrize("change", ["before_replay", "during_replay"])
@pytest.mark.parametrize("pin", ["revision", "dependency"])
def test_pin_change_preserves_only_the_previous_finished_batch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, change: str, pin: str
) -> None:
    git = [
        "git",
        "-C",
        str(tmp_path),
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "-c",
        "commit.gpgsign=false",
    ]
    subprocess.run([*git, "init", "-q"], check=True)
    subprocess.run(
        [*git, "commit", "-qm", "Pinned verifier", "--allow-empty"], check=True
    )
    verifier = {
        "verifier_revision": populate_store.revision(tmp_path),
        "dependencies": {"mathlib": "pinned"},
    }
    dependency = "pinned"
    locked = False
    replayed: list[str] = []

    @contextmanager
    def build_lock(*_args: object) -> Generator[None]:
        nonlocal locked
        assert not locked
        locked = True
        try:
            yield
        finally:
            locked = False

    def current_revision(root: Path) -> str:
        assert locked
        return original_revision(root)

    def current_dependencies(
        _root: Path, *, allow_missing: bool = False
    ) -> dict[str, str]:
        assert locked
        return {"mathlib": dependency}

    def advance() -> None:
        nonlocal dependency
        if pin == "revision":
            subprocess.run(
                [*git, "commit", "-qm", "Advance verifier", "--allow-empty"], check=True
            )
        else:
            dependency = "different-pin"

    def generate(curve: Curve, path: Path, *_args: object) -> Candidate:
        if curve.label == "11.a2" and change == "before_replay":
            advance()
        path.write_bytes(payload)
        return Candidate(curve.label, path, 0, {}, {}, {})

    def validate(batch: list[Candidate], *_args: object) -> None:
        assert locked
        [candidate] = batch
        replayed.append(candidate.label)
        candidate.outcomes["anlist"] = {"status": Status.VERIFIED}
        if candidate.label == "11.a2" and change == "during_replay":
            advance()

    original_revision = populate_store.revision
    monkeypatch.setattr(populate_store, "ROOT", tmp_path)
    monkeypatch.setattr(populate_store, "revision", current_revision)
    monkeypatch.setattr(populate_store, "pinned_dependencies", current_dependencies)
    monkeypatch.setattr(populate_store, "generate", generate)
    monkeypatch.setattr(populate_store, "validate", validate)
    monkeypatch.setattr(populate_store.lock, "build_lock", build_lock)
    monkeypatch.setattr(populate_store.lock, "run", lambda *_args, **_kwargs: None)
    payload = b"{}"
    rows = [ROW, (1, "11.a2", *ROW[2:])]
    with closing(sqlite3.connect(":memory:")) as db:
        populate_store.seed(db, {"verifier": verifier}, rows)
        with db:
            db.execute(
                "UPDATE lmfdb_curves_v1 SET status = 'generated', witness_json = ?, witness_sha256 = ?",
                (payload.decode(), digest(payload)),
            )
        with pytest.raises(ValueError, match="checker changed|dependencies differ"):
            populate_store.replay(db, rows, tmp_path, None, ValueError, 1, verifier)
        assert replayed == (
            ["11.a1", "11.a2"] if change == "during_replay" else ["11.a1"]
        )
        assert db.execute(
            "SELECT label, status FROM lmfdb_curves_v1 ORDER BY ordinal"
        ).fetchall() == [("11.a1", "checked"), ("11.a2", "generated")]
        assert db.execute(
            "SELECT label, knowl, status FROM lmfdb_knowl_results_v1"
        ).fetchall() == [("11.a1", "anlist", "verified")]
