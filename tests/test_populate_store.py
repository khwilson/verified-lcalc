"""Staging and resumption use the committed verifier identity."""

import json
import sqlite3
from contextlib import closing, nullcontext
from pathlib import Path

import pytest

from verified_lmfdb.produce import populate_store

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
