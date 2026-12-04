"""Exercise queued proof audits without launching a second Lean build."""

import json
import sqlite3
from collections.abc import Callable
from contextlib import closing
from pathlib import Path
from threading import Event
from typing import Any

import pytest

from verified_lmfdb.produce import store_browser
from verified_lmfdb.produce.audit_reports import AuditReports
from verified_lmfdb.produce.browser_audit import AUDIT_VERSION
from verified_lmfdb.produce.browser_values import checked_values, rank_precision
from verified_lmfdb.produce.class_one import POINTS


def audit_report(sha: str, knowl: str = "anlist") -> dict[str, Any]:
    return {
        "witness_sha256": sha,
        "verifier_revision": "pinned",
        "version": AUDIT_VERSION,
        "kernel_axioms": [],
        "certificate_axioms": [],
        "named_theorems": {},
        "proofs": {knowl: {"axioms": [], "hypotheses": [], "statement": "True"}},
    }


def test_value_display_keeps_exact_values_and_labels_rounded_precision() -> None:
    witness = {
        "absD": 10**30 + 1,
        "signD": -1,
        "jinv": [10**30 + 3, 7],
        "anlist": [0, 1, -3],
        "local_invariants": [{"prime": 3, "root_number": -1}, {"prime": 5}],
        "analytic_witness": {
            "schema": "lcalc.ec-rank.v1",
            "rank": "1",
            "parameters": {
                "precision_bits": "53",
                "terms": "100",
                "steps_per_unit": "16",
                "cutoff": "12",
            },
            "enclosure": {"real": ["1/3", "2/3"]},
            "evaluator": {"tail": "1/777"},
        },
    }
    assert checked_values("ec.discriminant", witness)[1]["text"] == str(10**30 + 1)
    assert checked_values("ec.j_invariant", witness)[0]["text"] == f"{10**30 + 3}/7"
    assert checked_values("anlist", witness)[0]["text"] == "[1, -3]"
    assert checked_values("ec.local_root_number", witness)[0]["text"] == "[[3, -1]]"
    assert rank_precision(witness)[3]["text"] == "12"
    assert rank_precision(witness)[4] == {
        "label": "Normalized derivative integral enclosure",
        "text": "[1/3, 2/3]",
        "preview": "[0.3333333333333333, 0.6666666666666667] (rounded outward)",
    }


def test_audit_requests_are_queued_and_report_progress(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    database = tmp_path / "catalogue.sqlite"
    with closing(sqlite3.connect(database)) as db, db:
        db.execute("CREATE TABLE lmfdb_snapshot_v1 (id INTEGER, metadata_json TEXT)")
        db.execute(
            "INSERT INTO lmfdb_snapshot_v1 VALUES (1, ?)",
            ('{"verifier":{"verifier_revision":"pinned"}}',),
        )

    checking = Event()
    unblock = Event()
    audited = []

    def audit(
        _root: Path,
        _verifier: dict[str, Any],
        curve: dict[str, Any],
        _knowls: list[str],
        progress: Callable[[str], None],
    ) -> dict[str, Any]:
        progress("checking")
        checking.set()
        assert unblock.wait(5)
        sha = curve["witness_sha256"]
        audited.append(sha)
        return audit_report(sha)

    monkeypatch.setattr(store_browser, "audit_curve", audit)
    catalogue = store_browser.Catalogue(database, tmp_path)
    first = {
        "witness_sha256": "a" * 64,
        "knowls": [{"knowl": "anlist", "status": "verified"}],
    }
    second = {**first, "witness_sha256": "b" * 64}
    try:
        assert catalogue.audit_status(first, start=True)["status"] == "queued"
        assert checking.wait(5)
        assert catalogue.audit_status(first)["status"] == "checking"
        assert catalogue.audit_status(second, start=True)["status"] == "queued"
        assert catalogue.audit_status(second)["status"] == "queued"
        assert catalogue.audit_status(second, start=True)["status"] == "queued"
    finally:
        unblock.set()
        catalogue.pool.shutdown()

    assert catalogue.audit_status(first)["status"] == "complete"
    assert catalogue.audit_status(second)["status"] == "complete"
    assert audited == ["a" * 64, "b" * 64]
    with closing(sqlite3.connect(database)) as db:
        assert db.execute("SELECT count(*) FROM lmfdb_proof_audits_v1").fetchone() == (
            2,
        )


def test_migrates_sidecars_and_keeps_completed_audits(tmp_path: Path) -> None:
    database = tmp_path / "catalogue.sqlite"
    matching, stale = "a" * 64, "b" * 64
    with closing(sqlite3.connect(database)) as db, db:
        db.execute("CREATE TABLE lmfdb_curves_v1 (witness_sha256 TEXT)")
        db.executemany(
            "INSERT INTO lmfdb_curves_v1 VALUES (?)", [(matching,), (stale,)]
        )
    sidecars = tmp_path / "catalogue-audits"
    sidecars.mkdir()
    report = audit_report(matching)
    (sidecars / f"{matching}.json").write_text(json.dumps(report))
    (sidecars / f"{stale}.json").write_text(
        json.dumps({**report, "witness_sha256": stale, "verifier_revision": "older"})
    )
    audits = AuditReports(database, "pinned")
    assert audits.read(stale) is None
    audits.save(stale, error="replay failed")
    audits.save(matching, error="a retry failed")
    reopened = AuditReports(database, "pinned")
    assert reopened.read(matching) == {"status": "complete", "audit": report}
    assert reopened.read(stale) == {"status": "error", "message": "replay failed"}


def test_incomplete_and_presence_only_audits_can_be_replaced(tmp_path: Path) -> None:
    database = tmp_path / "catalogue.sqlite"
    complete_shape, incomplete = "e" * 64, "f" * 64
    with closing(sqlite3.connect(database)) as db, db:
        db.execute("CREATE TABLE lmfdb_curves_v1 (witness_sha256 TEXT)")
        db.executemany(
            "INSERT INTO lmfdb_curves_v1 VALUES (?)", [(complete_shape,), (incomplete,)]
        )
    sidecars = tmp_path / "catalogue-audits"
    sidecars.mkdir()
    malformed = {**audit_report(incomplete), "proofs": {}}
    del malformed["named_theorems"]
    (sidecars / f"{incomplete}.json").write_text(json.dumps(malformed))
    audits = AuditReports(database, "pinned")
    assert audits.read(incomplete) is None

    with closing(sqlite3.connect(database)) as db, db:
        db.executemany(
            """INSERT INTO lmfdb_proof_audits_v1
            (witness_sha256, verifier_revision, audit_version, report_json)
            VALUES (?, 'pinned', ?, ?)""",
            [
                (incomplete, AUDIT_VERSION, json.dumps(malformed)),
                (
                    complete_shape,
                    AUDIT_VERSION,
                    json.dumps(audit_report(complete_shape, POINTS)),
                ),
            ],
        )
    assert audits.read(incomplete) is None
    assert audits.read(complete_shape) is None
    corrected = audit_report(complete_shape, POINTS)
    corrected["proofs"][POINTS]["generator_families"] = True
    audits.save(complete_shape, report=corrected)
    audits.save(incomplete, report=audit_report(incomplete))
    assert audits.read(complete_shape) == {"status": "complete", "audit": corrected}
    assert audits.read(incomplete) == {
        "status": "complete",
        "audit": audit_report(incomplete),
    }
