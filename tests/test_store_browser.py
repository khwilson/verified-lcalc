"""Exercise queued proof audits without launching a second Lean build."""

import sqlite3
from collections.abc import Callable
from contextlib import closing
from pathlib import Path
from threading import Event
from typing import Any

import pytest

from verified_lmfdb.produce import store_browser
from verified_lmfdb.produce.browser_values import checked_values, rank_precision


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
        return {
            "witness_sha256": sha,
            "verifier_revision": "pinned",
            "version": store_browser.AUDIT_VERSION,
        }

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
