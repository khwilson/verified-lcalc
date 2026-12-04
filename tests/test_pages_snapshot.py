"""Keep the public extract reproducible and faithful to the local catalogue."""

import hashlib
import json
import sqlite3
from contextlib import closing
from http.client import HTTPMessage
from pathlib import Path
from types import SimpleNamespace
from typing import cast
from zipfile import ZipFile

import pytest

from verified_lmfdb.produce import store_browser
from verified_lmfdb.produce.audit_reports import AUDIT_VERSION, AuditReports
from verified_lmfdb.produce.class_one import POINTS
from verified_lmfdb.produce.pages_snapshot import export_snapshot
from verified_lmfdb.produce.populate_store import SCHEMA
from verified_lmfdb.reports.pages_snapshot import install_snapshot

REVISION = "a" * 40
WITNESS = '{"ainvs":[123456789012345678901,0,0,0,0],"anlist":[0,1]}\n'


def seed_database(database: Path) -> str:
    checksum = hashlib.sha256(WITNESS.encode()).hexdigest()
    with closing(sqlite3.connect(database)) as db, db:
        db.executescript(SCHEMA)
        db.execute(
            "INSERT INTO lmfdb_snapshot_v1 VALUES (1, ?)",
            (
                json.dumps(
                    {
                        "snapshot": {"raw_sha256": "a" * 64},
                        "verifier": {
                            "verifier_revision": REVISION,
                            "machine": "/local/machine",
                        },
                    }
                ),
            ),
        )
        db.executemany(
            """INSERT INTO lmfdb_curves_v1
            (ordinal, label, conductor, ainvs_json, lmfdb_row_json, status, witness_json, witness_sha256)
            VALUES (?, ?, 11, '[123456789012345678901,0,0,0,0]', '{}', ?, ?, ?)""",
            [
                (2, "11.a3", "generated", "{}", hashlib.sha256(b"{}").hexdigest()),
                (0, "11.a1", "checked", WITNESS, checksum),
                (1, "11.a2", "checked", "{ }", hashlib.sha256(b"{ }").hexdigest()),
            ],
        )
        db.executemany(
            "INSERT INTO lmfdb_knowl_results_v1 VALUES (?, 'anlist', 'verified', '{}')",
            [("11.a1",), ("11.a2",)],
        )
    return checksum


def test_export_is_exact_and_stable_when_later_curves_are_added(tmp_path: Path) -> None:
    database = tmp_path / "catalogue.sqlite"
    checksum = seed_database(database)
    report = {
        "witness_sha256": checksum,
        "verifier_revision": REVISION,
        "version": AUDIT_VERSION,
        "kernel_axioms": ["propext"],
        "certificate_axioms": ["propext"],
        "named_theorems": {},
        "proofs": {
            "anlist": {
                "statement": "exact coefficients",
                "axioms": ["propext"],
                "hypotheses": [],
            }
        },
    }
    AuditReports(database, REVISION).save(checksum, report=report)
    baseline = tmp_path / "first.zip"
    manifest = export_snapshot(database, baseline, 3)
    assert manifest["labels"] == ["11.a1", "11.a2", "11.a3"]
    assert manifest["audits"] == {"complete": 1, "missing": 1, "unavailable": 1}
    assert manifest["verifier_revision"] == REVISION
    assert "/local/" not in json.dumps(manifest)
    with closing(sqlite3.connect(database)) as db, db:
        db.execute(
            """INSERT INTO lmfdb_curves_v1
            (ordinal, label, conductor, ainvs_json, lmfdb_row_json)
            VALUES (3, '14.a1', 14, '[0,0,0,0,0]', '{}')"""
        )
    repeat = tmp_path / "repeat.zip"
    assert export_snapshot(database, repeat, 3) == manifest
    assert repeat.read_bytes() == baseline.read_bytes()

    with ZipFile(baseline) as archive:
        index = json.loads(archive.read("index.json"))
        assert len(index["chunks"]) == 1
        chunk = json.loads(archive.read(index["chunks"][0]["file"]))
        assert chunk[0]["verified_count"] == 1
        assert "witness_json" not in chunk[0]
        raw = archive.read("curves/11.a1/witness.json")
        assert raw == WITNESS.encode()
        assert manifest["files"]["curves/11.a1/witness.json"]["sha256"] == checksum
        assert json.loads(archive.read("curves/11.a1/audit.json")) == {
            "status": "complete",
            "audit": report,
        }
        detail = json.loads(archive.read("curves/11.a1/detail.json"))
        assert detail["ainvs"][0] == "123456789012345678901"
        assert detail["knowls"][0]["values"][0]["text"] == "[1]"
        assert "witness_json" not in detail


def test_install_keeps_existing_catalogue_and_rejects_unlisted_entries(
    tmp_path: Path,
) -> None:
    database = tmp_path / "catalogue.sqlite"
    seed_database(database)
    snapshot = tmp_path / "catalogue.zip"
    export_snapshot(database, snapshot)
    with closing(sqlite3.connect(database)) as db:
        assert (
            db.execute(
                "SELECT 1 FROM sqlite_master WHERE name = 'lmfdb_proof_audits_v1'"
            ).fetchone()
            is None
        )

    site = tmp_path / "site"
    site.mkdir()
    (site / "index.html").write_text("Existing published companion")
    for page in ("local.html", "witness.html"):
        (site / page).write_text('<html lang="en">')
    install_snapshot(site, snapshot)
    assert 'data-catalogue-source="snapshot"' in (site / "index.html").read_text()
    assert 'data-catalogue-source="snapshot"' in (site / "witness.html").read_text()
    assert (site / "published.html").read_text() == "Existing published companion"
    assert (
        site / "witness-data/curves/11.a1/witness.json"
    ).read_bytes() == WITNESS.encode()

    with ZipFile(snapshot, "a") as archive:
        archive.writestr("../outside.json", "{}")
    with pytest.raises(ValueError, match="does not match its manifest"):
        install_snapshot(site, snapshot)
    assert not (tmp_path / "outside.json").exists()


def test_search_index_groups_at_most_one_hundred_curves(tmp_path: Path) -> None:
    database = tmp_path / "catalogue.sqlite"
    seed_database(database)
    with closing(sqlite3.connect(database)) as db, db:
        db.executemany(
            """INSERT INTO lmfdb_curves_v1
            (ordinal, label, conductor, ainvs_json, lmfdb_row_json)
            VALUES (?, ?, ?, '[0,0,0,0,0]', '{}')""",
            ((i, f"{i + 12}.a1", i + 12) for i in range(3, 102)),
        )
    snapshot = tmp_path / "catalogue.zip"
    export_snapshot(database, snapshot)
    with ZipFile(snapshot) as archive:
        chunks = json.loads(archive.read("index.json"))["chunks"]
        rows = [json.loads(archive.read(chunk["file"])) for chunk in chunks]
        assert [len(group) for group in rows] == [100, 2]
        assert chunks[1]["min_conductor"] == 112
        assert chunks[1]["facets"] == [["pending", None, 2]]


def test_export_omits_presence_only_generator_proof(tmp_path: Path) -> None:
    database = tmp_path / "catalogue.sqlite"
    checksum = seed_database(database)
    AuditReports(database, REVISION)
    proof = {"statement": "checked proposition", "axioms": [], "hypotheses": []}
    report = {
        "witness_sha256": checksum,
        "verifier_revision": REVISION,
        "version": AUDIT_VERSION,
        "proofs": {"anlist": proof, POINTS: proof},
        "kernel_axioms": [],
        "certificate_axioms": [],
        "named_theorems": {},
    }
    with closing(sqlite3.connect(database)) as db, db:
        db.execute(
            """INSERT INTO lmfdb_proof_audits_v1
            (witness_sha256, verifier_revision, audit_version, report_json)
            VALUES (?, ?, ?, ?)""",
            (checksum, REVISION, AUDIT_VERSION, json.dumps(report)),
        )
    snapshot = tmp_path / "catalogue.zip"
    assert export_snapshot(database, snapshot)["audits"]["partial"] == 1
    with ZipFile(snapshot) as archive:
        audit = json.loads(archive.read("curves/11.a1/audit.json"))
        assert audit["status"] == "partial"
        assert audit["audit"]["proofs"] == {"anlist": proof}


@pytest.mark.parametrize("suffix", ["", "-wal", "-shm", "-journal"])
def test_export_cannot_overwrite_the_database_or_sidecars(
    tmp_path: Path, suffix: str
) -> None:
    database = tmp_path / "catalogue.sqlite"
    seed_database(database)
    path = database.with_name(database.name + suffix)
    with closing(sqlite3.connect(database)) as writer:
        writer.execute("PRAGMA journal_mode = WAL")
        with writer:
            writer.execute("UPDATE lmfdb_curves_v1 SET status = 'generated'")
        original = path.read_bytes() if path.exists() else None
        if suffix in ("-wal", "-shm"):
            assert original
        with pytest.raises(ValueError, match="Destination aliases a protected input"):
            export_snapshot(database, path)
        assert (path.read_bytes() if path.exists() else None) == original
        assert writer.execute("SELECT count(*) FROM lmfdb_curves_v1").fetchone() == (3,)


def test_local_witness_wordmark_links_to_root(monkeypatch: pytest.MonkeyPatch) -> None:
    handler = object.__new__(store_browser.BrowserHandler)
    handler.server = cast(
        store_browser.BrowserServer, SimpleNamespace(server_port=8003, catalogue=None)
    )
    handler.headers = HTTPMessage()
    handler.headers["Host"] = "127.0.0.1:8003"
    handler.path = "/curves/11.a1/witness"
    responses: list[tuple[int, bytes]] = []
    monkeypatch.setattr(
        store_browser.BrowserHandler,
        "send",
        lambda _handler, status, body, _content_type: responses.append((status, body)),
    )
    handler.dispatch(start=False)
    [(status, body)] = responses
    assert status == 200
    assert b'class="wordmark" href="/"' in body
    assert (
        'class="wordmark" href="./"'
        in (store_browser.STATIC / "witness.html").read_text()
    )
