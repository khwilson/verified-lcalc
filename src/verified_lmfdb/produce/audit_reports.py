"""Persistent proof audit results for the local LMFDB snapshot."""

import json
import re
import sqlite3
from contextlib import closing
from pathlib import Path
from typing import Any

from verified_lmfdb.produce.browser_audit import AUDIT_VERSION

SCHEMA = """
CREATE TABLE IF NOT EXISTS lmfdb_proof_audits_v1 (
    witness_sha256 TEXT NOT NULL,
    verifier_revision TEXT NOT NULL,
    audit_version INTEGER NOT NULL,
    report_json TEXT CHECK (report_json IS NULL OR json_valid(report_json)),
    error_message TEXT,
    updated_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
    PRIMARY KEY (witness_sha256, verifier_revision, audit_version),
    CHECK ((report_json IS NULL) <> (error_message IS NULL))
)
"""


class AuditReports:
    """Read and write terminal reports for the snapshot's exact verifier pin."""

    def __init__(self, database: Path, verifier_revision: str) -> None:
        self.database = database
        self.verifier_revision = verifier_revision
        with closing(self.connect(write=True)) as db, db:
            db.execute(SCHEMA)
        self.import_sidecars()

    def connect(self, *, write: bool) -> sqlite3.Connection:
        mode = "rw" if write else "ro"
        return sqlite3.connect(
            f"{self.database.as_uri()}?mode={mode}", uri=True, timeout=30
        )

    def read(self, sha: str) -> dict[str, Any] | None:
        with closing(self.connect(write=False)) as db:
            row = db.execute(
                """SELECT report_json, error_message FROM lmfdb_proof_audits_v1
                WHERE witness_sha256 = ? AND verifier_revision = ? AND audit_version = ?""",
                (sha, self.verifier_revision, AUDIT_VERSION),
            ).fetchone()
        if row is None:
            return None
        if row[0] is None:
            return {"status": "error", "message": row[1]}
        return {"status": "complete", "audit": json.loads(row[0])}

    def save(
        self,
        sha: str,
        *,
        report: dict[str, Any] | None = None,
        error: str | None = None,
    ) -> None:
        encoded = json.dumps(report) if report is not None else None
        with closing(self.connect(write=True)) as db, db:
            db.execute(
                """INSERT INTO lmfdb_proof_audits_v1
                    (witness_sha256, verifier_revision, audit_version, report_json, error_message)
                VALUES (?, ?, ?, ?, ?)
                ON CONFLICT (witness_sha256, verifier_revision, audit_version) DO UPDATE
                SET report_json = excluded.report_json, error_message = excluded.error_message,
                    updated_at = CURRENT_TIMESTAMP
                WHERE lmfdb_proof_audits_v1.report_json IS NULL""",
                (sha, self.verifier_revision, AUDIT_VERSION, encoded, error),
            )

    def import_sidecars(self) -> None:
        """Recover completed reports from older catalogue versions."""
        directory = self.database.with_name(self.database.stem + "-audits")
        files = sorted(directory.glob("*.json"))
        if not files:
            return
        with closing(self.connect(write=False)) as db:
            hashes = {
                row[0]
                for row in db.execute("SELECT witness_sha256 FROM lmfdb_curves_v1")
            }
        for path in files:
            sha = path.stem
            if sha not in hashes or not re.fullmatch(r"[0-9a-f]{64}", sha):
                continue
            try:
                report = json.loads(path.read_bytes())
            except OSError, ValueError:
                continue
            if (
                isinstance(report, dict)
                and report.get("witness_sha256") == sha
                and report.get("verifier_revision") == self.verifier_revision
                and report.get("version") == AUDIT_VERSION
                and isinstance(report.get("proofs"), dict)
            ):
                self.save(sha, report=report)
