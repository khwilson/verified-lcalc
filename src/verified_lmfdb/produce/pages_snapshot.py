"""Export the local catalogue's public view from one read-only SQLite snapshot."""

import hashlib
import json
import re
import sqlite3
from collections import Counter
from contextlib import closing
from pathlib import Path
from tempfile import NamedTemporaryFile
from typing import Annotated, Any
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

import typer

from verified_lmfdb.produce.audit_reports import (
    needs_generator_recheck,
    valid_audit_report,
)
from verified_lmfdb.produce.browser_audit import AUDIT_VERSION
from verified_lmfdb.produce.browser_values import curve_detail
from verified_lmfdb.produce.class_one import POINTS
from verified_lmfdb.produce.store_browser import PAGE_SIZE, SEARCH_COLUMNS, curve_knowls

SCHEMA = "verified-lmfdb.pages-snapshot.v1"
ARCHIVE_NAME = "witness-catalogue.zip"
MAX_CURVES = 10_000
CHUNK_SIZE = 100
LABEL = r"[1-9][0-9]*\.[a-z]+[1-9][0-9]*"


def encode(value: object) -> bytes:
    """Use stable UTF-8 JSON for the derived catalogue artifacts."""
    return json.dumps(
        value, ensure_ascii=False, allow_nan=False, separators=(",", ":")
    ).encode("utf-8")


def saved_audit(
    db: sqlite3.Connection, curve: dict[str, Any], revision: str, has_audits: bool
) -> dict[str, Any]:
    """Read an audit for the exact witness and verifier without migrating the store."""
    if not any(row["status"] == "verified" for row in curve["knowls"]):
        return {"status": "unavailable"}
    if not has_audits:
        return {"status": "missing"}
    row = db.execute(
        """SELECT report_json, error_message FROM lmfdb_proof_audits_v1
        WHERE witness_sha256 = ? AND verifier_revision = ? AND audit_version = ?""",
        (curve["witness_sha256"], revision, AUDIT_VERSION),
    ).fetchone()
    if row is None:
        return {"status": "missing"}
    if row[0] is None:
        return {"status": "error", "message": "The saved Lean audit did not complete."}
    report = json.loads(row[0])
    if not valid_audit_report(report, curve["witness_sha256"], revision):
        return {"status": "missing"}
    if needs_generator_recheck(report):
        del report["proofs"][POINTS]
        if not report["proofs"] and not report["named_theorems"]:
            return {"status": "missing"}
        return {"status": "partial", "audit": report}
    return {"status": "complete", "audit": report}


def write_snapshot(
    db: sqlite3.Connection, archive: ZipFile, limit: int
) -> dict[str, Any]:
    """Write only the public search rows, detail, exact witnesses, and saved audits."""
    metadata = json.loads(
        db.execute(
            "SELECT metadata_json FROM lmfdb_snapshot_v1 WHERE id = 1"
        ).fetchone()[0]
    )
    revision = metadata["verifier"]["verifier_revision"]
    source = metadata["snapshot"]
    has_audits = (
        db.execute(
            "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'lmfdb_proof_audits_v1'"
        ).fetchone()
        is not None
    )
    files: dict[str, dict[str, Any]] = {}

    def write(name: str, data: bytes) -> None:
        archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED)
        files[name] = {"size": len(data), "sha256": hashlib.sha256(data).hexdigest()}

    curves = []
    progress: Counter[str] = Counter()
    audits: Counter[str] = Counter()
    for row in db.execute(
        f"""SELECT {SEARCH_COLUMNS}, c.ainvs_json, c.witness_json, c.witness_sha256,
            c.command_error FROM lmfdb_curves_v1 c ORDER BY c.ordinal LIMIT ?""",
        (limit,),
    ):
        label = row["label"]
        if not re.fullmatch(LABEL, label):
            raise ValueError(f"Invalid public curve label: {label}")
        curve = dict(row)
        raw = curve["witness_json"]
        checksum = curve["witness_sha256"]
        if raw is not None:
            witness = raw.encode("utf-8")
            if hashlib.sha256(witness).hexdigest() != checksum:
                raise ValueError(f"Stored witness checksum mismatch for {label}")
            write(f"curves/{label}/witness.json", witness)
        elif checksum is not None:
            raise ValueError(f"Stored witness is missing for {label}")
        if curve["command_error"]:
            curve["command_error"] = "Lean replay reported an error for this witness."
        curve["knowls"] = curve_knowls(db, label)
        audit = saved_audit(db, curve, revision, has_audits)
        audits[audit["status"]] += 1
        write(f"curves/{label}/audit.json", encode(audit))
        write(f"curves/{label}/detail.json", encode(curve_detail(curve)))
        curves.append(
            {
                key: row[key]
                for key in (
                    "label",
                    "conductor",
                    "status",
                    "lmfdb_analytic_rank",
                    "has_witness",
                    "verified_count",
                    "certified_rank",
                )
            }
        )
        progress[row["status"]] += 1

    chunks = []
    for offset in range(0, len(curves), CHUNK_SIZE):
        rows = curves[offset : offset + CHUNK_SIZE]
        name = f"search/{offset // CHUNK_SIZE:04d}.json"
        write(name, encode(rows))
        facets = Counter(
            (curve["status"], curve["lmfdb_analytic_rank"]) for curve in rows
        )
        chunks.append(
            {
                "file": name,
                "first_label": min(curve["label"] for curve in rows),
                "last_label": max(curve["label"] for curve in rows),
                "min_conductor": min(curve["conductor"] for curve in rows),
                "max_conductor": max(curve["conductor"] for curve in rows),
                "facets": [
                    [status, rank, count] for (status, rank), count in facets.items()
                ],
            }
        )
    write(
        "index.json",
        encode({"chunks": chunks, "progress": progress, "page_size": PAGE_SIZE}),
    )
    manifest = {
        "schema": SCHEMA,
        "labels": [curve["label"] for curve in curves],
        "count": len(curves),
        "progress": progress,
        "audits": audits,
        "snapshot": {
            key: source[key]
            for key in (
                "source",
                "attribution",
                "license",
                "retrieved_utc",
                "raw_sha256",
                "inputs_sha256",
                "references_sha256",
            )
            if key in source
        },
        "verifier_revision": revision,
        "audit_version": AUDIT_VERSION,
        "files": files,
    }
    archive.writestr(
        ZipInfo("manifest.json"), encode(manifest), compress_type=ZIP_DEFLATED
    )
    return manifest


def export_snapshot(
    database: Path, output: Path, limit: int = MAX_CURVES
) -> dict[str, Any]:
    """Export the first curves by stored ordinal from one committed SQLite view."""
    if not 1 <= limit <= MAX_CURVES:
        raise ValueError(f"Choose a curve limit from 1 to {MAX_CURVES}")
    if database.resolve() == output.resolve():
        raise ValueError(
            "The output archive must be separate from the witness database"
        )
    output.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=output.parent, delete_on_close=False) as temporary:
        path = Path(temporary.name)
        with (
            closing(
                sqlite3.connect(database.resolve().as_uri() + "?mode=ro", uri=True)
            ) as db,
            ZipFile(temporary, "w") as archive,
        ):
            db.row_factory = sqlite3.Row
            db.execute("BEGIN")
            manifest = write_snapshot(db, archive, limit)
        temporary.flush()
        path.replace(output)
    return manifest


def main(
    database: Annotated[
        Path, typer.Argument(help="The local SQLite witness snapshot.")
    ],
    output: Annotated[Path, typer.Argument(help="Destination ZIP archive.")],
    limit: Annotated[int, typer.Option(min=1, max=MAX_CURVES)] = MAX_CURVES,
) -> None:
    """Export the read-only 10,000-curve Pages view with exact witness bytes."""
    manifest = export_snapshot(database, output, limit)
    typer.echo(f"Exported {manifest['count']:,} curves to {output}")
