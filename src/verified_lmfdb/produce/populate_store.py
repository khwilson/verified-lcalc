"""Populate a local SQLite database from a pinned LMFDB equation snapshot."""

import fcntl
import hashlib
import json
import platform
import sqlite3
import subprocess
import tempfile
from contextlib import closing
from pathlib import Path
from typing import Annotated, Any

import typer

from verified_lmfdb.bench.witness_pipeline import Candidate, Curve, generate, validate
from verified_lmfdb.lean import cpu, lock
from verified_lmfdb.lmfdb.download_sql import validate_rows
from verified_lmfdb.paths import ROOT, checkout
from verified_lmfdb.produce.knowl import Status
from verified_lmfdb.produce.pari import CYPARI_VERSION, PARI_VERSION, session
from verified_lmfdb.produce.store import check_database, digest
from verified_lmfdb.produce.store_replay import (
    CHECKER_BUILD,
    dependency_pins,
    pinned_dependencies,
    revision,
)

SNAPSHOT = ROOT / "data" / "lmfdb" / "sql-10000"
SCHEMA = """
CREATE TABLE IF NOT EXISTS lmfdb_snapshot_v1 (
    id INTEGER PRIMARY KEY CHECK (id = 1),
    metadata_json TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS lmfdb_curves_v1 (
    ordinal INTEGER PRIMARY KEY,
    label TEXT NOT NULL UNIQUE,
    conductor INTEGER NOT NULL,
    ainvs_json TEXT NOT NULL,
    lmfdb_analytic_rank INTEGER,
    lmfdb_row_json TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    witness_json TEXT,
    witness_sha256 TEXT,
    generation_seconds REAL,
    validation_command_seconds REAL,
    validation_wall_seconds REAL,
    command_error TEXT
);
CREATE INDEX IF NOT EXISTS lmfdb_curves_v1_status ON lmfdb_curves_v1(status, ordinal);
CREATE TABLE IF NOT EXISTS lmfdb_knowl_results_v1 (
    label TEXT NOT NULL REFERENCES lmfdb_curves_v1(label),
    knowl TEXT NOT NULL,
    status TEXT NOT NULL,
    detail_json TEXT NOT NULL,
    PRIMARY KEY (label, knowl)
);
CREATE INDEX IF NOT EXISTS lmfdb_knowl_results_v1_knowl
    ON lmfdb_knowl_results_v1(knowl, status);
"""


def load_snapshot(directory: Path) -> tuple[dict[str, Any], list[tuple[Any, ...]]]:
    """Check source hashes and independently match the normalized SQL snapshot."""
    provenance = json.loads((directory / "provenance.json").read_bytes())
    files = {}
    for name in ("raw", "inputs", "references"):
        data = (directory / f"{name}.json").read_bytes()
        if hashlib.sha256(data).hexdigest() != provenance[f"{name}_sha256"]:
            raise ValueError(f"{name}.json differs from the pinned snapshot hash")
        files[name] = json.loads(data)
    raw = files["raw"]
    if raw["columns"] != ["lmfdb_label", "conductor", "ainvs_json", "analytic_rank"]:
        raise ValueError("Unexpected SQL snapshot columns")
    inputs, references = validate_rows(
        raw["rows"], provenance["parameters"]["excluded_labels"], provenance["count"]
    )
    if (
        inputs != files["inputs"]["inputs"]
        or references != files["references"]["references"]
    ):
        raise ValueError("Snapshot inputs or references differ from the SQL rows")
    return provenance, [
        (
            ordinal,
            curve["label"],
            curve["conductor"],
            json.dumps(curve["ainvs"]),
            ref["analytic_rank"],
            json.dumps(dict(zip(raw["columns"], raw_row, strict=True))),
        )
        for ordinal, (curve, ref, raw_row) in enumerate(
            zip(inputs, references, raw["rows"], strict=True)
        )
    ]


def seed(
    conn: sqlite3.Connection, metadata: dict[str, Any], rows: list[tuple[Any, ...]]
) -> None:
    """Bind the database to one dataset and verifier before writing curve data."""
    conn.executescript(SCHEMA)
    existing = conn.execute("SELECT metadata_json FROM lmfdb_snapshot_v1").fetchone()
    encoded = json.dumps(metadata, sort_keys=True)
    if existing is not None:
        previous = json.loads(existing[0])
        identity = ("verifier_revision", "lean", "dependencies")
        if (
            previous["schema"] != metadata["schema"]
            or previous["snapshot"] != metadata["snapshot"]
            or any(
                previous["verifier"][key] != metadata["verifier"][key]
                for key in identity
            )
        ):
            raise ValueError("SQLite run is pinned to a different snapshot or verifier")
        if existing[0] != encoded:
            with conn:
                conn.execute(
                    "UPDATE lmfdb_snapshot_v1 SET metadata_json = ? WHERE id = 1",
                    (encoded,),
                )
        return
    with conn:
        conn.execute("INSERT INTO lmfdb_snapshot_v1 VALUES (1, ?)", (encoded,))
        conn.executemany(
            """INSERT INTO lmfdb_curves_v1
            (ordinal, label, conductor, ainvs_json, lmfdb_analytic_rank, lmfdb_row_json)
            VALUES (?, ?, ?, ?, ?, ?)""",
            rows,
        )


def snapshot_metadata(root: Path, provenance: dict[str, Any]) -> dict[str, Any]:
    """Record the intended verifier before hydration and separate execution settings."""
    commit = revision(root)
    dependencies = dependency_pins(
        json.loads((root / "lake-manifest.json").read_bytes())
    )
    return {
        "schema": "verified-lmfdb.snapshot-store.v1",
        "snapshot": provenance,
        "verifier": {
            "verifier_revision": commit,
            "lean": (root / "lean-toolchain").read_text().strip(),
            "dependencies": dependencies,
        },
        "execution": {
            "machine": platform.platform(),
            "lean_threads": cpu.thread_budget(),
            "pari": PARI_VERSION,
            "cypari2": CYPARI_VERSION,
        },
        "verification": "certify_ec with its axiom audits and per-knowl typed projection checks",
    }


def populate(
    database: Path, snapshot: Path, batch_size: int, generate_only: bool
) -> dict[str, int]:
    """Stage every candidate and checkpoint its typed results by Lean batch."""
    snapshot = snapshot.resolve()
    database = database.resolve()
    check_database(
        database,
        *(
            snapshot / f"{key}.json"
            for key in ("raw", "inputs", "references", "provenance")
        ),
    )
    provenance, rows = load_snapshot(snapshot)
    metadata = snapshot_metadata(ROOT, provenance)
    database.parent.mkdir(parents=True, exist_ok=True)
    with database.with_name(database.name + ".populate-lock").open("a") as guard:
        try:
            fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise ValueError("Another population run owns this database") from error
        with closing(sqlite3.connect(database, timeout=30)) as conn:
            conn.execute("PRAGMA journal_mode=WAL")
            conn.execute("PRAGMA foreign_keys=ON")
            seed(conn, metadata, rows)
            cypari, pari = session()
            with tempfile.TemporaryDirectory(prefix="verified-lmfdb-populate-") as temp:
                stage(conn, rows, Path(temp), pari, cypari.PariError)
                if not generate_only:
                    replay(
                        conn,
                        rows,
                        Path(temp),
                        pari,
                        cypari.PariError,
                        batch_size,
                        metadata["verifier"],
                    )
            return dict(
                conn.execute(
                    "SELECT status, count(*) FROM lmfdb_curves_v1 GROUP BY status"
                )
            )


def stage(
    conn: sqlite3.Connection,
    rows: list[tuple[Any, ...]],
    work: Path,
    pari: Any,
    pari_error: type[Exception],
) -> None:
    """Save generated candidates before starting the long verification phase."""
    remaining = conn.execute(
        "SELECT ordinal FROM lmfdb_curves_v1 WHERE status = 'pending' ORDER BY ordinal"
    ).fetchall()
    for start in range(0, len(remaining), 256):
        candidates = []
        for (ordinal,) in remaining[start : start + 256]:
            _, label, _, ainvs, *_ = rows[ordinal]
            candidate = generate(
                Curve(label, tuple(json.loads(ainvs))),
                work / "stage.json",
                pari,
                pari_error,
            )
            payload = candidate.path.read_bytes()
            candidates.append(
                (
                    payload.decode("utf-8"),
                    digest(payload),
                    candidate.generation_seconds,
                    ordinal,
                )
            )
        with conn:
            conn.executemany(
                """UPDATE lmfdb_curves_v1 SET witness_json = ?, witness_sha256 = ?,
                generation_seconds = ?, status = 'generated' WHERE ordinal = ?""",
                candidates,
            )
        typer.echo(
            f"Generated {len(rows) - len(remaining) + start + len(candidates)}/{len(rows)}",
            err=True,
        )


def check_replay_pins(verifier: dict[str, Any]) -> None:
    """Verify the checkout and hydrated dependencies against the snapshot."""
    if revision(ROOT) != verifier["verifier_revision"]:
        raise ValueError("The checker changed since staging began")
    if pinned_dependencies(ROOT) != verifier["dependencies"]:
        raise ValueError(
            "The hydrated checker dependencies differ from the snapshot pins"
        )


def store_batch(conn: sqlite3.Connection, batch: list[Candidate]) -> None:
    """Write per-curve results in the caller's transaction."""
    for candidate in batch:
        statuses = {row["status"] for row in candidate.outcomes.values()}
        if candidate.command_error:
            state = "rejected"
        elif statuses & {Status.GENERATION_FAILED, Status.REJECTED_BY_CHECKER}:
            state = "partial"
        else:
            state = "checked" if Status.VERIFIED in statuses else "unverified"
        conn.execute(
            """UPDATE lmfdb_curves_v1 SET status = ?, validation_command_seconds = ?,
            validation_wall_seconds = ?, command_error = ? WHERE label = ?""",
            (
                state,
                candidate.validation_seconds,
                candidate.validation_wall_seconds,
                candidate.command_error,
                candidate.label,
            ),
        )
        conn.executemany(
            "INSERT INTO lmfdb_knowl_results_v1 VALUES (?, ?, ?, ?)",
            [
                (candidate.label, knowl, row["status"], json.dumps(row))
                for knowl, row in candidate.outcomes.items()
            ],
        )


def replay(
    conn: sqlite3.Connection,
    rows: list[tuple[Any, ...]],
    work: Path,
    pari: Any,
    pari_error: type[Exception],
    batch_size: int,
    verifier: dict[str, Any],
) -> None:
    """Check the exact stored bytes and commit each completed batch for the app."""
    pending = conn.execute(
        "SELECT count(*) FROM lmfdb_curves_v1 WHERE status = 'generated'"
    ).fetchone()[0]
    if pending:
        with lock.build_lock(ROOT, CHECKER_BUILD):
            if revision(ROOT) != verifier["verifier_revision"]:
                raise ValueError("The checker changed since staging began")
            pinned_dependencies(ROOT, allow_missing=True)
            lock.run(list(CHECKER_BUILD), cwd=ROOT, root=ROOT, check=True)
            check_replay_pins(verifier)
    for start in range(0, pending, batch_size):
        stored = conn.execute(
            """SELECT ordinal, witness_json, witness_sha256 FROM lmfdb_curves_v1
            WHERE status = 'generated' ORDER BY ordinal LIMIT ?""",
            (batch_size,),
        ).fetchall()
        batch = []
        for ordinal, witness, checksum in stored:
            _, label, _, ainvs, *_ = rows[ordinal]
            candidate = generate(
                Curve(label, tuple(json.loads(ainvs))),
                work / f"curve-{ordinal}.json",
                pari,
                pari_error,
            )
            payload = witness.encode("utf-8")
            if digest(payload) != checksum or candidate.path.read_bytes() != payload:
                raise ValueError(f"Candidate for {label} changed since generation")
            batch.append(candidate)
        with lock.build_lock(ROOT, CHECKER_BUILD):
            check_replay_pins(verifier)
            try:
                validate(batch, 0, work)
            except ValueError as error:
                log = (work / "batch-0.log").read_text(encoding="utf-8")
                raise ValueError(f"{error}\n{log[-6000:]}") from error
            with conn:
                store_batch(conn, batch)
                check_replay_pins(verifier)
        typer.echo(
            f"Replayed {len(rows) - pending + start + len(batch)}/{len(rows)}", err=True
        )


def main(
    database: Annotated[Path, typer.Option(help="Local SQLite database to populate.")],
    snapshot: Annotated[
        Path, typer.Option(help="Pinned LMFDB SQL snapshot directory.")
    ] = SNAPSHOT,
    batch_size: Annotated[
        int, typer.Option(min=1, help="Curves per Lean process.")
    ] = 32,
    generate_only: Annotated[
        bool, typer.Option(help="Stage candidates and stop before Lean replay.")
    ] = False,
) -> None:
    """Populate or resume a local LMFDB witness database."""
    checkout()
    try:
        counts = populate(database, snapshot, batch_size, generate_only)
    except (
        OSError,
        ValueError,
        KeyError,
        sqlite3.Error,
        subprocess.CalledProcessError,
    ) as error:
        typer.echo(str(error), err=True)
        raise typer.Exit(1) from None
    typer.echo(json.dumps(counts, sort_keys=True))
