"""Audit replayed rows in a live SQLite catalogue, resuming from saved reports."""

import fcntl
import time
from collections import Counter
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.produce.store_browser import Catalogue
from verified_lmfdb.produce.store_replay import pinned_dependencies, revision

FINISHED = {"complete", "unavailable", "error"}


def follow(catalogue: Catalogue) -> int:
    """Follow the bulk replay until every curve has reached an audit outcome."""
    seen: set[str] = set()
    outcomes: Counter[str] = Counter()
    waiting = False
    while True:
        with catalogue.connect() as db:
            eligible = db.execute(
                """SELECT label FROM lmfdb_curves_v1
                WHERE status NOT IN ('pending', 'generated') ORDER BY ordinal"""
            ).fetchall()
            total = db.execute("SELECT count(*) FROM lmfdb_curves_v1").fetchone()[0]
        remaining = [row["label"] for row in eligible if row["label"] not in seen]
        for label in remaining:
            waiting = False
            curve = catalogue.curve(label)
            report = catalogue.audit_status(curve, start=True)
            if report["status"] == "queued":
                typer.echo(f"Auditing {label} ({len(seen) + 1}/{total})")
            while report["status"] not in FINISHED:
                time.sleep(1)
                report = catalogue.audit_status(curve)
            status = report["status"]
            seen.add(label)
            outcomes[status] += 1
            if status == "error":
                typer.echo(f"{label} audit failed: {report.get('message')}", err=True)
            elif len(seen) % 25 == 0:
                typer.echo(f"Processed {len(seen)}/{total}: {dict(outcomes)}")
        if len(seen) == total:
            typer.echo(f"Processed {total}/{total}: {dict(outcomes)}")
            return outcomes["error"]
        if not remaining:
            if not waiting:
                typer.echo(
                    f"Processed {len(seen)}/{total}; waiting for stored Lean replay results."
                )
                waiting = True
            time.sleep(5)


def main(
    database: Annotated[Path, typer.Option(help="Live local SQLite catalogue.")],
    verifier: Annotated[
        Path, typer.Option(help="Pinned checkout used for proof audits.")
    ],
) -> None:
    """Audit all replayed curves and follow new results from the bulk verifier."""
    database = database.resolve()
    catalogue = Catalogue(database, verifier.resolve())
    lock_path = database.with_name(database.name + ".audit-all.lock")
    with lock_path.open("a") as owner:
        try:
            fcntl.flock(owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            typer.echo(f"A bulk audit already owns {database.name}.", err=True)
            raise typer.Exit(1) from None
        expected = catalogue.metadata["verifier"]
        if (
            revision(catalogue.verifier) != expected["verifier_revision"]
            or pinned_dependencies(catalogue.verifier) != expected["dependencies"]
        ):
            raise ValueError(
                "The audit checkout does not match the database's verifier pins"
            )
        try:
            if follow(catalogue):
                raise typer.Exit(1)
        finally:
            catalogue.pool.shutdown()
