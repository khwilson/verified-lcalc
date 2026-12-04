"""Serve the local LMFDB witness catalogue and replay assumption audits."""

import json
import re
import sqlite3
from collections.abc import Generator
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, contextmanager
from dataclasses import dataclass
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Lock
from typing import Annotated, Any, cast
from urllib.parse import parse_qs, urlsplit

import typer

from verified_lmfdb.paths import ROOT
from verified_lmfdb.produce.browser_audit import AUDIT_VERSION, audit_curve
from verified_lmfdb.produce.browser_values import checked_values, rank_precision
from verified_lmfdb.produce.class_two import RANK
from verified_lmfdb.produce.ec_witness import atomic_write

STATIC = ROOT / "web" / "certificates"
ASSETS = {
    "/": ("local.html", "text/html; charset=utf-8"),
    "/catalogue.css": ("catalogue.css", "text/css; charset=utf-8"),
    "/local.css": ("local.css", "text/css; charset=utf-8"),
    "/local.mjs": ("local.mjs", "text/javascript; charset=utf-8"),
    "/witness.css": ("witness.css", "text/css; charset=utf-8"),
    "/witness.mjs": ("witness.mjs", "text/javascript; charset=utf-8"),
}
WITNESS_PAGE = re.compile(r"/curves/[1-9][0-9]*\.[a-z]+[1-9][0-9]*/witness")
CURVE_PATH = re.compile(
    r"/api/curves/([1-9][0-9]*\.[a-z]+[1-9][0-9]*)(/witness\.json|/audit)?"
)
SEARCH = re.compile(r"[a-z0-9.]{0,40}")
CONDUCTOR = re.compile(r"([1-9][0-9]{0,14})(?:-([1-9][0-9]{0,14}))?")
STATUSES = {"pending", "generated", "checked", "partial", "rejected", "unverified"}
PAGE_SIZE = 30


@dataclass
class AuditJob:
    """The progress of an audit that has yet to produce a cached report."""

    status: str = "queued"
    message: str | None = None


class Catalogue:
    """Read live rows and run requested Lean audits one at a time."""

    def __init__(self, database: Path, verifier: Path) -> None:
        self.database = database
        self.verifier = verifier
        self.audit_dir = database.with_name(database.stem + "-audits")
        self.pool = ThreadPoolExecutor(max_workers=1)
        self.guard = Lock()
        self.jobs: dict[str, AuditJob] = {}
        with self.connect() as db:
            self.metadata = json.loads(
                db.execute(
                    "SELECT metadata_json FROM lmfdb_snapshot_v1 WHERE id = 1"
                ).fetchone()[0]
            )

    @contextmanager
    def connect(self) -> Generator[sqlite3.Connection]:
        """Open a read-only connection that sees committed WAL changes."""
        with closing(
            sqlite3.connect(self.database.as_uri() + "?mode=ro", uri=True)
        ) as db:
            db.row_factory = sqlite3.Row
            yield db

    def search(self, query: dict[str, list[str]]) -> dict[str, Any]:
        """Find curve labels with optional conductor, rank and replay filters."""
        filters: list[str] = []
        params: list[str | int] = []
        label = query.get("q", [""])[0].strip().lower()
        conductor = query.get("conductor", [""])[0].strip().replace("–", "-")
        status = query.get("status", [""])[0]
        rank = query.get("rank", [""])[0]
        page = int(query.get("page", ["1"])[0])
        if not SEARCH.fullmatch(label) or not 1 <= page <= 10000:
            raise ValueError("Enter a curve label and a valid page number.")
        if label:
            filters.append("c.label LIKE ?")
            params.append(f"{label}%")
        if conductor:
            match = CONDUCTOR.fullmatch(conductor)
            if match is None:
                raise ValueError("Enter a conductor or a range such as 400–500.")
            low, high = int(match[1]), int(match[2] or match[1])
            if low > high:
                raise ValueError("Enter the lower conductor first.")
            filters.append("c.conductor BETWEEN ? AND ?")
            params.extend((low, high))
        if status:
            if status not in STATUSES:
                raise ValueError("Unknown replay status.")
            filters.append("c.status = ?")
            params.append(status)
        if rank:
            rank_value = int(rank)
            if not 0 <= rank_value <= 100:
                raise ValueError("Enter a nonnegative reference rank.")
            filters.append("c.lmfdb_analytic_rank = ?")
            params.append(rank_value)
        where = " AND ".join(filters) or "1 = 1"
        with self.connect() as db:
            total = db.execute(
                f"SELECT count(*) FROM lmfdb_curves_v1 c WHERE {where}", params
            ).fetchone()[0]
            curves = db.execute(
                f"""SELECT c.label, c.conductor, c.status, c.lmfdb_analytic_rank,
                c.witness_sha256 IS NOT NULL AS has_witness,
                (SELECT count(*) FROM lmfdb_knowl_results_v1 k
                 WHERE k.label = c.label AND k.status = 'verified') AS verified_count,
                CASE WHEN EXISTS (SELECT 1 FROM lmfdb_knowl_results_v1 k
                  WHERE k.label = c.label AND k.knowl = 'ec.q.analytic_rank'
                    AND k.status = 'verified')
                THEN json_extract(c.witness_json, '$.analytic_rank') END AS certified_rank
                FROM lmfdb_curves_v1 c WHERE {where}
                ORDER BY c.ordinal LIMIT ? OFFSET ?""",
                [*params, PAGE_SIZE, (page - 1) * PAGE_SIZE],
            ).fetchall()
            progress = {
                row[0]: row[1]
                for row in db.execute(
                    "SELECT status, count(*) FROM lmfdb_curves_v1 GROUP BY status"
                )
            }
        return {
            "curves": [dict(row) for row in curves],
            "total": total,
            "page_size": PAGE_SIZE,
            "progress": progress,
        }

    def curve(self, label: str) -> dict[str, Any]:
        """Return a curve with the persisted results of its Lean replay."""
        with self.connect() as db:
            row = db.execute(
                "SELECT * FROM lmfdb_curves_v1 WHERE label = ?", (label,)
            ).fetchone()
            if row is None:
                raise FileNotFoundError("Curve not found in this snapshot.")
            result = dict(row)
            result["knowls"] = [
                {**json.loads(saved[2]), "knowl": saved[0], "status": saved[1]}
                for saved in db.execute(
                    "SELECT knowl, status, detail_json FROM lmfdb_knowl_results_v1 WHERE label = ? ORDER BY knowl",
                    (label,),
                )
            ]
        return result

    def audit_status(
        self, curve: dict[str, Any], *, start: bool = False
    ) -> dict[str, Any]:
        """Return a cached audit or queue one for the exact verified candidate."""
        knowls = [
            row["knowl"] for row in curve["knowls"] if row["status"] == "verified"
        ]
        if not knowls:
            return {"status": "unavailable"}
        sha = curve["witness_sha256"]
        if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha):
            raise ValueError("Invalid witness checksum.")
        path = self.audit_dir / f"{sha}.json"
        with self.guard:
            if path.is_file():
                audit = json.loads(path.read_bytes())
                if (
                    audit["witness_sha256"] == sha
                    and audit["verifier_revision"]
                    == self.metadata["verifier"]["verifier_revision"]
                    and audit.get("version") == AUDIT_VERSION
                ):
                    return {"status": "complete", "audit": audit}
            if (job := self.jobs.get(sha)) and (not start or job.status != "error"):
                return {"status": job.status, "message": job.message}
            if not start:
                return {"status": "available"}
            job = self.jobs[sha] = AuditJob()
            self.pool.submit(self.save_audit, sha, curve, knowls, path, job)
            return {"status": job.status}

    def save_audit(
        self,
        sha: str,
        curve: dict[str, Any],
        knowls: list[str],
        path: Path,
        job: AuditJob,
    ) -> None:
        def progress(status: str) -> None:
            with self.guard:
                job.status = status

        try:
            report = audit_curve(
                self.verifier, self.metadata["verifier"], curve, knowls, progress
            )
            path.parent.mkdir(parents=True, exist_ok=True)
            atomic_write(path, (json.dumps(report) + "\n").encode("utf-8"))
        except Exception as error:
            with self.guard:
                job.status = "error"
                job.message = str(error)[-2500:] or type(error).__name__
        else:
            with self.guard:
                self.jobs.pop(sha)


class BrowserServer(ThreadingHTTPServer):
    """Bind the catalogue to a local HTTP server."""

    def __init__(self, port: int, catalogue: Catalogue) -> None:
        self.catalogue = catalogue
        super().__init__(("127.0.0.1", port), BrowserHandler)


class BrowserHandler(BaseHTTPRequestHandler):
    """Handle only catalogue assets, database reads and local audit requests."""

    def send(self, status: int, body: bytes, content_type: str) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(body)

    def json(self, body: dict[str, Any], status: int = HTTPStatus.OK) -> None:
        self.send(
            status, json.dumps(body).encode("utf-8"), "application/json; charset=utf-8"
        )

    def do_GET(self) -> None:
        self.dispatch(start=False)

    def do_POST(self) -> None:
        self.dispatch(start=True)

    def dispatch(self, *, start: bool) -> None:
        server = cast(BrowserServer, self.server)
        port = server.server_port
        hosts = {f"127.0.0.1:{port}", f"localhost:{port}"}
        origin = self.headers.get("Origin")
        if self.headers.get("Host") not in hosts or (
            origin and origin not in {f"http://{host}" for host in hosts}
        ):
            self.json({"error": "Use the local browser address."}, HTTPStatus.FORBIDDEN)
            return
        url = urlsplit(self.path)
        catalogue = server.catalogue
        try:
            if not start and (asset := ASSETS.get(url.path)):
                filename, mime = asset
                self.send(HTTPStatus.OK, (STATIC / filename).read_bytes(), mime)
                return
            if not start and WITNESS_PAGE.fullmatch(url.path):
                self.send(
                    HTTPStatus.OK,
                    (STATIC / "witness.html").read_bytes(),
                    "text/html; charset=utf-8",
                )
                return
            if not start and url.path == "/api/curves":
                self.json(catalogue.search(parse_qs(url.query)))
                return
            if match := CURVE_PATH.fullmatch(url.path):
                label, target = match.groups()
                curve = catalogue.curve(label)
                if target == "/audit":
                    self.json(catalogue.audit_status(curve, start=start))
                    return
                if (
                    not start
                    and target == "/witness.json"
                    and curve["witness_json"] is not None
                ):
                    self.send(
                        HTTPStatus.OK,
                        curve["witness_json"].encode("utf-8"),
                        "application/json; charset=utf-8",
                    )
                    return
                if not start and target is None:
                    payload = curve.pop("witness_json")
                    witness = json.loads(payload) if payload else {}
                    curve["witness_fields"] = list(witness)
                    for row in curve["knowls"]:
                        if row["status"] == "verified":
                            row["values"] = checked_values(row["knowl"], witness)
                            if row["knowl"] == RANK:
                                row["precision"] = rank_precision(witness)
                    curve["ainvs"] = json.loads(curve.pop("ainvs_json"))
                    self.json(curve)
                    return
            self.json({"error": "Page not found."}, HTTPStatus.NOT_FOUND)
        except FileNotFoundError as error:
            self.json({"error": str(error)}, HTTPStatus.NOT_FOUND)
        except ValueError as error:
            self.json({"error": str(error)}, HTTPStatus.BAD_REQUEST)
        except sqlite3.Error:
            self.json(
                {"error": "The local database could not be read."},
                HTTPStatus.SERVICE_UNAVAILABLE,
            )


def main(
    database: Annotated[Path, typer.Option(help="Populated local SQLite database.")],
    verifier: Annotated[
        Path, typer.Option(help="Checkout at the verifier revision recorded in SQLite.")
    ],
    port: Annotated[int, typer.Option(min=1, max=65535)] = 8003,
) -> None:
    """Browse the live local witness catalogue at 127.0.0.1."""
    catalogue = Catalogue(database.resolve(), verifier.resolve())
    with BrowserServer(port, catalogue) as server:
        typer.echo(f"Witness catalogue: http://127.0.0.1:{port}")
        server.serve_forever()
