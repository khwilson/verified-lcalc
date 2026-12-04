"""Store and replay equation-bound JSON candidates in local SQLite."""

import hashlib
import json
from collections.abc import Generator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Annotated, Any

import typer
from sqlalchemy import JSON, URL, LargeBinary, create_engine
from sqlalchemy.dialects.sqlite import insert
from sqlalchemy.exc import SQLAlchemyError
from sqlalchemy.orm import DeclarativeBase, Mapped, Session, mapped_column
from sqlalchemy.schema import CreateTable

from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.ec_witness import (
    atomic_write,
    invalid_constant,
    object_value,
    unique_object,
)
from verified_lmfdb.produce.store_replay import audit

SCHEMA = "verified-lmfdb.witness-store.v1"


class Base(DeclarativeBase):
    """Metadata for the local witness store."""


class StoredWitness(Base):
    """The latest verified candidate for one complete replay request."""

    __tablename__ = "witnesses_v1"

    knowl: Mapped[str] = mapped_column(primary_key=True)
    request_digest: Mapped[str] = mapped_column(primary_key=True)
    candidate_digest: Mapped[str]
    candidate: Mapped[bytes] = mapped_column(LargeBinary)
    validation: Mapped[dict[str, Any]] = mapped_column(JSON)
    provenance: Mapped[str]


class JsonDecimal(str):
    """An exact JSON number lexeme distinct from a quoted string."""


def canonical(value: Any) -> str:
    """Order object keys and retain exact integers and decimal number lexemes."""
    if isinstance(value, JsonDecimal):
        return str(value)
    if isinstance(value, dict):
        return (
            "{"
            + ",".join(
                f"{json.dumps(key)}:{canonical(value[key])}" for key in sorted(value)
            )
            + "}"
        )
    if isinstance(value, list):
        return "[" + ",".join(map(canonical, value)) + "]"
    return json.dumps(value, allow_nan=False, separators=(",", ":"))


def parse(data: bytes, name: str) -> dict[str, Any]:
    """Read exact JSON with duplicate keys rejected at every depth."""
    return object_value(
        json.loads(
            data.decode("utf-8"),
            object_pairs_hook=unique_object,
            parse_float=JsonDecimal,
            parse_constant=invalid_constant,
        ),
        name,
    )


def digest(data: bytes) -> str:
    """Hash exact bytes for the storage key and candidate integrity."""
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True)
class Request:
    """The equation and other exact inputs to one stored knowl."""

    ainvs: tuple[int, ...]
    inputs: dict[str, Any]

    @classmethod
    def read(cls, source: Path) -> Request:
        """Read exactly five integral coefficients and optional bound input fields."""
        request = parse(source.read_bytes(), "replay request")
        ainvs = request.get("ainvs")
        if (
            not isinstance(ainvs, list)
            or len(ainvs) != 5
            or any(type(value) is not int for value in ainvs)
        ):
            raise ValueError("Expected five integer Weierstrass coefficients in ainvs")
        inputs = object_value(request.get("inputs", {}), "replay inputs")
        if request.keys() - {"ainvs", "inputs"} or "ainvs" in inputs:
            raise ValueError("Expected ainvs and optional inputs in the replay request")
        return cls(tuple(ainvs), inputs)

    def key(self) -> str:
        """Hash the exact dependency inputs with an explicit schema version."""
        return digest(
            canonical(
                {
                    "schema": SCHEMA,
                    "ainvs": list(self.ainvs),
                    "inputs": self.inputs,
                }
            ).encode()
        )

    def bind(self, candidate: bytes) -> None:
        """Require that all caller-specified inputs occur unchanged in the witness."""
        witness = parse(candidate, "candidate witness")
        missing = [
            key
            for key, value in self.inputs.items()
            if key not in witness or canonical(witness[key]) != canonical(value)
        ]
        if missing:
            raise ValueError(
                f"Candidate differs from replay inputs: {', '.join(sorted(missing))}"
            )


@contextmanager
def database_session(database: Path) -> Generator[Session]:
    """Open a file-backed store without interpolating path text into a SQL URL."""
    engine = create_engine(URL.create("sqlite", database=str(database)))
    try:
        with Session(engine) as session:
            yield session
    finally:
        engine.dispose()


def check_destination(destination: Path, *protected: Path) -> None:
    """Avoid overwriting the request, candidate, or database via a path alias."""
    if any(
        destination.resolve() == path.resolve()
        or (destination.exists() and path.exists() and destination.samefile(path))
        for path in protected
    ):
        raise ValueError("Destination aliases a protected input")


def sqlite_paths(database: Path) -> tuple[Path, ...]:
    """Include the main file and sidecars SQLite may create or remove."""
    bases = dict.fromkeys((database, database.resolve()))
    return tuple(
        path.with_name(f"{path.name}{suffix}")
        for path in bases
        for suffix in ("", "-journal", "-wal", "-shm")
    )


def check_database(database: Path, *inputs: Path) -> None:
    """Keep candidate and request files out of SQLite's file namespace."""
    for path in sqlite_paths(database):
        check_destination(path, *inputs)


def save(
    database: Path,
    knowl: str,
    request: Request,
    candidate: bytes,
    provenance: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Replay a candidate before atomically recording it and its proof audit."""
    request.bind(candidate)
    validation = audit(candidate, request.ainvs, knowl)
    key = request.key()
    stamp = digest(candidate)
    provenance = provenance or {}
    with database_session(database) as session:
        table = Base.metadata.tables[StoredWitness.__tablename__]
        session.execute(CreateTable(table, if_not_exists=True))
        values = dict(
            knowl=knowl,
            request_digest=key,
            candidate_digest=stamp,
            candidate=candidate,
            validation=validation,
            provenance=canonical(provenance),
        )
        session.execute(
            insert(StoredWitness)
            .values(**values)
            .on_conflict_do_update(
                index_elements=[StoredWitness.knowl, StoredWitness.request_digest],
                set_={
                    name: values[name]
                    for name in (
                        "candidate",
                        "candidate_digest",
                        "validation",
                        "provenance",
                    )
                },
            )
        )
        session.commit()
    return {
        "status": "verified",
        "knowl": knowl,
        "request_sha256": key,
        "candidate_sha256": stamp,
        "provenance": provenance,
        "validation": validation,
    }


def replay(
    database: Path, knowl: str, request: Request
) -> tuple[bytes, dict[str, Any]]:
    """Validate a stored candidate again and return the historic and fresh audits."""
    if not database.is_file():
        raise ValueError("Witness store does not exist")
    key = request.key()
    with database_session(database) as session:
        row = session.get(StoredWitness, (knowl, key))
        if row is None:
            raise ValueError("No stored candidate for this knowl and replay request")
        candidate, stamp, previous = row.candidate, row.candidate_digest, row.validation
        provenance = parse(row.provenance.encode(), "stored provenance")
    if digest(candidate) != stamp:
        raise ValueError("Stored candidate digest mismatch")
    request.bind(candidate)
    validation = audit(candidate, request.ainvs, knowl)
    return candidate, {
        "status": "verified",
        "knowl": knowl,
        "request_sha256": key,
        "candidate_sha256": stamp,
        "provenance": provenance,
        "stored_validation": previous,
        "validation": validation,
    }


app = typer.Typer(
    help="Store and replay checked JSON witness candidates.", no_args_is_help=True
)
Database = Annotated[Path, typer.Option("--database", help="Local SQLite store file")]
RequestPath = Annotated[
    Path, typer.Option("--request", help="Exact equation and replay inputs")
]


def show(report: dict[str, Any]) -> None:
    """Write an operation report to stdout."""
    typer.echo(canonical(report))


def fail(error: Exception) -> None:
    """Report an unsuccessful operation with a nonzero exit status."""
    show({"status": "rejected", "error": str(error)})
    raise typer.Exit(1)


@app.command()
def put(
    knowl: str,
    witness: Path,
    request: RequestPath,
    database: Database,
    provenance: Annotated[
        Path | None, typer.Option(help="Optional generator and source metadata")
    ] = None,
) -> None:
    """Replay a candidate and store it with its current validation report."""
    checkout()
    try:
        protected = (request, witness, provenance) if provenance else (request, witness)
        check_database(database, *protected)
        metadata = parse(provenance.read_bytes(), "provenance") if provenance else None
        show(
            save(database, knowl, Request.read(request), witness.read_bytes(), metadata)
        )
    except (OSError, ValueError, SQLAlchemyError) as error:
        fail(error)


@app.command("replay")
def replay_command(knowl: str, request: RequestPath, database: Database) -> None:
    """Recheck the stored candidate and report historic and fresh proof dependencies."""
    checkout()
    try:
        check_database(database, request)
        _, report = replay(database, knowl, Request.read(request))
        show(report)
    except (OSError, ValueError, SQLAlchemyError) as error:
        fail(error)


@app.command()
def reuse(
    knowl: str,
    request: RequestPath,
    database: Database,
    output: Annotated[Path, typer.Option()],
) -> None:
    """Publish a stored candidate to a file after checking it again."""
    checkout()
    try:
        check_database(database, request, output)
        check_destination(output, request, *sqlite_paths(database))
        candidate, report = replay(database, knowl, Request.read(request))
        check_destination(output, request, *sqlite_paths(database))
        atomic_write(output, candidate)
        show(report)
    except (OSError, ValueError, SQLAlchemyError) as error:
        fail(error)
