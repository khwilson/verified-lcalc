"""Measure witness proposals and Lean replay as separate stages."""

import csv
import hashlib
import json
import math
import platform
import re
import shlex
import statistics
import subprocess
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Annotated, Any

import typer

from verified_lmfdb.lean import cpu, lock
from verified_lmfdb.paths import ROOT, checkout, find_checkout
from verified_lmfdb.produce import class_one, class_two
from verified_lmfdb.produce.ec_witness import LAKE
from verified_lmfdb.produce.knowl import Status, reference_rational
from verified_lmfdb.produce.numeric_recipe import encode_rat
from verified_lmfdb.produce.pari import CYPARI_VERSION, PARI_VERSION, session

DATASET = ROOT / "data" / "lmfdb" / "sql-10000" / "inputs.json"
TIMING = re.compile(r"time: (\d+)ms")
SKIPPED_PROJECTION = (
    "Skipped projection because certify_ec did not publish the certificate"
)


@dataclass(frozen=True)
class Curve:
    """A label for reporting and the only input passed to the proposers."""

    label: str
    ainvs: tuple[int, ...]


@dataclass
class Candidate:
    """The staged JSON and the independent typed checks requested for it."""

    label: str
    path: Path
    generation_seconds: float
    checks: dict[str, str]
    outcomes: dict[str, dict[str, Any]]
    omitted_primes: dict[str, list[int]]
    validation_seconds: float = 0
    validation_wall_seconds: float = 0
    command_error: str | None = None


def sample_curves(data: bytes, count: int) -> list[Curve]:
    """Choose a reproducible sample across the snapshot by SHA-256 of label."""
    rows = json.loads(data)["inputs"]
    curves = {row["label"]: tuple(row["ainvs"]) for row in rows}
    if len(curves) != len(rows) or not 1 <= count <= len(curves):
        raise ValueError("Expected distinct labels and enough curves for the sample")
    labels = sorted(
        curves, key=lambda label: (hashlib.sha256(label.encode()).digest(), label)
    )
    selected = [Curve(label, curves[label]) for label in labels[:count]]
    if any(
        len(curve.ainvs) != 5 or any(type(a) is not int for a in curve.ainvs)
        for curve in selected
    ):
        raise ValueError("Expected five integer a-invariants for every sampled curve")
    return selected


def generate(
    curve: Curve, output: Path, pari: Any, pari_error: type[Exception]
) -> Candidate:
    """Stage one candidate from the actual class-one and class-two proposers."""
    start = time.perf_counter()
    outcomes: dict[str, dict[str, Any]] = {}
    checks: dict[str, str] = {}
    omitted_primes: dict[str, list[int]] = {}
    witness: dict[str, Any] = {"ainvs": list(curve.ainvs)}
    try:
        finite = class_one.propose(list(curve.ainvs), 25, 20, pari)
        finite_witness = class_one.payload(curve.ainvs, finite.proposals)
        finite_checks = {
            p.knowl: class_one.projection_check(p) for p in finite.proposals
        }
    except (ValueError, pari_error) as error:
        outcomes["class_one"] = {
            "status": Status.GENERATION_FAILED,
            "reason": str(error),
        }
    else:
        witness = finite_witness
        checks.update(finite_checks)
        outcomes.update(finite.results)
        omitted_primes = finite.omitted_primes

    numerical, omitted, _ = class_two.propose_curve(
        curve.ainvs, staged_minimality=witness.get("minimality")
    )
    outcomes.update(omitted)
    for knowl, fragment in numerical.items():
        if knowl == class_two.SPECIAL and class_two.RANK not in checks:
            outcomes[knowl] = {
                "status": Status.NOT_ATTEMPTED,
                "reason": "No compatible analytic rank proposal",
            }
            continue
        merged = witness.copy()
        try:
            class_one.merge_fields(merged, fragment)
        except ValueError as error:
            outcomes[knowl] = {"status": Status.GENERATION_FAILED, "reason": str(error)}
        else:
            witness = merged
            checks[knowl] = f"c.{class_two.SLOTS[knowl]}.isSome"
    if class_two.REAL_PERIOD in checks:
        center = class_two.exact_decimal(witness["real_period"])
        radius = reference_rational(witness["real_period_evidence"]["error"])
        checks[class_two.REAL_PERIOD] = (
            "((c.realPeriod.map fun fact => (fact.reported, fact.error.val)) == "
            f"some (({encode_rat(center)} : ℚ), ({encode_rat(radius)} : ℚ)))"
        )
    output.write_text(json.dumps(witness) + "\n", encoding="utf-8")
    return Candidate(
        curve.label,
        output,
        time.perf_counter() - start,
        checks,
        outcomes,
        omitted_primes,
    )


def replay_source(
    batch: list[Candidate],
) -> tuple[str, dict[int, tuple[Candidate, str | None]]]:
    """Map each timed Lean command to the curve and typed projection it checks."""
    lines = [
        "import VerifiedLmfdb.Tactic.CertifyEC",
        "set_option Elab.async false",
        'elab "check_projection " cert:ident " in " check:command : command => do',
        "  if (← Lean.getEnv).contains cert.getId then",
        "    Lean.Elab.Command.elabCommand check",
        "  else",
        f"    Lean.logInfoAt cert {json.dumps(SKIPPED_PROJECTION)}",
    ]
    if any(class_two.REAL_PERIOD in candidate.checks for candidate in batch):
        lines.append("set_option maxRecDepth 6000")
    commands = {}
    for index, candidate in enumerate(batch):
        name = f"Curve{index}"
        lines.append(f'#time certify_ec {name} from_json "{candidate.path.name}"')
        commands[len(lines)] = (candidate, None)
        for knowl, projection in candidate.checks.items():
            proof = "by decide +kernel" if knowl == class_two.REAL_PERIOD else "rfl"
            lines.append(
                f"#time check_projection {name}.certificate in "
                f"example : (let c := {name}.certificate; {projection}) = true := {proof}"
            )
            commands[len(lines)] = (candidate, knowl)
    return "\n".join(lines) + "\n", commands


def read_replay(
    stdout: str, returncode: int, commands: dict[int, tuple[Candidate, str | None]]
) -> None:
    """Attribute Lean JSON diagnostics and elapsed milliseconds to their source command."""
    times: dict[int, float] = {}
    errors: dict[int, str] = {}
    skipped: set[int] = set()
    for line in stdout.splitlines():
        message = json.loads(line)
        number = message["pos"]["line"]
        data = message["data"]
        if message["severity"] == "error":
            if number not in commands:
                raise ValueError(
                    f"Lean replay failed outside a benchmark command: {data}"
                )
            errors.setdefault(number, data)
        elif data == SKIPPED_PROJECTION:
            if (
                number not in commands
                or commands[number][1] is None
                or number in skipped
            ):
                raise ValueError(f"Unexpected projection skip on line {number}")
            skipped.add(number)
        elif match := TIMING.fullmatch(data):
            times[number] = int(match[1]) / 1000
    if set(times) != commands.keys() or (returncode != 0 and not errors):
        raise ValueError("Lean replay did not return complete command timings")

    for number, (candidate, knowl) in commands.items():
        candidate.validation_seconds += times[number]
        error = errors.get(number)
        if knowl is None:
            candidate.command_error = error
            continue
        if (number in skipped) != (candidate.command_error is not None) or (
            number in skipped and error is not None
        ):
            raise ValueError(f"Unexpected projection outcome on line {number}")
        if error or number in skipped:
            candidate.outcomes[knowl] = {
                "status": Status.REJECTED_BY_CHECKER,
                "reason": "Curve check failed" if candidate.command_error else error,
            }
        else:
            candidate.outcomes[knowl] = {"status": Status.VERIFIED}
            if knowl == class_two.REAL_PERIOD:
                witness = json.loads(candidate.path.read_bytes())
                candidate.outcomes[knowl]["enclosure"] = {
                    "reported": witness["real_period"],
                    "error": witness["real_period_evidence"]["error"],
                }


def allocate_batch_wall(batch: list[Candidate], wall: float) -> float:
    """Give each curve an equal share of the batch time outside its timed commands."""
    command_time = math.fsum(candidate.validation_seconds for candidate in batch)
    overhead = wall - command_time
    overhead_share = overhead / len(batch)
    for candidate in batch:
        candidate.validation_wall_seconds = (
            candidate.validation_seconds + overhead_share
        )
    return overhead


def validate(
    batch: list[Candidate], index: int, directory: Path
) -> dict[str, int | float]:
    """Replay the staged files together and measure wall time outside lock waiting."""
    source, commands = replay_source(batch)
    script = directory / f"batch-{index}.lean"
    script.write_text(source, encoding="utf-8")
    args = [*LAKE, "--json", str(script)]
    waiting = time.perf_counter()
    with lock.held_or_exit(ROOT, args):
        started = time.perf_counter()
        result = lock.run(args, root=ROOT, cwd=ROOT, capture_output=True, text=True)
        wall = time.perf_counter() - started
    log = directory / f"batch-{index}.log"
    log.write_text(result.stdout + result.stderr, encoding="utf-8")
    try:
        read_replay(result.stdout, result.returncode, commands)
    except ValueError as error:
        raise ValueError(f"{error}. See {log}") from error
    overhead = allocate_batch_wall(batch, wall)
    return {
        "curve_count": len(batch),
        "wall_seconds": wall,
        "overhead_seconds": overhead,
        "lock_wait_seconds": started - waiting,
    }


def summarize(samples: list[float]) -> dict[str, float]:
    """Summarize individual timings using the nearest-rank p95."""
    ordered = sorted(samples)
    return {
        "total_seconds": math.fsum(ordered),
        "median_seconds": statistics.median(ordered),
        "p95_seconds": ordered[math.ceil(len(ordered) * 0.95) - 1],
    }


def git_revision(directory: Path) -> str:
    """Identify the committed tree used by a benchmark stage."""
    return subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=directory, text=True
    ).strip()


def producer_provenance(package: Path) -> dict[str, Any]:
    """Identify the imported Python package and fingerprint changed source files."""
    package = package.resolve()
    source = find_checkout(package)
    if source is None or package != source / "src" / "verified_lmfdb":
        raise ValueError(
            "Run the benchmark with the Python package from a source checkout "
            "(for example, uv run --locked from that project)."
        )
    paths = ["src/verified_lmfdb", "pyproject.toml", "uv.lock"]
    modified = subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", "HEAD", "--", *paths],
        cwd=source,
        text=True,
    )
    untracked = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", *paths],
        cwd=source,
        text=True,
    )
    changes = {}
    for name in sorted(set(modified.split("\0") + untracked.split("\0")) - {""}):
        path = source / name
        changes[name] = (
            hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
        )
    return {
        "producer_checkout": str(source),
        "producer_revision": git_revision(source),
        "producer_source_changes": changes,
    }


def toolchain() -> dict[str, Any]:
    """Record the Lean toolchain and source revisions outside the measured run."""
    return {
        "verifier_revision": git_revision(ROOT),
        "lean": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib": git_revision(ROOT / ".lake" / "packages" / "mathlib"),
        "tauceti": git_revision(ROOT / ".lake" / "packages" / "TauCeti"),
        "machine": platform.platform(),
        "lean_threads": cpu.thread_budget(),
    }


def benchmark(
    dataset: Path, directory: Path, count: int, batch_size: int
) -> dict[str, Any]:
    """Generate the whole sample, replay the same bytes, and write JSON and CSV reports."""
    setup_start = time.perf_counter()
    data = dataset.read_bytes()
    curves = sample_curves(data, count)
    versions = toolchain()
    producer = producer_provenance(Path(__file__).resolve().parents[1])
    cypari, pari = session()
    directory = directory.resolve()
    directory.mkdir(parents=True)
    setup = time.perf_counter() - setup_start

    candidates = [
        generate(curve, directory / f"curve-{index}.json", pari, cypari.PariError)
        for index, curve in enumerate(curves)
    ]
    batches = []
    for start in range(0, len(candidates), batch_size):
        batches.append(
            validate(candidates[start : start + batch_size], len(batches), directory)
        )
        typer.echo(
            f"Replayed {min(start + batch_size, count)}/{count} curves", err=True
        )

    records = [
        {
            "label": candidate.label,
            "generation_seconds": candidate.generation_seconds,
            "validation_command_seconds": candidate.validation_seconds,
            "validation_wall_seconds": candidate.validation_wall_seconds,
            "verified": sum(
                row["status"] == Status.VERIFIED for row in candidate.outcomes.values()
            ),
            "rejected": sum(
                row["status"] == Status.REJECTED_BY_CHECKER
                for row in candidate.outcomes.values()
            ),
        }
        for candidate in candidates
    ]
    counts: Counter[str] = Counter()
    by_knowl: dict[str, Counter[str]] = defaultdict(Counter)
    for candidate in candidates:
        for knowl, outcome in candidate.outcomes.items():
            status = outcome["status"]
            counts[status] += 1
            by_knowl[knowl][status] += 1
    report = {
        **versions,
        **producer,
        "verifier_checkout": str(ROOT),
        "pari": PARI_VERSION,
        "cypari2": CYPARI_VERSION,
        "dataset": str(dataset),
        "dataset_sha256": hashlib.sha256(data).hexdigest(),
        "sample": "first labels in SHA-256 order",
        "command": shlex.join(["cd", str(ROOT)])
        + " && "
        + shlex.join(
            [
                "uv",
                "run",
                "--project",
                producer["producer_checkout"],
                "--locked",
                "--extra",
                "pari",
                "--no-build-package",
                "cypari2",
                "verified-lmfdb",
                "bench",
                "witness-pipeline",
                "--dataset",
                str(dataset.resolve()),
                "--output-dir",
                str(directory),
                "--count",
                str(count),
                "--batch-size",
                str(batch_size),
            ]
        ),
        "curve_count": count,
        "batch_size": batch_size,
        "setup_seconds": setup,
        "generation": summarize(
            [candidate.generation_seconds for candidate in candidates]
        ),
        "validation_commands": summarize(
            [candidate.validation_seconds for candidate in candidates]
        ),
        "validation_wall": summarize(
            [candidate.validation_wall_seconds for candidate in candidates]
        ),
        "validation_wall_seconds": math.fsum(
            batch["wall_seconds"] for batch in batches
        ),
        "validation_batches": batches,
        "validation_lock_wait_seconds": math.fsum(
            batch["lock_wait_seconds"] for batch in batches
        ),
        "outcomes": counts,
        "knowl_outcomes": by_knowl,
        "curves": [
            {
                **row,
                "knowls": candidate.outcomes,
                "omitted_primes": candidate.omitted_primes,
                "command_error": candidate.command_error,
            }
            for row, candidate in zip(records, candidates, strict=True)
        ],
    }
    (directory / "report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    with (directory / "timings.csv").open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
    return report


def main(
    output_dir: Annotated[
        Path, typer.Option(help="New directory for reports and untracked witnesses.")
    ],
    dataset: Annotated[Path, typer.Option()] = DATASET,
    count: Annotated[int, typer.Option(min=1)] = 100,
    batch_size: Annotated[int, typer.Option(min=1)] = 10,
) -> None:
    """Benchmark witness generation and Lean validation on a reproducible sample."""
    checkout()
    try:
        report = benchmark(dataset, output_dir, count, batch_size)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        typer.echo(str(error), err=True)
        raise typer.Exit(1) from None
    typer.echo(
        json.dumps(
            {
                key: report[key]
                for key in (
                    "curve_count",
                    "generation",
                    "validation_commands",
                    "validation_wall",
                    "validation_wall_seconds",
                    "outcomes",
                )
            },
            indent=2,
        )
    )
