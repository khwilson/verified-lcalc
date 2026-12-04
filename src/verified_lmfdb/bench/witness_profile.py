"""Opt-in startup and named certificate checks for a runner's witness JSON."""

import hashlib
import json
import re
from pathlib import Path
from statistics import median
from subprocess import SubprocessError
from typing import Annotated, Any, TypedDict

import typer

from verified_lmfdb.bench.certify_ec import Sample, captured, run
from verified_lmfdb.bench.witness_pipeline import TIMING, toolchain
from verified_lmfdb.lean import lock
from verified_lmfdb.paths import ROOT, checkout
from verified_lmfdb.produce.ec_witness import LAKE

HEADER = "import VerifiedLmfdb.Tactic.CertifyEC\nset_option Elab.async false\n"
TRACE = re.compile(r"\s*\[(Kernel|Elab\.command)\] \[([\d.]+)\] \S+ (.+)")
PROOF = re.compile(r"theorem (?:_root_\.)?(Profiled\.[^\s:]+)")
KERNEL = re.compile(r"typechecking declarations \[(.+)\]")


class Span(TypedDict):
    """A single Lean trace span for a certificate declaration."""

    name: str
    seconds: float


def startup_samples(directory: Path, repetitions: int) -> dict[str, Any]:
    """Measure direct Lean startup, Lake startup, and checker imports in matched rounds."""
    lean = str(Path(captured(["lean", "--print-prefix"])) / "bin" / "lean")
    bare = directory / "bare.lean"
    bare.write_text("module\n", encoding="utf-8")
    imports = directory / "import-only.lean"
    imports.write_text(HEADER, encoding="utf-8")
    commands = {
        "direct_bare": [lean, "--json", str(bare)],
        "lake_bare": [*LAKE, "--json", str(bare)],
        "lake_checker_import": [*LAKE, "--json", str(imports)],
    }
    samples: dict[str, list[Sample]] = {label: [] for label in commands}
    for n in range(repetitions):
        order = list(commands) if n % 2 == 0 else list(reversed(commands))
        for label in order:
            samples[label].append(
                run(commands[label], directory / f"startup-{label}-{n}.log")
            )
    return {
        label: {
            "samples": values,
            "median_wall_seconds": median(s["wall_seconds"] for s in values),
            "median_cpu_seconds": median(s["cpu_seconds"] for s in values),
        }
        for label, values in samples.items()
    }


def read_profile(log: Path) -> tuple[float, list[Span], list[Span]]:
    """Extract named Lean proof spans from JSON diagnostics without combining levels."""
    times = []
    elaboration: list[Span] = []
    kernel: list[Span] = []
    for line in log.read_text(encoding="utf-8").splitlines():
        # The log also contains the subprocess's stderr (e.g. a Lake warning).
        if not line.startswith("{"):
            continue
        data = json.loads(line)["data"]
        if match := TIMING.fullmatch(data):
            times.append(int(match[1]) / 1000)
        for message in data.splitlines():
            trace = TRACE.fullmatch(message)
            if not trace:
                continue
            trace_class, seconds, description = trace.groups()
            if trace_class == "Elab.command" and (proof := PROOF.match(description)):
                elaboration.append({"name": proof[1], "seconds": float(seconds)})
            if trace_class == "Kernel" and (check := KERNEL.fullmatch(description)):
                if check[1].startswith("Profiled."):
                    kernel.append({"name": check[1], "seconds": float(seconds)})
    if len(times) != 1:
        raise ValueError(f"Expected one timed certify_ec command in {log}")
    # Both kinds of span can have children. Keep them separate and report individual
    # timings; summing them could count the same work twice.
    elaboration.sort(key=lambda span: span["seconds"], reverse=True)
    kernel.sort(key=lambda span: span["seconds"], reverse=True)
    return times[0], elaboration, kernel


def profile_witness(
    witness: Path, directory: Path, index: int, threshold: int
) -> dict[str, Any]:
    """Trace the same public checker used in an ordinary replay."""
    payload = witness.read_bytes()
    staged = directory / f"witness-{index}.json"
    staged.write_bytes(payload)
    script = directory / f"profile-{index}.lean"
    script.write_text(
        HEADER
        + "set_option trace.profiler true\n"
        + f"set_option trace.profiler.threshold {threshold}\n"
        + f'#time certify_ec Profiled from_json "{staged.name}"\n',
        encoding="utf-8",
    )
    log = directory / f"profile-{index}.log"
    process = run([*LAKE, "--json", str(script)], log)
    command_seconds, elaboration, kernel = read_profile(log)
    return {
        "input": str(witness),
        "sha256": hashlib.sha256(payload).hexdigest(),
        "log": log.name,
        "process": process,
        "command_seconds": command_seconds,
        "proof_elaboration": elaboration,
        "kernel_checks": kernel,
    }


def benchmark(
    witnesses: list[Path], output_dir: Path, repetitions: int, threshold_ms: int
) -> dict[str, Any]:
    """Write a versioned runner report for explicit witness inputs."""
    witnesses = [witness.resolve(strict=True) for witness in witnesses]
    directory = output_dir.resolve()
    directory.mkdir(parents=True)
    with lock.held_or_exit(ROOT):
        report = {
            "schema": "verified-lmfdb.witness-profile.v1",
            **toolchain(),
            "startup_repetitions": repetitions,
            "trace_threshold_ms": threshold_ms,
            "startup": startup_samples(directory, repetitions),
            "witnesses": [
                profile_witness(witness, directory, index, threshold_ms)
                for index, witness in enumerate(witnesses)
            ],
        }
    (directory / "report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report


def main(
    witnesses: Annotated[
        list[Path], typer.Argument(help="Existing witness JSON files.")
    ],
    output_dir: Annotated[
        Path, typer.Option(help="New directory for the profiling report.")
    ],
    repetitions: Annotated[
        int, typer.Option(min=1, help="Startup measurements per case.")
    ] = 3,
    threshold_ms: Annotated[
        int, typer.Option(min=1, help="Minimum reported Lean trace span.")
    ] = 25,
) -> None:
    """Profile Lean startup and named checks separately from timed or production replay."""
    checkout()
    try:
        report = benchmark(witnesses, output_dir, repetitions, threshold_ms)
    except (OSError, ValueError, RuntimeError, SubprocessError) as error:
        typer.echo(str(error), err=True)
        raise typer.Exit(1) from None
    typer.echo(json.dumps(report, indent=2))
