"""Time fresh Lean checking, compiled-theorem reuse, and warm Lake reuse separately.

This is process orchestration only. Witness interpretation, computation and proofs
remain in Lean. Dependencies are built once before measurements; "fresh" means a
new Lean process and source check, not an emptied operating-system file cache.
"""

import hashlib
import json
import os
import platform
import resource
import statistics
import subprocess
import tempfile
import time
from enum import StrEnum
from pathlib import Path
from typing import Annotated, TypedDict

import typer

from verified_lmfdb.lean import lock
from verified_lmfdb.paths import ROOT, checkout

LAKE = ["lake", "-f", "lakefile.certificates.lean"]
HEADER = """module
public import VerifiedLmfdb.Tactic.CertifyEC
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
"""
CONSUMER = """module
public import CertifiedCurves.Json
@[expose] public section
open VerifiedLmfdb VerifiedLmfdb.Modularity

theorem reused_rank :
    analyticOrderAt (modularWitness Curve37.curve Curve37.nonsingular).formL
      (1 : ℂ) = 1 := Curve37.analytic_rank
"""


class Launcher(StrEnum):
    """How each measured Lean process is started."""

    lake = "lake"
    direct = "direct"


class Case(StrEnum):
    """A measurement the benchmark can run."""

    bare = "bare"
    import_only = "import_only"
    cached_proof = "cached_proof"
    curve_11a1 = "11a1"
    curve_37a1 = "37a1"
    curve_112a2 = "112a2"
    batch = "batch"
    warm_lake = "warm_lake"


class Sample(TypedDict):
    wall_seconds: float
    cpu_seconds: float


class Measurement(TypedDict):
    samples: list[Sample]
    median_wall_seconds: float
    median_cpu_seconds: float


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def captured(args: list[str]) -> str:
    """Standard output of `args`, run like the measured commands."""
    return lock.run(
        args, root=ROOT, cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True
    ).stdout.strip()


def mathlib_revision() -> str:
    """Read the Git revision of the Mathlib checkout in Lake's source search path."""
    source_path = captured([*LAKE, "env", "printenv", "LEAN_SRC_PATH"])
    for entry in source_path.split(os.pathsep):
        checkout = (ROOT / entry).resolve()
        if not (checkout / "Mathlib.lean").is_file():
            continue
        top, revision = captured(
            ["git", "-C", str(checkout), "rev-parse", "--show-toplevel", "HEAD"]
        ).splitlines()
        if Path(top).resolve() != checkout:
            raise RuntimeError(
                f"Mathlib source directory is not a checkout root: {checkout}"
            )
        return revision
    raise RuntimeError("Lake did not resolve a Mathlib source checkout")


def run(args: list[str], log: Path, env: dict[str, str] | None = None) -> Sample:
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.perf_counter()
    result = lock.run(
        args, root=ROOT, env=env, cwd=ROOT, capture_output=True, text=True
    )
    wall = time.perf_counter() - started
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    log.write_text(result.stdout + result.stderr)
    if result.returncode:
        raise RuntimeError(f"Lean command failed; see {log}")
    return {
        "wall_seconds": wall,
        "cpu_seconds": after.ru_utime
        + after.ru_stime
        - before.ru_utime
        - before.ru_stime,
    }


def measure(
    args: list[str],
    label: str,
    repetitions: int,
    logs: Path,
    env: dict[str, str] | None = None,
) -> Measurement:
    samples = [run(args, logs / f"{label}-{i}.log", env) for i in range(repetitions)]
    value: Measurement = {
        "samples": samples,
        "median_wall_seconds": statistics.median(s["wall_seconds"] for s in samples),
        "median_cpu_seconds": statistics.median(s["cpu_seconds"] for s in samples),
    }
    print(
        f"{label}: {value['median_wall_seconds']:.3f}s wall, "
        f"{value['median_cpu_seconds']:.3f}s CPU (median)",
        flush=True,
    )
    return value


def main(
    output: Annotated[Path, typer.Option()],
    repetitions: Annotated[int, typer.Option(min=1)] = 3,
    launcher: Annotated[
        Launcher,
        typer.Option(
            help="Direct resolves LEAN_PATH once, then starts Lean without Lake"
        ),
    ] = Launcher.lake,
    profile: Annotated[
        bool,
        typer.Option(
            "--profile",
            help="Collect a separate, untimed kernel profile for each curve",
        ),
    ] = False,
    cases: Annotated[
        list[Case] | None,
        typer.Option(
            help="Select a measurement; repeat for several. Default runs every case"
        ),
    ] = None,
) -> None:
    """Time fresh Lean checking, compiled-theorem reuse, and warm Lake reuse separately.

    This is process orchestration only. Witness interpretation, computation and proofs
    remain in Lean. Dependencies are built once before measurements; "fresh" means a
    new Lean process and source check, not an emptied operating-system file cache.

    The whole run holds the build lock, so no other Lake run in the same dependency
    directory overlaps the measurements. Outside CI the measured processes run under
    the local CPU cap (at most 2 Lean threads, `nice -n 10`), which the timings reflect.
    """
    root = checkout()
    with lock.held_or_exit(root):
        benchmark(output, repetitions, launcher, profile, cases)


def benchmark(
    output: Path,
    repetitions: int,
    launcher: Launcher,
    profile: bool,
    cases: list[Case] | None,
) -> None:
    """The measurements of `main`, run while it holds the build lock."""
    selected = [case.value for case in cases or []]
    output = output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    logs = output.parent / (output.stem + "-logs")
    logs.mkdir(parents=True, exist_ok=True)
    run([*LAKE, "build", "CertifiedCurves"], logs / "prebuild.log")
    results: dict[str, Measurement] = {}
    env = None
    lean = [*LAKE, "env", "lean"]
    if launcher is Launcher.direct:
        env = dict(os.environ)
        env["LEAN_PATH"] = captured([*LAKE, "env", "printenv", "LEAN_PATH"])
        lean = [str(Path(captured(["lean", "--print-prefix"])) / "bin" / "lean")]
    report = {
        "schema": "verified-lcalc.certify-ec-benchmark.v2",
        "description": "Fresh processes; existing dependency artifacts; OS caches not flushed",
        "repetitions": repetitions,
        "launcher": launcher.value,
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib_revision": mathlib_revision(),
        "git_revision": captured(["git", "rev-parse", "HEAD"]),
        "git_diff_sha256": hashlib.sha256(
            captured(["git", "diff"]).encode()
        ).hexdigest(),
        "platform": platform.platform(),
        "command_sha256": digest(ROOT / "VerifiedLmfdb/Tactic/CertifyEC.lean"),
        "interval_core_sha256": digest(
            ROOT / "VerifiedLmfdb/Numerics/RealIntervalCore.lean"
        ),
        "source_sha256": {
            str(path.relative_to(ROOT)): digest(path)
            for path in sorted((ROOT / "VerifiedLmfdb").rglob("*.lean"))
        },
        "results": results,
    }

    def save() -> None:
        output.write_text(json.dumps(report, indent=2) + "\n")

    inputs = {
        label: ROOT / "data/witnesses" / f"{label}.json"
        for label in ["11a1", "37a1", "112a2"]
    }
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(
        prefix="certify-ec-bench-", dir=ROOT / ".lake"
    ) as tmp:
        work = Path(tmp)
        sources = {"bare": "module\n", "import_only": HEADER, "cached_proof": CONSUMER}
        for label, path in inputs.items():
            sources[label] = (
                HEADER
                + 'certify_ec Bench from_json_string r#"'
                + path.read_text()
                + '"#\n'
            )
        sources["batch"] = HEADER + "".join(
            "certify_ec Bench"
            + str(i)
            + ' from_json_string r#"'
            + path.read_text()
            + '"#\n'
            for i, path in enumerate(inputs.values())
        )
        report["witness_sha256"] = {
            label: digest(path) for label, path in inputs.items()
        }
        report["batch_curves"] = list(inputs)
        for label, source in sources.items():
            if selected and label not in selected:
                continue
            file = work / (label + ".lean")
            file.write_text(source)
            results[label] = measure(
                [
                    *lean,
                    "-o",
                    str(file.with_suffix(".olean")),
                    str(file),
                ],
                label,
                repetitions,
                logs,
                env,
            )
            save()
        if profile:
            for label in inputs:
                if selected and label not in selected:
                    continue
                file = work / (label + "-profile.lean")
                file.write_text(
                    sources[label].replace(
                        HEADER,
                        HEADER
                        + "set_option profiler true\nset_option trace.profiler true\n"
                        + "set_option trace.profiler.threshold 10\n",
                    )
                )
                run([*lean, str(file)], logs / f"{label}-profile.log", env)
        if not selected or "warm_lake" in selected:
            results["warm_lake"] = measure(
                [*LAKE, "build", "CertifiedCurves"], "warm_lake", repetitions, logs
            )
    if "batch" in results:
        report["batch_wall_seconds_per_curve"] = results["batch"][
            "median_wall_seconds"
        ] / len(inputs)
    save()
    print(f"Report: {output}")
