"""Check Lean style, build the libraries, run the regression tests and fresh replays."""

import os
import shlex
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from typing import Annotated

import typer

from verified_lmfdb.paths import ROOT, checkout

# Regression tests and axiom audits are the `RegressionTests` library in
# lakefile.certificates.lean; `lake test` builds it and Lake caches each module.
# These files stay as fresh replays outside that cache.
FRESH_REPLAYS = (
    # A deliberate source check of the compiled Cubic fixture, independent of its .olean.
    "tests/VerifiedLmfdbTests/Fixtures/Cubic.lean",
    # Lists VerifiedLmfdb/Certificate/Witnesses; Lake cannot track a directory listing.
    "tests/consumers/WitnessLayout.lean",
)


def jobs() -> int:
    """Number of replays to run at once. CI sets VERIFIED_LMFDB_JOBS; the default is 2."""
    return max(1, int(os.environ.get("VERIFIED_LMFDB_JOBS", "2")))


def thread_budget() -> int:
    """Total Lean threads for this run: LEAN_NUM_THREADS if set, else the job count."""
    return max(1, int(os.environ.get("LEAN_NUM_THREADS", str(jobs()))))


def environment(threads: int | None = None) -> dict[str, str]:
    """Give one Lean or Lake process `threads` threads, by default the whole budget."""
    return {**os.environ, "LEAN_NUM_THREADS": str(threads or thread_budget())}


def niceness(args: list[str]) -> list[str]:
    """Lower the priority of local runs so the machine stays usable. CI is unchanged."""
    return args if os.environ.get("CI") else ["nice", "-n", "10", *args]


def run(args: list[str]) -> None:
    print(shlex.join(args), flush=True)
    subprocess.run(niceness(args), cwd=ROOT, env=environment(), check=True)


def replay(commands: list[list[str]]) -> None:
    """Run independent commands concurrently, printing each one's output in order.

    The concurrent children share the thread budget, so their Lean threads never
    add up to more than `thread_budget()`.
    """
    workers = max(1, min(jobs(), thread_budget(), len(commands)))
    threads = max(1, thread_budget() // workers)

    def one(args: list[str]) -> tuple[list[str], int, str, float]:
        start = time.monotonic()
        done = subprocess.run(
            niceness(args),
            cwd=ROOT,
            env=environment(threads),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        return args, done.returncode, done.stdout, time.monotonic() - start

    failed = False
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for args, code, output, seconds in pool.map(one, commands):
            print(f"{shlex.join(args)}  ({seconds:.0f}s)", flush=True)
            print(output, end="", flush=True)
            if code:
                print(f"FAILED with exit code {code}: {shlex.join(args)}", flush=True)
                failed = True
    if failed:
        raise SystemExit(1)


def main(
    skip_build: Annotated[bool, typer.Option("--skip-build")] = False,
    skip_style: Annotated[
        bool,
        typer.Option(
            "--skip-style",
            help="skip the style check, for callers that already ran it",
        ),
    ] = False,
    style_base: Annotated[
        str | None,
        typer.Option(
            help="Git revision for the style check (default: merge base with origin/main)",
        ),
    ] = None,
) -> None:
    """Check Lean style, build the libraries, run the regression tests and fresh replays."""
    checkout()
    certificates = ["lake", "-f", "lakefile.certificates.lean"]
    if not skip_style:
        # Style failures surface before the build; this builds only the checked files' imports.
        base = (
            style_base
            or subprocess.check_output(
                ["git", "merge-base", "HEAD", "origin/main"], cwd=ROOT, text=True
            ).strip()
        )
        # Local runs check the working tree, so uncommitted edits are linted too.
        run(
            [
                sys.executable,
                "-m",
                "verified_lmfdb",
                "lean",
                "style",
                "--working-tree",
                base,
            ]
        )
    if not skip_build:
        run(["lake", "build"])
        run(
            [
                *certificates,
                "build",
                "CertifiedCurves",
                "VerifiedLmfdb.Certificates",
                "VerifiedLmfdbTests",
                "VerifiedLmfdb.Verification.Precision",
                "VerifiedLmfdbTests.Fixtures.LmfdbCI",
                "VerifiedLmfdbTests.Fixtures.TwoFactorTorsion",
            ]
        )
    run([*certificates, "test"])
    replay([["lake", "env", "lean", source] for source in FRESH_REPLAYS])
    print("All Lean checks passed.", flush=True)
