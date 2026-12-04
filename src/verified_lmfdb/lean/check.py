"""Check Lean style, build the libraries, run the regression tests and fresh replays."""

import shlex
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from typing import Annotated

import typer

from verified_lmfdb.lean import lock
from verified_lmfdb.lean.cpu import environment, jobs, thread_budget
from verified_lmfdb.paths import ROOT, checkout

# Regression tests and axiom audits are the `RegressionTests` library in
# lakefile.certificates.lean; `lake test` builds it and Lake caches each module.
# These files stay as fresh replays outside that cache.
FRESH_REPLAYS = (
    # A deliberate source check of the compiled Cubic fixture, independent of its .olean.
    "tests/VerifiedLmfdbTests/Fixtures/Cubic.lean",
    # Lists VerifiedLmfdb/Certificate/Witnesses; Lake cannot track a directory listing.
    "tests/consumers/WitnessLayout.lean",
    # The complete source-directory audit must see new and unimported files too.
    "tests/consumers/CertificateSourceBoundary.lean",
)


def run(args: list[str]) -> None:
    print(shlex.join(args), flush=True)
    lock.run(args, root=ROOT, env=environment(), cwd=ROOT, check=True)


def replay(commands: list[list[str]]) -> None:
    """Run independent commands concurrently, printing each one's output in order.

    The concurrent children share the thread budget, so their Lean threads never
    add up to more than `thread_budget()`.
    """
    with lock.held_or_exit(ROOT):
        replay_locked(commands)


def replay_locked(commands: list[list[str]]) -> None:
    """Run replays sharing the lock acquired before any worker thread starts."""
    workers = max(1, min(jobs(), thread_budget(), len(commands)))
    threads = max(1, thread_budget() // workers)

    def one(args: list[str]) -> tuple[list[str], int, str, float]:
        start = time.monotonic()
        done = lock.run(
            args,
            root=ROOT,
            env=environment(threads),
            cwd=ROOT,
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
    no_wait: lock.NoWait = False,
    timeout: lock.Timeout = None,
) -> None:
    """Check Lean style, build the libraries, run the regression tests and fresh replays.

    The whole run holds the build lock of the checkout's dependency directory (see
    `verified-lmfdb lean lock`); the style check it starts shares that lock.
    """
    root = checkout()
    with lock.held_or_exit(root, wait=not no_wait, timeout=timeout):
        regressions(skip_build, skip_style, style_base)


def regressions(skip_build: bool, skip_style: bool, style_base: str | None) -> None:
    """The steps of `main`, run while it holds the build lock."""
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
                "VerifiedLmfdb.Certificate.Contracts",
                "VerifiedLmfdbTests",
                "VerifiedLmfdb.Verification.Precision",
                "VerifiedLmfdbTests.Fixtures.LmfdbCI",
                "VerifiedLmfdbTests.Fixtures.TwoFactorTorsion",
            ]
        )
    run([*certificates, "test"])
    replay([["lake", "env", "lean", source] for source in FRESH_REPLAYS])
    print("All Lean checks passed.", flush=True)
