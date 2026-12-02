"""Check Lean style, build the libraries, run the regression tests and fresh replays."""

import argparse
import os
import shlex
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Regression tests and axiom audits are the `RegressionTests` library in
# lakefile.certificates.lean; `lake test` builds it and Lake caches each module.
# These files stay as fresh replays outside that cache.
FRESH_REPLAYS = (
    # A deliberate source check of the compiled Cubic fixture, independent of its .olean.
    "tests/VerifiedLcalcTests/Fixtures/Cubic.lean",
    # Lists VerifiedLcalc/Certificate/Witnesses; Lake cannot track a directory listing.
    "tests/consumers/WitnessLayout.lean",
)


def jobs() -> int:
    """Number of replays to run at once. CI sets VERIFIED_LCALC_JOBS; the default is 2."""
    return max(1, int(os.environ.get("VERIFIED_LCALC_JOBS", "2")))


def environment() -> dict[str, str]:
    """Cap Lean's thread pool, and so Lake's build parallelism, at the same number."""
    return {
        **os.environ,
        "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", str(jobs())),
    }


def niceness(args: list[str]) -> list[str]:
    """Lower the priority of local runs so the machine stays usable. CI is unchanged."""
    return args if os.environ.get("CI") else ["nice", "-n", "10", *args]


def run(args: list[str]) -> None:
    print(shlex.join(args), flush=True)
    subprocess.run(niceness(args), cwd=ROOT, env=environment(), check=True)


def replay(commands: list[list[str]]) -> None:
    """Run independent commands concurrently, printing each one's output in order."""

    def one(args: list[str]) -> tuple[list[str], int, str, float]:
        start = time.monotonic()
        done = subprocess.run(
            niceness(args),
            cwd=ROOT,
            env=environment(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        return args, done.returncode, done.stdout, time.monotonic() - start

    failed = False
    with ThreadPoolExecutor(max_workers=jobs()) as pool:
        for args, code, output, seconds in pool.map(one, commands):
            print(f"{shlex.join(args)}  ({seconds:.0f}s)", flush=True)
            print(output, end="", flush=True)
            if code:
                print(f"FAILED with exit code {code}: {shlex.join(args)}", flush=True)
                failed = True
    if failed:
        raise SystemExit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument(
        "--skip-style",
        action="store_true",
        help="skip the style check, for callers that already ran it",
    )
    parser.add_argument(
        "--style-base",
        help="Git revision for the style check (default: merge base with origin/main)",
    )
    args = parser.parse_args()
    certificates = ["lake", "-f", "lakefile.certificates.lean"]
    if not args.skip_style:
        # Style failures surface before the build; this builds only the checked files' imports.
        base = (
            args.style_base
            or subprocess.check_output(
                ["git", "merge-base", "HEAD", "origin/main"], cwd=ROOT, text=True
            ).strip()
        )
        run([sys.executable, "scripts/check_lean_style.py", base])
    if not args.skip_build:
        run(["lake", "build"])
        run(
            [
                *certificates,
                "build",
                "CertifiedCurves",
                "VerifiedLcalc.Certificates",
                "VerifiedLcalcTests",
                "VerifiedLcalc.Verification.Precision",
                "VerifiedLcalcTests.Fixtures.LmfdbCI",
                "VerifiedLcalcTests.Fixtures.TwoFactorTorsion",
            ]
        )
    run([*certificates, "test"])
    replay([["lake", "env", "lean", source] for source in FRESH_REPLAYS])
    print("All Lean checks passed.", flush=True)


if __name__ == "__main__":
    main()
