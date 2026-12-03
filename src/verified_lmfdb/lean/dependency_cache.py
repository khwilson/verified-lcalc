"""CI dependency-cache keys and local-first hydration using pinned upstream APIs."""

import hashlib
import json
import os
import platform
import subprocess
import time
from enum import StrEnum
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.lean import cache_roots, lock
from verified_lmfdb.paths import checkout

VERSION = "lean-dependencies-v2"
INPUTS = (
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "lakefile.certificates.lean",
    "tools/tauceti-cache.toml",
)
HELPER = Path(__file__).with_name("hydrate_mathlib.lean")


class Mode(StrEnum):
    """Normal caching, or an isolated cold/warm pair in one validation workflow."""

    normal = "normal"
    cold = "cold"
    warm = "warm"


def cache_key(
    root: Path,
    mathlib: list[str],
    tauceti: list[str],
    system: str,
    architecture: str,
    mode: Mode = Mode.normal,
    run_id: str = "",
) -> tuple[str, str]:
    """Key exact dependency/toolchain inputs and roots; never fall back across pins."""
    digest = hashlib.sha256()
    for name in INPUTS:
        data = (root / name).read_bytes()
        digest.update(name.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
    roots = hashlib.sha256(
        json.dumps([sorted(set(mathlib)), sorted(set(tauceti))]).encode()
    ).hexdigest()
    host = hashlib.sha256(f"{system}/{architecture}".encode()).hexdigest()[:16]
    prefix = f"{VERSION}-{host}-{digest.hexdigest()}-"
    if mode != Mode.normal:
        if not run_id.isdecimal():
            raise ValueError("Cold/warm validation requires a numeric GITHUB_RUN_ID")
        prefix = f"probe-{run_id}-{prefix}"
    return prefix + roots, prefix


def plan(
    mode: Annotated[Mode, typer.Option()] = Mode.normal,
) -> None:
    """Print GitHub output keys after the dependency sources have been initialized."""
    root = checkout()
    mathlib, tauceti = cache_roots.collect(root)
    if not mathlib:
        raise SystemExit("No targeted Mathlib cache roots")
    key, prefix = cache_key(
        root,
        mathlib,
        tauceti,
        os.environ.get("RUNNER_OS", platform.system()),
        os.environ.get("RUNNER_ARCH", platform.machine()),
        mode,
        os.environ.get("GITHUB_RUN_ID", ""),
    )
    print(f"key={key}")
    # Validation runs restore only their exact, isolated cold-job key.
    print(f"restore-prefix={prefix if mode == Mode.normal else ''}")


def archives(directory: Path) -> dict[str, tuple[int, int]]:
    """Archive metadata for diagnostic hit/download byte counts, not proof evidence."""
    return {
        path.name: (path.stat().st_size, path.stat().st_mtime_ns)
        for path in directory.glob("*.ltar")
        if path.is_file()
    }


def hydrate(
    local_only: Annotated[bool, typer.Option("--local-only")] = False,
    output: Annotated[Path, typer.Option()] = Path(
        ".lake/dependency-cache-metrics.json"
    ),
) -> None:
    """Hydrate restored archives first, fetch genuine misses, then hydrate new files.

    Local-only mode never calls the downloader and requires the targeted archive
    set to be complete. Corrupt restored files are removed by upstream leantar;
    normal mode fetches those misses once and fails if final hydration still fails.
    """
    root = checkout()
    mathlib, _ = cache_roots.collect(root)
    if not mathlib:
        raise SystemExit("No targeted Mathlib cache roots")
    cache = lock.mathlib_cache_dir()
    environment = dict(os.environ)
    if local_only:
        manifest = json.loads((root / "lake-manifest.json").read_text())
        packages = root / manifest["packagesDir"]
        if any(not (packages / row["name"]).is_dir() for row in manifest["packages"]):
            raise SystemExit(
                "Local-only hydration requires initialized dependency sources"
            )
        environment |= {
            "LAKE_ARTIFACT_CACHE": "false",
            "LAKE_RESTORE_ARTIFACTS": "false",
        }
    before = archives(cache)
    metrics: dict[str, object] = {
        "local_only": local_only,
        "restored_archives": len(before),
        "restored_archive_bytes": sum(size for size, _ in before.values()),
        "downloaded_archives": 0,
        "downloaded_archive_bytes": 0,
        "phases": [],
    }
    phases: list[dict[str, object]] = []

    def run(name: str, command: list[str]) -> int:
        started = time.monotonic()
        done = lock.run(
            command,
            root=root,
            cwd=root,
            env=environment,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )
        print(f"=== {name} ===\n{done.stdout}", flush=True)
        phases.append(
            {
                "name": name,
                "seconds": round(time.monotonic() - started, 3),
                "exit_code": done.returncode,
            }
        )
        return done.returncode

    unpack = ["lake", "env", "lean", "--run", str(HELPER), *mathlib]
    code = 0
    # Own both writable directories across every phase, including local unpack.
    with lock.held_or_exit(root, ["lake", "exe", "cache", "get-"]):
        code = run("bootstrap", ["lake", "build", "cache"])
        if code == 0:
            code = run(
                "local-hydration",
                unpack + ["--require-complete"],
            )
            if code and not local_only:
                print(
                    "Local artifacts incomplete; fetching misses before one final retry.",
                    flush=True,
                )
                prefetch = archives(cache)
                code = run("fetch-missing", ["lake", "exe", "cache", "get-", *mathlib])
                afterfetch = archives(cache)
                changed = {k: v for k, v in afterfetch.items() if prefetch.get(k) != v}
                metrics["downloaded_archives"] = len(changed)
                metrics["downloaded_archive_bytes"] = sum(
                    v[0] for v in changed.values()
                )
                if code == 0:
                    code = run("final-hydration", unpack)
    metrics |= {"phases": phases, "exit_code": code}
    if local_only:
        metrics |= {"downloaded_archives": 0, "downloaded_archive_bytes": 0}
    destination = output if output.is_absolute() else root / output
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(metrics, indent=2) + "\n")
    summary = json.dumps(metrics, indent=2)
    print(summary, flush=True)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with Path(path).open("a") as handle:
            handle.write(
                f"\n### Dependency cache hydration\n\n```json\n{summary}\n```\n"
            )
    raise typer.Exit(code)
