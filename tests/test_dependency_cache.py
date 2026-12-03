"""Dependency cache compatibility, local-only hydration and corrupt-cache fallback."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from verified_lmfdb.lean.dependency_cache import INPUTS, Mode, cache_key
from verified_lmfdb.paths import MARKERS

FAKE_LAKE = f"""#!{sys.executable}
import json, os, sys
from pathlib import Path
args = sys.argv[1:]
with open(os.environ["CACHE_CALLS"], "a") as log:
    log.write(json.dumps(args) + "\\n")
cache = Path(os.environ["MATHLIB_CACHE_DIR"])
cache.mkdir(parents=True, exist_ok=True)
archive = cache / "0000000000000001.ltar"
if args == ["build", "cache"]:
    sys.exit(int(os.environ.get("FAIL_BOOTSTRAP", "0")))
if args[:3] == ["exe", "cache", "get-"]:
    if os.environ.get("FAIL_FETCH"):
        sys.exit(7)
    if not archive.exists():
        archive.write_bytes(b"valid")
    print("fetch complete")
elif args[:3] == ["env", "lean", "--run"]:
    if archive.exists() and archive.read_bytes() != b"valid":
        archive.unlink()  # upstream leantar's --delete-corrupted behavior
        sys.exit(1)
    if "--require-complete" in args and not archive.exists():
        sys.exit(3)
    if os.environ.get("FAIL_UNPACK"):
        sys.exit(8)
    if archive.exists():
        Path(".lake/hydrated").write_text("restored locally")
else:
    sys.exit("unexpected command")
"""


@pytest.fixture
def project(tmp_path: Path) -> Path:
    root = tmp_path / "project"
    root.mkdir()
    for name in INPUTS:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("pinned\n")
    for marker in MARKERS:
        (root / marker).touch()
    (root / "lake-manifest.json").write_text(
        json.dumps(
            {
                "packagesDir": ".lake/packages",
                "packages": [{"name": "mathlib"}, {"name": "TauCeti"}],
            }
        )
    )
    tauceti = root / ".lake/packages/TauCeti"
    (tauceti / "TauCeti").mkdir(parents=True)
    (tauceti / "TauCeti/X.lean").write_text("import Mathlib.Data.Nat.Basic\n")
    (root / ".lake/packages/mathlib").mkdir()
    (root / "VerifiedLmfdb.lean").write_text("import TauCeti.X\n")
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    subprocess.run(["git", "-C", str(root), "add", "."], check=True)
    return root


def test_keys_change_with_pins_platform_and_target_set(project: Path) -> None:
    def key() -> tuple[str, str]:
        return cache_key(project, ["Mathlib.X"], ["TauCeti.X"], "Linux", "X64")

    original, prefix = key()
    assert (
        cache_key(project, ["Mathlib.X", "Mathlib.X"], ["TauCeti.X"], "Linux", "X64")
        == key()
    )
    # Ordinary proof changes preserve an import-identical dependency cache.
    (project / "VerifiedLmfdb.lean").write_text("import TauCeti.X\n-- proof edit\n")
    assert key() == (original, prefix)
    changed_roots = cache_key(project, ["Mathlib.Y"], ["TauCeti.X"], "Linux", "X64")
    assert changed_roots[0] != original and changed_roots[1] == prefix
    changed_tau = cache_key(project, ["Mathlib.X"], ["TauCeti.Y"], "Linux", "X64")
    assert changed_tau[0] != original
    assert (
        cache_key(project, ["Mathlib.X"], ["TauCeti.X"], "Linux", "ARM64")[1] != prefix
    )
    for path in INPUTS:
        before = (project / path).read_bytes()
        (project / path).write_bytes(before + b"change")
        assert key()[1] != prefix
        (project / path).write_bytes(before)


def test_probe_namespace_is_exact_and_separate(project: Path) -> None:
    args = (project, ["Mathlib.X"], ["TauCeti.X"], "Linux", "X64")
    normal, _ = cache_key(*args)
    cold, _ = cache_key(*args, Mode.cold, "123")
    assert cold == cache_key(*args, Mode.warm, "123")[0]
    assert not cold.startswith(normal) and not normal.startswith("probe-")
    assert cold != cache_key(*args, Mode.cold, "124")[0]
    with pytest.raises(ValueError):
        cache_key(*args, Mode.warm, "")


class Harness:
    def __init__(self, project: Path) -> None:
        self.root = project
        self.cache = project.parent / "archives"
        self.calls = project.parent / "calls.jsonl"
        bindir = project.parent / "bin"
        bindir.mkdir()
        executable = bindir / "lake"
        executable.write_text(FAKE_LAKE)
        executable.chmod(0o755)
        self.env = dict(os.environ) | {
            "PATH": f"{bindir}{os.pathsep}{os.environ['PATH']}",
            "CI": "1",
            "MATHLIB_CACHE_DIR": str(self.cache),
            "CACHE_CALLS": str(self.calls),
        }
        self.env.pop("GITHUB_STEP_SUMMARY", None)

    def run(self, *args: str, **env: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-m", "verified_lmfdb", "lean", "hydrate-cache", *args],
            cwd=self.root,
            env=self.env | env,
            text=True,
            capture_output=True,
            check=False,
            timeout=30,
        )

    def commands(self) -> list[list[str]]:
        return [json.loads(line) for line in self.calls.read_text().splitlines()]

    def metrics(self) -> dict:
        return json.loads(
            (self.root / ".lake/dependency-cache-metrics.json").read_text()
        )


@pytest.mark.parametrize("warm_args", [(), ("--local-only",)])
def test_cold_then_warm_hydration(project: Path, warm_args: tuple[str, ...]) -> None:
    harness = Harness(project)
    cold = harness.run()
    assert cold.returncode == 0, cold.stderr
    assert harness.metrics()["restored_archives"] == 0
    assert harness.metrics()["downloaded_archives"] == 1
    assert harness.metrics()["downloaded_archive_bytes"] == 5
    # Simulate an empty hydrated tree with only the archive restored.
    (project / ".lake/hydrated").unlink()
    harness.calls.write_text("")
    warm = harness.run(*warm_args)
    assert warm.returncode == 0, warm.stderr
    assert (project / ".lake/hydrated").read_text() == "restored locally"
    assert all(
        command[:3] != ["exe", "cache", "get-"] for command in harness.commands()
    )
    assert harness.metrics()["restored_archives"] == 1
    assert harness.metrics()["downloaded_archive_bytes"] == 0


def test_incomplete_offline_cache_fails_without_downloading(project: Path) -> None:
    harness = Harness(project)
    result = harness.run("--local-only")
    assert result.returncode == 3, result.stderr
    assert all(
        command[:3] != ["exe", "cache", "get-"] for command in harness.commands()
    )
    assert harness.metrics()["exit_code"] == 3


def test_corrupt_restore_is_refetched_and_checked(project: Path) -> None:
    harness = Harness(project)
    harness.cache.mkdir()
    (harness.cache / "0000000000000001.ltar").write_bytes(b"corrupt")
    result = harness.run()
    assert result.returncode == 0, result.stderr
    assert [phase["exit_code"] for phase in harness.metrics()["phases"]] == [0, 1, 0, 0]
    assert (project / ".lake/hydrated").exists()


@pytest.mark.parametrize(
    ("failure", "code"), [("FAIL_BOOTSTRAP", 6), ("FAIL_FETCH", 7), ("FAIL_UNPACK", 8)]
)
def test_failures_do_not_report_success(project: Path, failure: str, code: int) -> None:
    harness = Harness(project)
    result = harness.run(**{failure: str(code)})
    assert result.returncode == code, result.stderr
    assert harness.metrics()["exit_code"] == code
