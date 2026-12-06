"""The installed command works on the checkout that contains the current directory."""

from __future__ import annotations

import io
import os
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
# The console entry point that `uv sync` installs next to the interpreter.
COMMAND = Path(sys.executable).parent / "verified-lmfdb"
ROADMAP = "web/certificates/field-dependency-roadmap.json"
REPORTS = (
    "docs/roadmaps/lmfdb-field-contracts.json",
    "web/certificates/fixture-field-coverage.json",
    ROADMAP,
)


def run(
    *args: str, cwd: Path, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(COMMAND), *args],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def git(repo: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True)


def test_the_console_entry_point_is_installed() -> None:
    assert COMMAND.is_file(), COMMAND


@pytest.mark.skipif(
    not all((ROOT / path).is_file() for path in REPORTS),
    reason="generate compiled inputs with make test-certificate-reports",
)
def test_a_second_checkout_reads_and_writes_its_own_files(tmp_path: Path) -> None:
    archive = subprocess.run(
        ["git", "archive", "HEAD"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout
    other = tmp_path / "other"
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(other, filter="data")
    for path in REPORTS:
        shutil.copyfile(ROOT / path, other / path)
    here = (ROOT / ROADMAP).read_bytes()
    (other / ROADMAP).write_text("{}\n")

    stale = run("reports", "roadmap", cwd=other / "docs")
    assert stale.returncode == 2, stale.stdout + stale.stderr
    assert str(other / ROADMAP) in " ".join(stale.stderr.split())

    written = run("reports", "roadmap", "--write", cwd=other)
    assert written.returncode == 0, written.stderr
    assert (other / ROADMAP).read_text() != "{}\n"
    assert (ROOT / ROADMAP).read_bytes() == here
    assert run("reports", "roadmap", cwd=other).returncode == 0


def test_outside_a_checkout_a_command_stops_with_a_clear_error(tmp_path: Path) -> None:
    result = run("reports", "roadmap", cwd=tmp_path)
    assert result.returncode != 0
    assert "is not inside a verified-lmfdb checkout" in result.stderr
    assert run("reports", "roadmap", "--help", cwd=tmp_path).returncode == 0


FAKE_LAKE = """#!/bin/sh
printf '%s|%s\\n' "$PWD" "$*" >> "$LAKE_LOG"
"""


@pytest.mark.skipif(sys.platform == "win32", reason="uses a shell stand-in for Lake")
def test_the_style_gate_runs_at_the_root_from_a_nested_directory(
    tmp_path: Path,
) -> None:
    root = tmp_path / "checkout"
    for path in (
        "lakefile.toml",
        "lakefile.certificates.lean",
        "VerifiedLmfdb.lean",
        "tests/VerifiedLmfdbTests/Fixtures/LmfdbCI.lean",
        "tests/consumers/LmfdbCI.lean",
        "docs/README.md",
    ):
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text("-- placeholder\n")
    (root / ".lake").mkdir()
    git(root, "init", "-q")
    git(root, "config", "user.email", "test@example.invalid")
    git(root, "config", "user.name", "test")
    git(root, "add", ".")
    git(root, "commit", "-q", "-m", "base")
    (root / "VerifiedLmfdb").mkdir()
    (root / "VerifiedLmfdb/Changed.lean").write_text("theorem t : True := trivial\n")
    git(root, "add", ".")

    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    (bin_dir / "lake").write_text(FAKE_LAKE)
    (bin_dir / "lake").chmod(0o755)
    log = tmp_path / "lake.log"
    env = {
        **os.environ,
        "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
        "LAKE_LOG": str(log),
    }

    result = run("lean", "style", "--working-tree", "HEAD", cwd=root / "docs", env=env)
    assert result.returncode == 0, result.stderr
    calls = [line.split("|", 1) for line in log.read_text().splitlines()]
    assert {Path(cwd).resolve() for cwd, _ in calls} == {root.resolve()}
    commands = [args for _, args in calls]
    linted = [args.split()[3] for args in commands if args.split()[2:3] == ["lean"]]
    assert linted == [
        "VerifiedLmfdb/Changed.lean",
        "tests/VerifiedLmfdbTests/Fixtures/LmfdbCI.lean",
        "tests/consumers/LmfdbCI.lean",
    ]
    assert "build VerifiedLmfdb.Changed" in commands
    driver = commands[-1].split()[-1]
    assert Path(driver).parent.resolve() == (root / ".lake").resolve()
