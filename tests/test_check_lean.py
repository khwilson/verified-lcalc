"""Regression tests for the Lean check driver and its style gate."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import check_lean, rename_to_verified_lmfdb  # noqa: E402
from scripts.check_lean_style import changed_lean_files  # noqa: E402

# Record this child's thread allowance, then wait until the other child has
# recorded its own, so both are provably running at the same time.
STAND_IN = """
import os, sys, time
from pathlib import Path
here = Path(sys.argv[1])
(here / sys.argv[2]).write_text(os.environ["LEAN_NUM_THREADS"])
deadline = time.monotonic() + 30
while len(list(here.iterdir())) < 2:
    if time.monotonic() > deadline:
        sys.exit("the other replay never started")
    time.sleep(0.05)
"""


@pytest.mark.parametrize(
    ("jobs", "budget"),
    [("2", 2), ("4", 4)],
    ids=["local", "ci"],
)
def test_concurrent_replays_share_the_thread_budget(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, jobs: str, budget: int
) -> None:
    monkeypatch.setenv("VERIFIED_LMFDB_JOBS", jobs)
    monkeypatch.delenv("LEAN_NUM_THREADS", raising=False)
    check_lean.replay(
        [[sys.executable, "-c", STAND_IN, str(tmp_path), name] for name in "ab"]
    )
    threads = [int((tmp_path / name).read_text()) for name in "ab"]
    assert sum(threads) == budget
    assert all(count >= 1 for count in threads)


def test_explicit_thread_count_caps_concurrent_replays(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("VERIFIED_LMFDB_JOBS", "4")
    monkeypatch.setenv("LEAN_NUM_THREADS", "2")
    check_lean.replay(
        [[sys.executable, "-c", STAND_IN, str(tmp_path), name] for name in "ab"]
    )
    assert sum(int((tmp_path / name).read_text()) for name in "ab") == 2


def git(repo: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True)


def test_local_style_gate_sees_uncommitted_edits(tmp_path: Path) -> None:
    git(tmp_path, "init", "-q")
    git(tmp_path, "config", "user.email", "test@example.invalid")
    git(tmp_path, "config", "user.name", "test")
    source = tmp_path / "Edited.lean"
    source.write_text("/-- A documented example. -/\ntheorem t : True := trivial\n")
    (tmp_path / "Other.lean").write_text("theorem u : True := trivial\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-q", "-m", "base")
    source.write_text("/--bad docstring-/\ntheorem t : True := trivial\n")
    staged = tmp_path / "Staged.lean"
    staged.write_text("theorem v : True := trivial\n")
    git(tmp_path, "add", "Staged.lean")

    assert changed_lean_files("HEAD", working_tree=True, cwd=tmp_path) == {
        "Edited.lean",
        "Staged.lean",
    }
    # CI compares two commits, so uncommitted edits are not part of that range.
    assert changed_lean_files("HEAD", working_tree=False, cwd=tmp_path) == set()


def test_style_gate_skips_files_only_touched_by_the_rename(tmp_path: Path) -> None:
    git(tmp_path, "init", "-q")
    git(tmp_path, "config", "user.email", "test@example.invalid")
    git(tmp_path, "config", "user.name", "test")
    # Spell the names through the script, which would otherwise rewrite them here.
    (old_root, new_root), *_ = rename_to_verified_lmfdb.PATH_RENAMES
    old = tmp_path / old_root
    old.mkdir()
    for name in ("Moved", "Edited"):
        (old / f"{name}.lean").write_text(
            f"import {old_root}.Base\ntheorem {name.lower()} : True := trivial\n"
        )
    # A file outside the moved directory that only imports a renamed module.
    (tmp_path / "Consumer.lean").write_text(f"import {old_root}.Moved\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-q", "-m", "base")
    git(tmp_path, "mv", old_root, new_root)
    new = tmp_path / "VerifiedLmfdb"
    (new / "Moved.lean").write_text(
        "import VerifiedLmfdb.Base\ntheorem moved : True := trivial\n"
    )
    (new / "Edited.lean").write_text(
        "import VerifiedLmfdb.Base\ntheorem edited : 1 = 1 := rfl\n"
    )
    (tmp_path / "Consumer.lean").write_text("import VerifiedLmfdb.Moved\n")
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-q", "-m", "rename")

    expected = {"VerifiedLmfdb/Edited.lean"}
    assert changed_lean_files("HEAD~", working_tree=False, cwd=tmp_path) == expected
    assert changed_lean_files("HEAD~", working_tree=True, cwd=tmp_path) == expected
