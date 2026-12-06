"""Verify that history-only refreshes keep their pinned base and expected head."""

import subprocess
from pathlib import Path

import pytest

from verified_lmfdb.queue.refresh import push_refresh


def git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=repo, capture_output=True, text=True, check=True
    ).stdout.strip()


def test_refresh_preserves_tree_if_main_moves_and_rejects_a_changed_head(
    tmp_path: Path,
) -> None:
    source = tmp_path / "source"
    source.mkdir()
    git(source, "init", "--initial-branch=main")
    git(source, "config", "user.email", "queue@example.test")
    git(source, "config", "user.name", "Queue tests")
    git(source, "commit", "--allow-empty", "-m", "initial")
    initial = git(source, "rev-parse", "HEAD")
    git(source, "switch", "-c", "approved")
    (source / "reviewed").write_text("approved content")
    git(source, "add", "reviewed")
    git(source, "commit", "-m", "feature")
    head, tree = git(source, "rev-parse", "HEAD", "HEAD^{tree}").splitlines()

    git(source, "switch", "main")
    git(source, "commit", "--allow-empty", "-m", "reviewed base")
    base = git(source, "rev-parse", "HEAD")
    (source / "new").write_text("changed main while the update was starting")
    git(source, "add", "new")
    git(source, "commit", "-m", "new main")

    remote = tmp_path / "remote.git"
    git(tmp_path, "clone", "--bare", str(source), str(remote))
    push_refresh(str(remote), "approved", head, base, tree)
    oid = git(remote, "rev-parse", "approved")
    assert git(remote, "rev-list", "--parents", "-n", "1", oid).split() == [
        oid,
        head,
        base,
    ]
    assert git(remote, "rev-parse", f"{oid}^{{tree}}") == tree

    another_head = git(
        source, "commit-tree", tree, "-p", head, "-m", "concurrent commit"
    )
    git(remote, "fetch", str(source), another_head)
    for moved_head in (another_head, initial):
        git(remote, "update-ref", "refs/heads/approved", moved_head)
        with pytest.raises(subprocess.CalledProcessError, match="git"):
            push_refresh(str(remote), "approved", head, base, tree)
        assert git(remote, "rev-parse", "approved") == moved_head
