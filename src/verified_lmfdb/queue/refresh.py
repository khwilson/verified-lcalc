"""Compute and preserve merge trees for pinned review inputs."""

import os
import subprocess
from collections.abc import Callable, Generator
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

AUTH = ("-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential")


@contextmanager
def _fetched_commits(remote: str, *commits: str) -> Generator[Callable[..., str]]:
    with TemporaryDirectory(prefix="verified-lmfdb-refresh-") as directory:
        cwd = Path(directory)

        def git(*args: str) -> str:
            return subprocess.run(
                ["git", *AUTH, *args],
                cwd=cwd,
                env={**os.environ, "GIT_TERMINAL_PROMPT": "0"},
                capture_output=True,
                text=True,
                check=True,
                timeout=60,
            ).stdout.strip()

        git("init", "--bare", "--quiet")
        git("fetch", "--quiet", "--no-tags", remote, *commits)
        yield git


def reviewed_merge_tree(remote: str, base: str, head: str) -> str | None:
    """Calculate the clean merge tree for the exact commits a reviewer saw."""
    try:
        with _fetched_commits(remote, base, head) as git:
            return git("merge-tree", "--write-tree", base, head).splitlines()[0]
    except subprocess.SubprocessError, OSError, IndexError:
        return None


def push_refresh(remote: str, branch: str, head: str, base: str, tree: str) -> None:
    """Make a fixed-parent merge and update the branch only at its expected head."""
    with _fetched_commits(remote, head, base) as git:
        ref = f"refs/heads/{branch}"
        git("check-ref-format", ref)
        if git("rev-parse", f"{head}^{{tree}}") != tree:
            raise ValueError("preview tree no longer identifies the reviewed head")
        commit = git(
            "-c",
            "user.name=verified-lmfdb queue",
            "-c",
            "user.email=verified-lmfdb-queue@users.noreply.github.com",
            "commit-tree",
            tree,
            "-p",
            head,
            "-p",
            base,
            "-m",
            "Refresh against the approved base without changing the tree",
        )
        # The new commit directly extends head. The lease requires that exact
        # old ref even if a concurrent branch rewind would permit a fast-forward.
        git("push", f"--force-with-lease={ref}:{head}", remote, f"{commit}:{ref}")
