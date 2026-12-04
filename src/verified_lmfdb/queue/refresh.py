"""Push a history-only PR refresh with both parents fixed by the merge preview."""

import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

AUTH = ("-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential")


def push_refresh(remote: str, branch: str, head: str, base: str, tree: str) -> None:
    """Make a fixed-parent merge and update the branch only at its expected head."""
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

        ref = f"refs/heads/{branch}"
        git("check-ref-format", ref)
        git("init", "--bare", "--quiet")
        git("fetch", "--quiet", "--no-tags", remote, head, base)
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
