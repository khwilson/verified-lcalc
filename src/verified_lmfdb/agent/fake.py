"""A stand-in harness for tests of `verified-lmfdb agent`; it does no real work.

It reads the brief on stdin, prints its argument, working directory, thread budget
and brief, then sleeps for `VERIFIED_LMFDB_FAKE_AGENT_SECONDS` (default 0).

With `VERIFIED_LMFDB_FAKE_AGENT_PR_REPO=owner/name` it opens a pull request for the
current branch with `gh api -X POST repos/owner/name/pulls` when its second
argument is `worker`, as a worker would; the tests put a stand-in `gh` on `PATH`. With `VERIFIED_LMFDB_FAKE_AGENT_TOUCH=PATH` it
creates that file. It exits with `VERIFIED_LMFDB_FAKE_AGENT_EXIT` (default 0).
"""

import os
import subprocess
import sys
import time
from pathlib import Path


def main() -> int:
    brief = sys.stdin.read()
    number = sys.argv[1] if len(sys.argv) > 1 else "?"
    print(f"fake agent for #{number}")
    print(f"cwd: {os.getcwd()}")
    print(f"LEAN_NUM_THREADS: {os.environ.get('LEAN_NUM_THREADS')}")
    print(f"CI: {os.environ.get('CI')}")
    print("brief:")
    print(brief, flush=True)
    print("fake agent stderr", file=sys.stderr, flush=True)
    time.sleep(float(os.environ.get("VERIFIED_LMFDB_FAKE_AGENT_SECONDS", "0")))
    if touch := os.environ.get("VERIFIED_LMFDB_FAKE_AGENT_TOUCH"):
        Path(touch).touch()
    code = int(os.environ.get("VERIFIED_LMFDB_FAKE_AGENT_EXIT", "0"))
    repo = os.environ.get("VERIFIED_LMFDB_FAKE_AGENT_PR_REPO")
    if code == 0 and repo and sys.argv[2:3] == ["worker"]:
        branch = subprocess.run(
            ["git", "branch", "--show-current"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
        subprocess.run(
            [
                "gh",
                "api",
                "-X",
                "POST",
                f"repos/{repo}/pulls",
                "-f",
                f"head={branch}",
                "-f",
                f"title=Work on #{number}",
                "-f",
                f"body=Closes #{number}.",
            ],
            check=True,
            stdout=subprocess.DEVNULL,
        )
    return code


if __name__ == "__main__":
    raise SystemExit(main())
