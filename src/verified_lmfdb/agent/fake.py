"""A stand-in harness for tests of `verified-lmfdb agent`; it does no real work.

Its arguments are the issue or PR number and the role. It reads the brief on stdin,
prints its working directory, thread budget, credentials and brief, then sleeps for
`VERIFIED_LMFDB_FAKE_AGENT_SECONDS` (default 0). Then:

- As a worker it commits a file and writes the pull request request `pr.md` to its
  run directory (`VERIFIED_LMFDB_AGENT_RUN`), unless `VERIFIED_LMFDB_FAKE_AGENT_NO_PR`
  is set. As a reviewer it writes `review.md` there, unless
  `VERIFIED_LMFDB_FAKE_AGENT_NO_REVIEW` is set.
- With `VERIFIED_LMFDB_FAKE_AGENT_GH_REPO=owner/name` it tries to read the issue with
  `gh api`, to show what GitHub authority it has; the tests put a stand-in `gh` on
  `PATH`.
- With `VERIFIED_LMFDB_FAKE_AGENT_CHILD=PATH` it starts a child that ignores SIGTERM,
  writes its pid to PATH and sleeps for a minute.
- With `VERIFIED_LMFDB_FAKE_AGENT_TOUCH=PATH` it creates that file.

It exits with `VERIFIED_LMFDB_FAKE_AGENT_EXIT` (default 0).
"""

import os
import subprocess
import sys
import time
from pathlib import Path

CHILD = (
    "import os, signal, sys, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); "
    "open(sys.argv[1], 'w').write(str(os.getpid())); time.sleep(60)"
)


def main() -> int:
    brief = sys.stdin.read()
    number = sys.argv[1] if len(sys.argv) > 1 else "?"
    role = sys.argv[2] if len(sys.argv) > 2 else "worker"
    env = os.environ.get
    print(f"fake agent for #{number}")
    print(f"cwd: {os.getcwd()}")
    print(f"LEAN_NUM_THREADS: {env('LEAN_NUM_THREADS')}")
    print(f"CI: {env('CI')}")
    for name in ("GH_TOKEN", "GITHUB_TOKEN", "SSH_AUTH_SOCK"):
        print(f"{name}: {'present' if env(name) else 'absent'}")
    print(f"GH_CONFIG_DIR: {env('GH_CONFIG_DIR')}")
    print("brief:")
    print(brief, flush=True)
    print("fake agent stderr", file=sys.stderr, flush=True)
    if pidfile := env("VERIFIED_LMFDB_FAKE_AGENT_CHILD"):
        subprocess.Popen([sys.executable, "-c", CHILD, pidfile])
        while not Path(pidfile).exists():
            time.sleep(0.02)
    if repo := env("VERIFIED_LMFDB_FAKE_AGENT_GH_REPO"):
        done = subprocess.run(
            ["gh", "api", f"repos/{repo}/issues/{number}?from=fake-agent"],
            capture_output=True,
            text=True,
            check=False,
        )
        print(f"gh as the agent: exit {done.returncode}", flush=True)
    time.sleep(float(env("VERIFIED_LMFDB_FAKE_AGENT_SECONDS", "0")))
    if touch := env("VERIFIED_LMFDB_FAKE_AGENT_TOUCH"):
        Path(touch).touch()
    code = int(env("VERIFIED_LMFDB_FAKE_AGENT_EXIT", "0"))
    run = Path(env("VERIFIED_LMFDB_AGENT_RUN", "."))
    if code == 0 and role == "worker" and not env("VERIFIED_LMFDB_FAKE_AGENT_NO_PR"):
        Path(f"fake-{number}.txt").write_text(f"work on #{number}\n")
        subprocess.run(["git", "add", f"fake-{number}.txt"], check=True)
        subprocess.run(["git", "commit", "-q", "-m", f"Work on #{number}"], check=True)
        (run / "pr.md").write_text(f"Fake work on #{number}\n\nCloses #{number}.\n")
    if (
        code == 0
        and role == "reviewer"
        and not env("VERIFIED_LMFDB_FAKE_AGENT_NO_REVIEW")
    ):
        (run / "review.md").write_text("Verdict: Approve\n\nFake findings: none.\n")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
