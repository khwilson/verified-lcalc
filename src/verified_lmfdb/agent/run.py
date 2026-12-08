"""Run one harness command with a time limit, the local CPU cap, and per-run logs.

Each run has a directory under `.agent-runs/` in the checkout (ignored by Git):
`brief.md` (what the harness got on stdin), `command.json` (argv, working directory
and the environment the runner set), `stdout.log`, `stderr.log`, and `result.json`
(exit code, whether the time limit killed it, start and end times, and what the
runner did on GitHub).
"""

import json
import os
import shutil
import signal
import subprocess
import time
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path

from verified_lmfdb.agent.harness import Command
from verified_lmfdb.lean import cpu, lock

RUNS = ".agent-runs"
"""The directory of the checkout that holds the run logs; `.gitignore` lists it."""

# Exit codes of `verified-lmfdb agent worker` and `agent review`.
OK = 0
"""The harness ran and exited with 0."""
HARNESS_FAILED = 1
"""The harness exited with a nonzero code (recorded in `result.json`)."""
USAGE = 2
"""Bad options, or the issue names no branch, or Git refused the worktree."""
REFUSED = 3
"""The issue is closed, blocked or waits on the maintainer, or the head is reviewed."""
CLAIM_LOST = 4
"""Another claim is active; the worker deleted its own claim comment."""
TIMED_OUT = 124
"""The time limit ran out and the runner killed the harness, as `timeout(1)` does."""
NOT_FOUND = 127
"""The harness executable is not on `PATH`."""

GRACE_SECONDS = 10.0
"""How long a harness's process group may take to exit after SIGTERM before SIGKILL.

`VERIFIED_LMFDB_AGENT_KILL_GRACE` overrides it (the tests use a short grace).
"""

CREDENTIALS = (
    "GH_TOKEN",
    "GITHUB_TOKEN",
    "GH_ENTERPRISE_TOKEN",
    "GITHUB_ENTERPRISE_TOKEN",
    "GH_HOST",
    "SSH_AUTH_SOCK",
    "GIT_ASKPASS",
    "SSH_ASKPASS",
)
"""Variables that would hand the caller's GitHub or Git authority to the harness."""

ENV_SET = (
    "LEAN_NUM_THREADS",
    "VERIFIED_LMFDB_JOBS",
    "VERIFIED_LMFDB_AGENT_RUN",
    "GH_CONFIG_DIR",
    "GIT_TERMINAL_PROMPT",
    "GIT_CONFIG_COUNT",
    "GIT_CONFIG_KEY_0",
    "GIT_CONFIG_VALUE_0",
)
ENV_REMOVED = ("CI", lock.LOCK_ENV, *CREDENTIALS)


def now() -> str:
    return datetime.now(UTC).isoformat(timespec="seconds")


def run_dir(root: Path, role: str, number: int, harness: str) -> Path:
    """A fresh run directory name (not created) for one run."""
    stamp = datetime.now(UTC).strftime("%Y%m%dT%H%M%SZ")
    return root / RUNS / f"{stamp}-{role}-{number}-{harness}-{os.getpid()}"


def gh_config(run: Path) -> Path:
    """The harness's own, empty `gh` configuration directory."""
    return run / "gh-config"


def environment(run: Path, token: str | None = None) -> dict[str, str]:
    """The harness's environment: the caller's, under the local CPU cap, without the
    caller's GitHub and Git credentials.

    `CI` is removed so the build lock and the CPU cap apply to the Lake commands the
    harness runs, and so is an inherited `VERIFIED_LMFDB_BUILD_LOCK`, so that it never
    mistakes the runner for a lock holder.

    The caller's tokens, SSH agent and askpass helpers are removed. `GH_CONFIG_DIR`
    points at an empty directory of the run, so `gh` finds no login (`gh` reads its
    keychain entry only for a host its configuration names). Git's credential
    helpers are reset through `GIT_CONFIG_COUNT`, and Git may not prompt, so a push
    cannot reach the keychain either. The selected `token` becomes the
    harness's `GH_TOKEN`; without it the harness has no GitHub login at all.
    """
    env = {
        k: v
        for k, v in os.environ.items()
        if k not in ENV_REMOVED and not k.startswith("GIT_CONFIG_")
    }
    env["LEAN_NUM_THREADS"] = str(cpu.thread_budget())
    env["VERIFIED_LMFDB_JOBS"] = str(cpu.jobs())
    env["VERIFIED_LMFDB_AGENT_RUN"] = str(run)
    env["GH_CONFIG_DIR"] = str(gh_config(run))
    env["GIT_TERMINAL_PROMPT"] = "0"
    # An empty value clears the credential helpers set in any Git config file.
    env["GIT_CONFIG_COUNT"] = "1"
    env["GIT_CONFIG_KEY_0"] = "credential.helper"
    env["GIT_CONFIG_VALUE_0"] = ""
    if token is not None:
        env["GH_TOKEN"] = token
    return env


def available(command: Command) -> bool:
    return shutil.which(command.argv[0]) is not None


@dataclass
class Outcome:
    code: int
    timed_out: bool
    harness_code: int | None


def execute(
    command: Command,
    run: Path,
    timeout: float,
    record: dict[str, object],
    token: str | None = None,
    grace: float | None = None,
) -> Outcome:
    """Run `command` under `nice` in a session of its own, killing it at `timeout`.

    The whole process group gets SIGTERM at the limit, then SIGKILL after `grace`
    seconds. `record` is written to `result.json` with the outcome.
    """
    if grace is None:
        grace = float(os.environ.get("VERIFIED_LMFDB_AGENT_KILL_GRACE", GRACE_SECONDS))
    env = environment(run, token)
    gh_config(run).mkdir(parents=True, exist_ok=True)
    argv = cpu.niceness(command.argv)
    (run / "command.json").write_text(
        json.dumps(
            {
                "argv": argv,
                "cwd": str(command.cwd),
                "stdin": str(command.stdin) if command.stdin else None,
                "env_set": {key: env[key] for key in ENV_SET},
                # Never the token itself.
                "token": "GH_TOKEN supplied by the runner"
                if token is not None
                else None,
                "env_removed": list(ENV_REMOVED),
                "timeout_seconds": timeout,
            },
            indent=2,
        )
        + "\n"
    )
    record["started"] = now()
    timed_out = False
    with (
        open(run / "stdout.log", "wb") as stdout,
        open(run / "stderr.log", "wb") as stderr,
        open(command.stdin or os.devnull, "rb") as stdin,
    ):
        try:
            process = subprocess.Popen(
                argv,
                cwd=command.cwd,
                env=env,
                stdin=stdin,
                stdout=stdout,
                stderr=stderr,
                start_new_session=True,
            )
        except FileNotFoundError:
            code: int | None = None
            outcome = Outcome(NOT_FOUND, False, None)
        else:
            try:
                code = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                code = stop_group(process, grace)
            if timed_out:
                outcome = Outcome(TIMED_OUT, True, code)
            else:
                outcome = Outcome(OK if code == 0 else HARNESS_FAILED, False, code)
    record |= {
        "ended": now(),
        "exit_code": outcome.code,
        "harness_exit_code": outcome.harness_code,
        "timed_out": outcome.timed_out,
    }
    write_result(run, record)
    return outcome


def group_alive(pgid: int) -> bool:
    """Whether any process of the group `pgid` is still running."""
    try:
        os.killpg(pgid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def stop_group(process: subprocess.Popen[bytes], grace: float) -> int:
    """SIGTERM the harness's whole process group, then SIGKILL what is left.

    The group is watched until it is empty or `grace` seconds have passed, not only
    its leader: a leader that exits on SIGTERM can leave a child that ignores it,
    which then gets SIGKILL at the end of the grace period.
    """
    pgid = process.pid
    signal_group(pgid, signal.SIGTERM)
    deadline = time.monotonic() + grace
    while time.monotonic() < deadline:
        process.poll()
        if not group_alive(pgid):
            break
        time.sleep(0.05)
    if group_alive(pgid):
        signal_group(pgid, signal.SIGKILL)
    return process.wait()


def signal_group(pid: int, number: signal.Signals) -> None:
    try:
        os.killpg(pid, number)
    except ProcessLookupError:
        pass


def write_result(run: Path, record: dict[str, object]) -> None:
    (run / "result.json").write_text(json.dumps(record, indent=2) + "\n")
