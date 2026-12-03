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
"""How long a harness may take to exit after SIGTERM before it gets SIGKILL."""

ENV_SET = ("LEAN_NUM_THREADS", "VERIFIED_LMFDB_JOBS", "VERIFIED_LMFDB_AGENT_RUN")
ENV_REMOVED = ("CI", lock.LOCK_ENV)


def now() -> str:
    return datetime.now(UTC).isoformat(timespec="seconds")


def run_dir(root: Path, role: str, number: int, harness: str) -> Path:
    """A fresh run directory name (not created) for one run."""
    stamp = datetime.now(UTC).strftime("%Y%m%dT%H%M%SZ")
    return root / RUNS / f"{stamp}-{role}-{number}-{harness}-{os.getpid()}"


def environment(run: Path) -> dict[str, str]:
    """The harness's environment: the caller's, under the local CPU cap.

    `CI` is removed so the build lock and the CPU cap apply to the Lake commands the
    harness runs, and so is an inherited `VERIFIED_LMFDB_BUILD_LOCK`, so that it never
    mistakes the runner for a lock holder.
    """
    env = {k: v for k, v in os.environ.items() if k not in ENV_REMOVED}
    env["LEAN_NUM_THREADS"] = str(cpu.thread_budget())
    env["VERIFIED_LMFDB_JOBS"] = str(cpu.jobs())
    env["VERIFIED_LMFDB_AGENT_RUN"] = str(run)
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
    grace: float = GRACE_SECONDS,
) -> Outcome:
    """Run `command` under `nice` in a session of its own, killing it at `timeout`.

    The whole process group gets SIGTERM at the limit, then SIGKILL after `grace`
    seconds. `record` is written to `result.json` with the outcome.
    """
    env = environment(run)
    argv = cpu.niceness(command.argv)
    (run / "command.json").write_text(
        json.dumps(
            {
                "argv": argv,
                "cwd": str(command.cwd),
                "stdin": str(command.stdin) if command.stdin else None,
                "env_set": {key: env[key] for key in ENV_SET},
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
                signal_group(process.pid, signal.SIGTERM)
                try:
                    code = process.wait(timeout=grace)
                except subprocess.TimeoutExpired:
                    signal_group(process.pid, signal.SIGKILL)
                    code = process.wait()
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


def signal_group(pid: int, number: signal.Signals) -> None:
    try:
        os.killpg(pid, number)
    except ProcessLookupError:
        pass


def write_result(run: Path, record: dict[str, object]) -> None:
    (run / "result.json").write_text(json.dumps(record, indent=2) + "\n")
