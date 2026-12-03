"""The local CPU cap for Lean and Lake runs: a thread budget and lower priority.

Local runs default to 2 Lean threads and run under `nice -n 10`, so the machine stays
usable; CI sets its own budget and runs at normal priority.
"""

import os

NICENESS = 10
"""How much `niceness` lowers the priority of local runs."""


def jobs() -> int:
    """Number of replays to run at once. CI sets VERIFIED_LMFDB_JOBS; the default is 2."""
    return max(1, int(os.environ.get("VERIFIED_LMFDB_JOBS", "2")))


def thread_budget() -> int:
    """Total Lean threads for this run: LEAN_NUM_THREADS if set, else the job count."""
    return max(1, int(os.environ.get("LEAN_NUM_THREADS", str(jobs()))))


def environment(threads: int | None = None) -> dict[str, str]:
    """Give one Lean or Lake process `threads` threads, by default the whole budget."""
    return {**os.environ, "LEAN_NUM_THREADS": str(threads or thread_budget())}


def niceness(args: list[str]) -> list[str]:
    """Lower the priority of local runs so the machine stays usable. CI is unchanged.

    A process that already runs at `NICENESS` or lower priority, such as `lean style`
    started by `lean check`, is not lowered again.
    """
    if os.environ.get("CI") or os.getpriority(os.PRIO_PROCESS, 0) >= NICENESS:
        return args
    return ["nice", "-n", str(NICENESS), *args]
