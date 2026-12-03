"""The local CPU cap for Lean and Lake runs: a thread budget and lower priority.

Local runs use at most `LOCAL_THREADS` Lean threads in total and run under
`nice -n 10`, so the machine stays usable. Larger `VERIFIED_LMFDB_JOBS` or
`LEAN_NUM_THREADS` values are lowered to that maximum. CI (`CI` set) keeps its own
settings and runs at normal priority.
"""

import os

LOCAL_THREADS = 2
"""The most Lean threads, and concurrent replays, a local run may use."""

NICENESS = 10
"""How much `niceness` lowers the priority of local runs."""


def local_cap(count: int) -> int:
    """`count`, lowered to `LOCAL_THREADS` outside CI, and at least 1."""
    return max(1, count if os.environ.get("CI") else min(count, LOCAL_THREADS))


def jobs() -> int:
    """Number of replays to run at once: VERIFIED_LMFDB_JOBS (CI sets 4), default 2.

    Outside CI it is at most `LOCAL_THREADS`.
    """
    return local_cap(int(os.environ.get("VERIFIED_LMFDB_JOBS", str(LOCAL_THREADS))))


def thread_budget() -> int:
    """Total Lean threads for this run: LEAN_NUM_THREADS if set, else the job count.

    Outside CI it is at most `LOCAL_THREADS`.
    """
    return local_cap(int(os.environ.get("LEAN_NUM_THREADS", str(jobs()))))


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
