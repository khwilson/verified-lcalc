"""Hold the build lock of the writable Lake dependency directories, then run a command.

`AGENTS.md` allows one Lake build owner per writable dependency directory at a time.
The lock enforces it. Its scope is the dependency directory, not the checkout: each
directory is resolved with `os.path.realpath`, so worktrees whose `.lake/packages` is
a symlink to one shared directory share one lock, and checkouts with their own
directories each have their own.

The lock is an exclusive `flock` on a file beside the resolved directory, for example
`.lake/packages.build-lock` next to `.lake/packages`. Every command run under the lock
inherits the locked descriptor, so the lock stays held until the last process that
could write the directory exits, even when the Python process that took it is killed
first. The kernel releases it then, so a dead holder never blocks anyone; the file
itself stays and is reused. The holder records its pid, command, start time and
checkout in a `.json` file beside the lock, which a waiting run prints.

A run that holds a lock names it, with its rank, pid and descriptor, in
`VERIFIED_LMFDB_BUILD_LOCK` for its children. A nested run (`lean check` starts
`lean style`) reuses an inherited lock when it still holds the descriptor, or when the
recorded holder is that live ancestor, instead of waiting for itself.

Locks are taken in one global order, package directories before Mathlib caches and
then by path, so two runs never wait on each other in a cycle. A nested run that
would need a lock ordered before one it already holds stops with an error instead.

Every Lake command started by this package goes through `run`, which takes the lock if
the caller does not hold it yet and applies the local CPU cap of
`verified_lmfdb.lean.cpu`: at most 2 Lean threads and `nice -n 10`. In CI (`CI` set)
the lock and the cap are skipped and commands run unchanged.
"""

import errno
import fcntl
import itertools
import json
import os
import shlex
import socket
import subprocess
import sys
import time
from collections.abc import Generator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Annotated, Any

import typer

from verified_lmfdb.lean import cpu
from verified_lmfdb.paths import checkout

LOCK_ENV = "VERIFIED_LMFDB_BUILD_LOCK"
"""The locks a running ancestor holds, as JSON: lock path to rank, pid and descriptor."""

BUSY = 75
"""Exit code when the lock is held elsewhere and the run does not wait (EX_TEMPFAIL)."""

NOTICE_SECONDS = 30.0
"""How often a waiting run repeats which process holds the lock."""

PACKAGES = 0
"""Rank of a Lake package directory lock: taken first."""

CACHE = 1
"""Rank of a Mathlib cache lock: taken after every package directory lock."""

NoWait = Annotated[
    bool,
    typer.Option(
        "--no-wait",
        help=f"exit with code {BUSY} instead of waiting when another run holds the lock",
    ),
]
Timeout = Annotated[
    float | None,
    typer.Option(
        help=f"stop waiting for the lock after this many seconds (exit code {BUSY})",
    ),
]


class LockBusy(Exception):
    """The lock is held by another process and the caller chose not to wait longer."""


class LockOrder(Exception):
    """A nested run needs a lock ordered before one it already holds."""


@dataclass(frozen=True, order=True)
class Lock:
    """One lock file, ordered by its place in the global acquisition order."""

    rank: int
    """`PACKAGES` or `CACHE`."""
    path: str
    """The lock file, beside the resolved directory it protects."""


@dataclass(frozen=True)
class Held:
    """A lock this process may rely on: taken here or inherited from an ancestor."""

    lock: Lock
    pid: int
    """The process that took the lock and recorded itself as its holder."""
    descriptor: int | None
    """The locked descriptor, open in this process, or `None` when the ancestor
    did not pass it down."""


def packages_dir(root: Path) -> Path:
    """The checkout's Lake package directory, as `lake-manifest.json` names it."""
    try:
        name = json.loads((root / "lake-manifest.json").read_text())["packagesDir"]
    except OSError, ValueError, KeyError:
        name = ".lake/packages"
    return root / name


def mathlib_cache_dir() -> Path:
    """The directory `lake exe cache` downloads to, chosen as Mathlib's Cache does."""
    if path := os.environ.get("MATHLIB_CACHE_DIR"):
        return Path(path)
    if path := os.environ.get("XDG_CACHE_HOME"):
        return Path(path) / "mathlib"
    return Path.home() / ".cache" / "mathlib"


def writes_mathlib_cache(command: Sequence[str]) -> bool:
    """Whether `command` runs Mathlib's `cache` executable, the cache's only writer.

    It looks for `exe cache` anywhere, so `xargs lake exe cache get` counts too.
    """
    return any(pair == ("exe", "cache") for pair in itertools.pairwise(command))


def lock_file(directory: Path) -> Path:
    """The lock of `directory`: a file beside its resolved path."""
    resolved = Path(os.path.realpath(directory))
    return resolved.with_name(f"{resolved.name}.build-lock")


def locks(root: Path, command: Sequence[str] = ()) -> list[Lock]:
    """The locks of the dependency directories that `command` run in `root` may write.

    Lake builds write `.lake/packages`; only `lake exe cache` also writes the Mathlib
    cache, which the documented setup shares between all checkouts on a machine.
    """
    found = [Lock(PACKAGES, str(lock_file(packages_dir(root))))]
    if writes_mathlib_cache(command):
        found.append(Lock(CACHE, str(lock_file(mathlib_cache_dir()))))
    return found


def holder_file(lock: str | Path) -> Path:
    """The holder record beside `lock`."""
    return Path(f"{lock}.json")


def read_holder(lock: str | Path) -> dict[str, Any] | None:
    """The holder record of `lock`, if it exists and parses."""
    try:
        holder = json.loads(holder_file(lock).read_text())
    except OSError, ValueError:
        return None
    return holder if isinstance(holder, dict) else None


def alive(pid: int) -> bool:
    """Whether a process with this pid exists."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def describe(lock: str | Path) -> str:
    """Name the lock and, as far as its record says, the process holding it."""
    holder = read_holder(lock)
    if holder is None:
        return f"{lock} is held by another process"
    pid = holder.get("pid")
    exited = (
        " (exited; a command it started still holds the lock)"
        if isinstance(pid, int) and not alive(pid)
        else ""
    )
    return (
        f"{lock} is held by pid {pid}{exited} on {holder.get('host')} "
        f"since {holder.get('started')}: {holder.get('command')} "
        f"(checkout {holder.get('checkout')})"
    )


def owns(descriptor: int, lock: str) -> bool:
    """Whether `descriptor` is open on `lock` and holds its lock in this process.

    Locking a descriptor whose open file already holds the lock succeeds at once;
    any other descriptor fails while the lock is held elsewhere.
    """
    try:
        opened, current = os.fstat(descriptor), os.stat(lock)
        if (opened.st_dev, opened.st_ino) != (current.st_dev, current.st_ino):
            return False
        fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        return False
    return True


def inherited() -> dict[str, Held]:
    """The locks named in `VERIFIED_LMFDB_BUILD_LOCK` that this process may rely on.

    A lock counts when this process still holds its descriptor, or when its recorded
    holder is the live ancestor the variable names. A stale or forged entry does not.
    """
    try:
        entries = json.loads(os.environ.get(LOCK_ENV, "{}"))
    except ValueError:
        return {}
    if not isinstance(entries, dict):
        return {}
    held: dict[str, Held] = {}
    for path, entry in entries.items():
        if not isinstance(entry, dict):
            continue
        rank, pid, descriptor = (entry.get(k) for k in ("rank", "pid", "fd"))
        if not isinstance(rank, int) or not isinstance(pid, int):
            continue
        lock = Lock(rank, path)
        if isinstance(descriptor, int) and owns(descriptor, path):
            held[path] = Held(lock, pid, descriptor)
        elif alive(pid) and (read_holder(path) or {}).get("pid") == pid:
            held[path] = Held(lock, pid, None)
    return held


def descriptors() -> tuple[int, ...]:
    """The locked descriptors that commands started by this process must inherit."""
    return tuple(
        held.descriptor for held in inherited().values() if held.descriptor is not None
    )


def acquire(lock: str, wait: bool, timeout: float | None) -> int:
    """Take the exclusive lock and return its descriptor, or raise `LockBusy`."""
    Path(lock).parent.mkdir(parents=True, exist_ok=True)
    descriptor = os.open(lock, os.O_RDWR | os.O_CREAT, 0o644)
    start = time.monotonic()
    notice = start
    while True:
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return descriptor
        except OSError as error:
            if error.errno not in (errno.EWOULDBLOCK, errno.EAGAIN, errno.EACCES):
                os.close(descriptor)
                raise
        now = time.monotonic()
        if not wait:
            os.close(descriptor)
            raise LockBusy(f"Build lock {describe(lock)}. Not waiting (--no-wait).")
        if timeout is not None and now - start >= timeout:
            os.close(descriptor)
            raise LockBusy(
                f"Build lock {describe(lock)}. Gave up after {timeout:g} seconds."
            )
        if now >= notice:
            print(
                f"Waiting for build lock {describe(lock)}. "
                f"Waited {now - start:.0f}s; pass --no-wait to refuse instead.",
                file=sys.stderr,
                flush=True,
            )
            notice = now + NOTICE_SECONDS
        time.sleep(0.1)


def record_holder(lock: str, root: Path, command: Sequence[str]) -> None:
    """Write the holder record of `lock` for this process, atomically."""
    holder = {
        "pid": os.getpid(),
        "host": socket.gethostname(),
        "command": shlex.join(command),
        "started": datetime.now(UTC).isoformat(timespec="seconds"),
        "checkout": str(root),
    }
    staging = Path(f"{holder_file(lock)}.{os.getpid()}.tmp")
    staging.write_text(json.dumps(holder) + "\n")
    os.replace(staging, holder_file(lock))


def encode(held: Mapping[str, Held]) -> str:
    """The `VERIFIED_LMFDB_BUILD_LOCK` value naming `held`."""
    return json.dumps(
        {
            path: {"rank": h.lock.rank, "pid": h.pid, "fd": h.descriptor}
            for path, h in held.items()
        }
    )


@contextmanager
def build_lock(
    root: Path,
    command: Sequence[str] = (),
    *,
    wait: bool = True,
    timeout: float | None = None,
) -> Generator[None]:
    """Hold the locks of the dependency directories `command` may write, outside CI.

    Locks already held by this process or a live ancestor are not taken again. New
    locks are taken in the global order and must come after every lock already held;
    otherwise this raises `LockOrder`. While held, the locks are named in
    `VERIFIED_LMFDB_BUILD_LOCK`, and their descriptors are inheritable so that `run`
    can pass them to the commands it starts.
    """
    if os.environ.get("CI"):
        yield
        return
    held = inherited()
    needed = sorted(lock for lock in locks(root, command) if lock.path not in held)
    if needed and held:
        last = max(h.lock for h in held.values())
        if needed[0] < last:
            raise LockOrder(
                f"This run holds the build lock {last.path} and would also need "
                f"{needed[0].path}, which every run takes first (package directories, "
                "then Mathlib caches). Run this command outside the current one, or "
                "start the outer run with a command that takes both locks."
            )
    taken: dict[str, Held] = {}
    previous = os.environ.get(LOCK_ENV)
    try:
        for lock in needed:
            descriptor = acquire(lock.path, wait, timeout)
            taken[lock.path] = Held(lock, os.getpid(), descriptor)
            os.set_inheritable(descriptor, True)
            record_holder(lock.path, root, command or sys.argv)
        if taken:
            os.environ[LOCK_ENV] = encode(held | taken)
        yield
    finally:
        if taken:
            if previous is None:
                os.environ.pop(LOCK_ENV, None)
            else:
                os.environ[LOCK_ENV] = previous
        for path, h in taken.items():
            # Remove the record, then close without unlocking: a command that is
            # still running keeps the inherited descriptor, and with it the lock.
            holder_file(path).unlink(missing_ok=True)
            if h.descriptor is not None:
                os.close(h.descriptor)


@contextmanager
def held_or_exit(
    root: Path,
    command: Sequence[str] = (),
    *,
    wait: bool = True,
    timeout: float | None = None,
) -> Generator[None]:
    """`build_lock`, reporting a busy lock on stderr and exiting with `BUSY`."""
    # Only acquiring raises these: a nested run reports its own and exits.
    try:
        with build_lock(root, command, wait=wait, timeout=timeout):
            yield
    except LockBusy as busy:
        print(busy, file=sys.stderr, flush=True)
        raise SystemExit(BUSY) from None
    except LockOrder as order:
        raise SystemExit(str(order)) from None


def capped(
    command: Sequence[str], env: Mapping[str, str] | None = None
) -> tuple[list[str], dict[str, str]]:
    """`command` and its environment (`env`, default this process's) under the local
    CPU cap, naming the locks this process holds; unchanged in CI.

    A smaller `LEAN_NUM_THREADS` in `env`, such as a replay's share, is kept.
    """
    environment = dict(os.environ if env is None else env)
    if os.environ.get("CI"):
        return list(command), environment
    budget = cpu.thread_budget()
    try:
        threads = min(int(environment.get("LEAN_NUM_THREADS", budget)), budget)
    except ValueError:
        threads = budget
    environment["LEAN_NUM_THREADS"] = str(max(1, threads))
    if LOCK_ENV in os.environ:
        environment[LOCK_ENV] = os.environ[LOCK_ENV]
    return cpu.niceness(list(command)), environment


def run(
    command: Sequence[str],
    *,
    root: Path | None = None,
    env: Mapping[str, str] | None = None,
    **options: Any,
) -> subprocess.CompletedProcess[Any]:
    """Run a Lake or Lean `command` holding the build lock, under the local CPU cap.

    The lock is taken unless this process already holds it, and the command inherits
    its descriptor. `options` go to `subprocess.run`. Every Lake invocation of this
    package goes through here.
    """
    with held_or_exit(root or checkout(), command):
        args, environment = capped(command, env)
        return subprocess.run(args, env=environment, pass_fds=descriptors(), **options)


def main(
    command: Annotated[
        list[str],
        typer.Argument(help="the command to run, usually `lake ...`, after `--`"),
    ],
    no_wait: NoWait = False,
    timeout: Timeout = None,
) -> None:
    """Run a command, usually Lake, while holding the build lock of this checkout.

    The lock covers the checkout's resolved `.lake/packages`, and also the Mathlib
    cache when the command runs `lake exe cache`. The command and everything it starts
    keep the lock until they exit. A run already holding the lock (for example `lean
    check`) may call this again without waiting for itself. Outside CI the command
    runs with at most 2 Lean threads (`LEAN_NUM_THREADS`) and under `nice -n 10`; in CI
    it runs unchanged and takes no lock. The exit code is the command's, or 75 when
    the lock is busy and `--no-wait` or `--timeout` applies.

    Example: `verified-lmfdb lean lock -- lake -f lakefile.certificates.lean build`.
    """
    root = checkout()
    with held_or_exit(root, command, wait=not no_wait, timeout=timeout):
        try:
            code = run(command, root=root, check=False).returncode
        except FileNotFoundError:
            raise SystemExit(f"command not found: {command[0]}") from None
    # A command ended by a signal reports it as the shell does.
    raise SystemExit(128 - code if code < 0 else code)
