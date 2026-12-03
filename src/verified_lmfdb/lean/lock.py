"""Hold the build lock of the writable Lake dependency directories, then run a command.

`AGENTS.md` allows one Lake build owner per writable dependency directory at a time.
The lock enforces it. Its scope is the dependency directory, not the checkout: each
directory is resolved with `os.path.realpath`, so worktrees whose `.lake/packages` is
a symlink to one shared directory share one lock, and checkouts with their own
directories each have their own.

The lock is an exclusive `flock` on a file beside the resolved directory, for example
`.lake/packages.build-lock` next to `.lake/packages`. The kernel releases it when the
holding process exits or is killed, so a dead holder never blocks anyone; the file
itself stays and is reused. The holder records its pid, command, start time and
checkout in a `.json` file beside the lock, which a waiting run prints.

A run that holds the lock names it in `VERIFIED_LMFDB_BUILD_LOCK` for its children. A
nested run (`lean check` starts `lean style`) finds its lock there, checks that the
recorded holder is that live process, and proceeds without taking the lock again.

Outside CI every command run under the lock also gets the local CPU cap of
`verified_lmfdb.lean.cpu`: `LEAN_NUM_THREADS` (default 2) and `nice -n 10`. In CI
(`CI` set) the lock and the cap are skipped and the command runs unchanged.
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
from collections.abc import Generator, Sequence
from contextlib import contextmanager
from datetime import UTC, datetime
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.lean import cpu
from verified_lmfdb.paths import checkout

LOCK_ENV = "VERIFIED_LMFDB_BUILD_LOCK"
"""Maps each lock file a running ancestor holds to that ancestor's pid, as JSON."""

BUSY = 75
"""Exit code when the lock is held elsewhere and the run does not wait (EX_TEMPFAIL)."""

NOTICE_SECONDS = 30.0
"""How often a waiting run repeats which process holds the lock."""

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


def directories(root: Path, command: Sequence[str] = ()) -> list[Path]:
    """The writable dependency directories that `command` run in `root` may write.

    Lake builds write `.lake/packages`; only `lake exe cache` also writes the Mathlib
    cache, which the documented setup shares between all checkouts on a machine.
    """
    found = [packages_dir(root)]
    if writes_mathlib_cache(command):
        found.append(mathlib_cache_dir())
    return found


def lock_file(directory: Path) -> Path:
    """The lock of `directory`: a file beside its resolved path."""
    resolved = Path(os.path.realpath(directory))
    return resolved.with_name(f"{resolved.name}.build-lock")


def holder_file(lock: Path) -> Path:
    return lock.with_name(f"{lock.name}.json")


def read_holder(lock: Path) -> dict[str, object] | None:
    try:
        holder = json.loads(holder_file(lock).read_text())
    except OSError, ValueError:
        return None
    return holder if isinstance(holder, dict) else None


def describe(lock: Path) -> str:
    holder = read_holder(lock)
    if holder is None:
        return f"{lock} is held by another process"
    return (
        f"{lock} is held by pid {holder.get('pid')} on {holder.get('host')} "
        f"since {holder.get('started')}: {holder.get('command')} "
        f"(checkout {holder.get('checkout')})"
    )


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def inherited() -> dict[str, int]:
    """Locks held by a live ancestor that recorded itself as their holder."""
    try:
        held = json.loads(os.environ.get(LOCK_ENV, "{}"))
    except ValueError:
        return {}
    if not isinstance(held, dict):
        return {}
    return {
        path: pid
        for path, pid in held.items()
        if isinstance(pid, int)
        and alive(pid)
        and (read_holder(Path(path)) or {}).get("pid") == pid
    }


def acquire(lock: Path, wait: bool, timeout: float | None) -> int:
    """Take the exclusive lock and return its descriptor, or raise `LockBusy`."""
    lock.parent.mkdir(parents=True, exist_ok=True)
    # `os.open` descriptors are not inherited, so only this process holds the lock.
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


def record_holder(lock: Path, root: Path, command: Sequence[str]) -> None:
    holder = {
        "pid": os.getpid(),
        "host": socket.gethostname(),
        "command": shlex.join(command),
        "started": datetime.now(UTC).isoformat(timespec="seconds"),
        "checkout": str(root),
    }
    staging = holder_file(lock).with_suffix(f".{os.getpid()}.tmp")
    staging.write_text(json.dumps(holder) + "\n")
    os.replace(staging, holder_file(lock))


@contextmanager
def build_lock(
    root: Path,
    command: Sequence[str] = (),
    *,
    wait: bool = True,
    timeout: float | None = None,
) -> Generator[None]:
    """Hold the locks of the dependency directories `command` may write, outside CI.

    Locks are taken in sorted order, so two runs never wait on each other in a cycle.
    Locks a live ancestor already holds are not taken again. While held they are
    named in `VERIFIED_LMFDB_BUILD_LOCK`, which child processes inherit.
    """
    if os.environ.get("CI"):
        yield
        return
    held = inherited()
    wanted = {lock_file(directory) for directory in directories(root, command)}
    needed = sorted(wanted - set(map(Path, held)))
    taken: list[tuple[Path, int]] = []
    previous = os.environ.get(LOCK_ENV)
    try:
        for lock in needed:
            taken.append((lock, acquire(lock, wait, timeout)))
            record_holder(lock, root, command or sys.argv)
        if taken:
            os.environ[LOCK_ENV] = json.dumps(
                held | {str(lock): os.getpid() for lock, _ in taken}
            )
        yield
    finally:
        if previous is None:
            os.environ.pop(LOCK_ENV, None)
        else:
            os.environ[LOCK_ENV] = previous
        for lock, descriptor in reversed(taken):
            # Remove the record while still holding the lock, so it is never a
            # later holder's record that disappears.
            holder_file(lock).unlink(missing_ok=True)
            fcntl.flock(descriptor, fcntl.LOCK_UN)
            os.close(descriptor)


@contextmanager
def held_or_exit(
    root: Path,
    command: Sequence[str] = (),
    *,
    wait: bool = True,
    timeout: float | None = None,
) -> Generator[None]:
    """`build_lock`, reporting a busy lock on stderr and exiting with `BUSY`."""
    # Only acquiring raises `LockBusy`: a nested run reports its own and exits.
    try:
        with build_lock(root, command, wait=wait, timeout=timeout):
            yield
    except LockBusy as busy:
        print(busy, file=sys.stderr, flush=True)
        raise SystemExit(BUSY) from None


def capped(command: Sequence[str]) -> tuple[list[str], dict[str, str]]:
    """`command` and its environment under the local CPU cap; unchanged in CI."""
    if os.environ.get("CI"):
        return list(command), dict(os.environ)
    return cpu.niceness(list(command)), cpu.environment()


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
    cache when the command runs `lake exe cache`. A run already holding the lock (for
    example `lean check`) may call this again without waiting for itself. Outside CI
    the command runs with `LEAN_NUM_THREADS` (default 2) and under `nice -n 10`; in CI
    it runs unchanged and takes no lock. The exit code is the command's, or 75 when
    the lock is busy and `--no-wait` or `--timeout` applies.

    Example: `verified-lmfdb lean lock -- lake -f lakefile.certificates.lean build`.
    """
    root = checkout()
    with held_or_exit(root, command, wait=not no_wait, timeout=timeout):
        args, environment = capped(command)
        try:
            code = subprocess.run(args, env=environment, check=False).returncode
        except FileNotFoundError:
            raise SystemExit(f"command not found: {command[0]}") from None
    # A command ended by a signal reports it as the shell does.
    raise SystemExit(128 - code if code < 0 else code)
