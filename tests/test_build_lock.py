"""The build lock serializes Lake runs that share a writable dependency directory.

Each test runs `verified-lmfdb lean lock` in real subprocesses from stand-in
checkouts, with a stand-in `lake` first on `PATH` that records when it ran.
"""

from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time
from collections.abc import Iterator
from pathlib import Path

import pytest

from verified_lmfdb.lean import lock, style
from verified_lmfdb.paths import MARKERS

# Records its start, its thread budget and priority, sleeps for LAKE_SECONDS, then
# records its end. Each record is one JSON line in LAKE_LOG.
STAND_IN = f"""#!{sys.executable}
import json, os, sys, time
def note(event):
    with open(os.environ["LAKE_LOG"], "a") as log:
        log.write(json.dumps({{
            "event": event, "name": os.environ["LAKE_NAME"], "time": time.time(),
            "threads": os.environ.get("LEAN_NUM_THREADS"),
            "priority": os.getpriority(os.PRIO_PROCESS, 0), "args": sys.argv[1:],
        }}) + "\\n")
note("start")
time.sleep(float(os.environ.get("LAKE_SECONDS", "0")))
note("end")
"""


@pytest.fixture
def bin_dir(tmp_path: Path) -> Path:
    directory = tmp_path / "bin"
    directory.mkdir()
    lake = directory / "lake"
    lake.write_text(STAND_IN)
    lake.chmod(0o755)
    return directory


def make_checkout(path: Path, packages: Path | None = None) -> Path:
    """A directory that `verified-lmfdb` accepts as a checkout.

    With `packages`, its `.lake/packages` is a symlink to that directory.
    """
    path.mkdir(parents=True)
    for marker in MARKERS:
        (path / marker).write_text("")
    (path / "lake-manifest.json").write_text(
        json.dumps({"packagesDir": ".lake/packages"})
    )
    (path / ".lake").mkdir()
    if packages is None:
        (path / ".lake" / "packages").mkdir()
    else:
        (path / ".lake" / "packages").symlink_to(packages)
    return path


def git_commit(root: Path) -> None:
    """Make `root` a Git repository with everything in one commit."""
    for args in (["init", "-q"], ["add", "."]):
        subprocess.run(["git", *args], cwd=root, check=True)
    subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid"]
        + ["commit", "-q", "-m", "base"],
        cwd=root,
        check=True,
    )


class Runs:
    """Starts `lean lock` runs and records the stand-in `lake` events."""

    def __init__(self, tmp_path: Path, bin_dir: Path) -> None:
        self.log = tmp_path / "lake.jsonl"
        self.environment = {
            key: value
            for key, value in os.environ.items()
            if key not in ("CI", "LEAN_NUM_THREADS", lock.LOCK_ENV)
        }
        self.environment |= {
            "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            "LAKE_LOG": str(self.log),
            "MATHLIB_CACHE_DIR": str(tmp_path / "mathlib-cache"),
        }
        self.started: list[subprocess.Popen[str]] = []

    def start(
        self,
        cwd: Path,
        name: str,
        *args: str,
        seconds: float = 0,
        command: tuple[str, ...] = ("lake", "build"),
        environment: dict[str, str] | None = None,
    ) -> subprocess.Popen[str]:
        """Start `lean lock ARGS -- COMMAND`."""
        return self.cli(
            cwd,
            name,
            ["lean", "lock", *args, "--", *command],
            seconds=seconds,
            environment=environment,
        )

    def cli(
        self,
        cwd: Path,
        name: str,
        args: list[str],
        seconds: float = 0,
        environment: dict[str, str] | None = None,
    ) -> subprocess.Popen[str]:
        """Start `verified-lmfdb ARGS`; its stand-in `lake` runs record `name`."""
        process = subprocess.Popen(
            [sys.executable, "-m", "verified_lmfdb", *args],
            cwd=cwd,
            env=self.environment
            | {"LAKE_NAME": name, "LAKE_SECONDS": str(seconds)}
            | (environment or {}),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            # A group of its own, so a test can kill the run with its `lake`.
            start_new_session=True,
        )
        self.started.append(process)
        return process

    def run(
        self,
        cwd: Path,
        name: str,
        *args: str,
        command: tuple[str, ...] = ("lake", "build"),
        environment: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        process = self.start(cwd, name, *args, command=command, environment=environment)
        stdout, stderr = process.communicate(timeout=60)
        return subprocess.CompletedProcess(
            process.args, process.returncode, stdout, stderr
        )

    def events(self) -> list[dict[str, object]]:
        if not self.log.exists():
            return []
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def wait_for_start(self, name: str) -> None:
        deadline = time.monotonic() + 30
        while not any(
            e["event"] == "start" and e["name"] == name for e in self.events()
        ):
            assert time.monotonic() < deadline, f"{name} never started"
            time.sleep(0.05)

    def interval(self, name: str) -> tuple[float, float]:
        """When the first `lake` run of `name` started and the last one ended."""
        mine = [e for e in self.events() if e["name"] == name]
        starts = [float(str(e["time"])) for e in mine if e["event"] == "start"]
        ends = [float(str(e["time"])) for e in mine if e["event"] == "end"]
        return min(starts), max(ends)

    def stop(self) -> None:
        """Kill every started run's process group, orphaned `lake` runs included."""
        for process in self.started:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError, PermissionError:
                pass
            process.wait()


def local_priority() -> int:
    """The priority of a local run started from this test: `nice -n 10` at most once."""
    base = os.getpriority(os.PRIO_PROCESS, 0)
    return base if base >= 10 else min(base + 10, 19)


@pytest.fixture
def runs(tmp_path: Path, bin_dir: Path) -> Iterator[Runs]:
    started = Runs(tmp_path, bin_dir)
    yield started
    started.stop()


def test_concurrent_runs_serialize(tmp_path: Path, runs: Runs) -> None:
    root = make_checkout(tmp_path / "a")
    first = runs.start(root, "first", seconds=1.5)
    runs.wait_for_start("first")
    second = runs.run(root, "second")
    assert first.wait(timeout=60) == 0
    assert second.returncode == 0, second.stderr
    assert runs.interval("first")[1] <= runs.interval("second")[0]
    # The waiting run says who holds the lock.
    assert "Waiting for build lock" in second.stderr
    assert f"pid {first.pid}" in second.stderr
    assert "lake build" in second.stderr
    assert str(root) in second.stderr


def test_no_wait_and_timeout_refuse_while_another_run_holds_the_lock(
    tmp_path: Path, runs: Runs
) -> None:
    root = make_checkout(tmp_path / "a")
    holder = runs.start(root, "holder", seconds=30)
    runs.wait_for_start("holder")
    refused = runs.run(root, "refused", "--no-wait")
    assert refused.returncode == lock.BUSY
    assert "Not waiting (--no-wait)" in refused.stderr
    assert f"pid {holder.pid}" in refused.stderr
    timed_out = runs.run(root, "timed-out", "--timeout", "0.5")
    assert timed_out.returncode == lock.BUSY
    assert "Gave up after 0.5 seconds" in timed_out.stderr
    assert {e["name"] for e in runs.events()} == {"holder"}


def test_a_killed_holder_frees_the_lock(tmp_path: Path, runs: Runs) -> None:
    root = make_checkout(tmp_path / "a")
    holder = runs.start(root, "holder", seconds=60)
    runs.wait_for_start("holder")
    os.killpg(holder.pid, signal.SIGKILL)
    holder.wait(timeout=10)
    after = runs.run(root, "after", "--no-wait")
    assert after.returncode == 0, after.stderr


def test_a_nested_run_reuses_the_lock_of_its_parent(tmp_path: Path, runs: Runs) -> None:
    root = make_checkout(tmp_path / "a")
    nested = (sys.executable, "-m", "verified_lmfdb", "lean", "lock", "--no-wait")
    done = runs.run(root, "nested", "--no-wait", command=(*nested, "lake", "build"))
    assert done.returncode == 0, done.stderr
    [start] = [e for e in runs.events() if e["event"] == "start"]
    # The nested run neither lowered the priority again nor changed the budget.
    assert start["threads"] == "2"
    assert start["priority"] == local_priority()


def test_a_forged_lock_variable_does_not_bypass_the_lock(
    tmp_path: Path, runs: Runs
) -> None:
    root = make_checkout(tmp_path / "a")
    runs.start(root, "holder", seconds=30)
    runs.wait_for_start("holder")
    forged = json.dumps({str(lock.lock_file(root / ".lake/packages")): os.getpid()})
    refused = runs.run(root, "forged", "--no-wait", environment={lock.LOCK_ENV: forged})
    assert refused.returncode == lock.BUSY


def test_checkouts_sharing_packages_by_symlink_share_the_lock(
    tmp_path: Path, runs: Runs
) -> None:
    first = make_checkout(tmp_path / "a")
    linked = make_checkout(tmp_path / "b", packages=first / ".lake" / "packages")
    independent = make_checkout(tmp_path / "c")
    runs.start(first, "holder", seconds=30)
    runs.wait_for_start("holder")
    assert runs.run(linked, "linked", "--no-wait").returncode == lock.BUSY
    alone = runs.run(independent, "independent", "--no-wait")
    assert alone.returncode == 0, alone.stderr


def test_mathlib_cache_downloads_share_the_cache_lock(
    tmp_path: Path, runs: Runs
) -> None:
    first = make_checkout(tmp_path / "a")
    second = make_checkout(tmp_path / "b")
    cache = ("lake", "exe", "cache", "get")
    runs.start(first, "holder", seconds=30, command=cache)
    runs.wait_for_start("holder")
    # A build of the other checkout does not write the Mathlib cache.
    assert runs.run(second, "build", "--no-wait").returncode == 0
    busy = runs.run(second, "cache", "--no-wait", command=cache)
    assert busy.returncode == lock.BUSY
    assert "mathlib-cache.build-lock" in busy.stderr


def test_ci_takes_no_lock_and_runs_lake_unchanged(tmp_path: Path, runs: Runs) -> None:
    root = make_checkout(tmp_path / "a")
    runs.start(root, "holder", seconds=30)
    runs.wait_for_start("holder")
    done = runs.run(root, "ci", "--no-wait", environment={"CI": "true"})
    assert done.returncode == 0, done.stderr
    [start] = [e for e in runs.events() if e["name"] == "ci" and e["event"] == "start"]
    assert start["threads"] is None
    assert start["priority"] == os.getpriority(os.PRIO_PROCESS, 0)


def test_the_command_exit_code_passes_through(tmp_path: Path, runs: Runs) -> None:
    root = make_checkout(tmp_path / "a")
    failed = runs.run(
        root, "fails", command=(sys.executable, "-c", "raise SystemExit(3)")
    )
    assert failed.returncode == 3
    # The lock and its holder record are released afterwards.
    lock_path = lock.lock_file(root / ".lake" / "packages")
    assert lock_path.exists()
    assert not lock.holder_file(lock_path).exists()


def test_lean_check_holds_the_lock_its_style_check_reuses(
    tmp_path: Path, runs: Runs
) -> None:
    root = make_checkout(tmp_path / "a")
    for source in style.MATRIX_SOURCES:
        (root / source).parent.mkdir(parents=True, exist_ok=True)
        (root / source).write_text("theorem t : True := trivial\n")
    git_commit(root)
    check = ("lean", "check", "--skip-build", "--style-base", "HEAD", "--no-wait")
    done = subprocess.run(
        [sys.executable, "-m", "verified_lmfdb", *check],
        cwd=root,
        env=runs.environment | {"LAKE_NAME": "check"},
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert done.returncode == 0, done.stderr
    starts = [e for e in runs.events() if e["event"] == "start"]
    # The style check lints each matrix source and runs the text linter, then
    # `lean check` runs `lake test` and the three required fresh replays.
    expected_replays = {
        "tests/VerifiedLmfdbTests/Fixtures/Cubic.lean",
        "tests/consumers/WitnessLayout.lean",
        "tests/consumers/CertificateSourceBoundary.lean",
    }
    actual_replays: set[str] = set()
    for event in starts:
        args = event["args"]
        assert isinstance(args, list)
        if args[:2] == ["env", "lean"]:
            actual_replays.add(str(args[2]))
    assert actual_replays == expected_replays
    assert len(starts) == len(style.MATRIX_SOURCES) + 1 + 1 + len(expected_replays)
    # At most two replays run concurrently, sharing the budget of 2 threads.
    assert all(int(str(e["threads"])) <= 2 for e in starts)
    assert all(e["priority"] == local_priority() for e in starts)

    # Another run waits for `lean check` too.
    runs.start(root, "holder", seconds=30)
    runs.wait_for_start("holder")
    refused = subprocess.run(
        [sys.executable, "-m", "verified_lmfdb", *check],
        cwd=root,
        env=runs.environment | {"LAKE_NAME": "refused"},
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert refused.returncode == lock.BUSY


def test_killing_only_the_wrapper_keeps_the_lock_until_its_command_exits(
    tmp_path: Path, runs: Runs
) -> None:
    root = make_checkout(tmp_path / "a")
    wrapper = runs.start(root, "orphan", seconds=3)
    runs.wait_for_start("orphan")
    # Only the Python process that took the lock; its `lake` keeps running.
    os.kill(wrapper.pid, signal.SIGKILL)
    wrapper.wait(timeout=10)
    refused = runs.run(root, "refused", "--no-wait")
    assert refused.returncode == lock.BUSY
    assert f"pid {wrapper.pid} (exited; a command it started" in refused.stderr
    after = runs.run(root, "after")
    assert after.returncode == 0, after.stderr
    assert runs.interval("orphan")[1] <= runs.interval("after")[0]


def test_a_nested_cache_fetch_and_a_competing_one_both_finish(
    tmp_path: Path, runs: Runs
) -> None:
    root = make_checkout(tmp_path / "a")
    # Path order puts this cache before the checkout `a`, which sorting locks by path
    # alone took first, deadlocking against the nested fetch below.
    cache = {"MATHLIB_CACHE_DIR": str(tmp_path / "0-cache")}
    fetch = ("lake", "exe", "cache", "get")
    nested = [sys.executable, "-m", "verified_lmfdb", "lean", "lock", "--", *fetch]
    # The outer run holds only the package lock, then extends it with the cache lock.
    outer = runs.start(
        root,
        "outer",
        command=(
            sys.executable,
            "-c",
            f"import subprocess, sys, time; time.sleep(1.5); "
            f"sys.exit(subprocess.call({nested!r}))",
        ),
        environment=cache,
    )
    time.sleep(0.5)
    competitor = runs.start(root, "competitor", command=fetch, environment=cache)
    assert outer.wait(timeout=30) == 0
    assert competitor.wait(timeout=30) == 0
    assert {e["name"] for e in runs.events()} == {"outer", "competitor"}


def test_a_nested_run_refuses_a_lock_ordered_before_one_it_holds(
    tmp_path: Path, runs: Runs
) -> None:
    first = make_checkout(tmp_path / "a")
    second = make_checkout(tmp_path / "b")
    nested = [sys.executable, "-m", "verified_lmfdb", "lean", "lock", "--no-wait"]
    # The trailing `exe cache` makes the outer run take the cache lock as well.
    outer = runs.run(
        first,
        "outer",
        command=(
            sys.executable,
            "-c",
            "import subprocess, sys; sys.exit(subprocess.call(sys.argv[1:-2], "
            f"cwd={str(second)!r}))",
            *nested,
            "--",
            "lake",
            "build",
            "exe",
            "cache",
        ),
    )
    assert outer.returncode == 1
    assert "which every run takes first" in outer.stderr
    assert runs.events() == []


@pytest.mark.parametrize(
    "variable", ["LEAN_NUM_THREADS", "VERIFIED_LMFDB_JOBS"], ids=str.lower
)
def test_local_runs_use_at_most_two_threads(
    tmp_path: Path, runs: Runs, variable: str
) -> None:
    root = make_checkout(tmp_path / "a")
    done = runs.run(root, "wide", environment={variable: "8"})
    assert done.returncode == 0, done.stderr
    [start] = [e for e in runs.events() if e["event"] == "start"]
    assert start["threads"] == "2"


def projection(tmp_path: Path) -> Path:
    """A projected LMFDB record that `produce ec-witness` hands to Lean."""
    output = tmp_path / "projection.json"
    capture = Path(__file__).parent / "fixtures/lmfdb/112.a2-native.json"
    subprocess.run(
        [sys.executable, "-m", "verified_lmfdb", "lmfdb", "replay", str(capture)]
        + ["--output", str(output)],
        cwd=Path(__file__).parent.parent,
        check=True,
        capture_output=True,
    )
    return output


ENTRY_POINTS = {
    "bench certify-ec": lambda tmp: [
        "bench",
        "certify-ec",
        "--output",
        str(tmp / "b.json"),
    ],
    "reports contracts": lambda tmp: ["reports", "contracts"],
    "reports fixture-coverage": lambda tmp: ["reports", "fixture-coverage"],
    "produce ec-witness": lambda tmp: [
        "produce",
        "ec-witness",
        str(projection(tmp)),
        "--output",
        str(tmp / "w.json"),
    ],
    "lean style": lambda tmp: ["lean", "style", "HEAD"],
    "lean check": lambda tmp: ["lean", "check", "--skip-style", "--skip-build"],
}


@pytest.mark.parametrize("entry", ENTRY_POINTS)
def test_every_command_that_runs_lake_waits_for_the_lock(
    tmp_path: Path, runs: Runs, entry: str
) -> None:
    root = make_checkout(tmp_path / "a")
    for source in style.MATRIX_SOURCES:
        (root / source).parent.mkdir(parents=True, exist_ok=True)
        (root / source).write_text("theorem t : True := trivial\n")
    git_commit(root)
    args = ENTRY_POINTS[entry](tmp_path)
    runs.start(root, "holder", seconds=2)
    runs.wait_for_start("holder")
    waiting = runs.cli(root, "entry", args)
    waiting.communicate(timeout=120)
    # The command may fail on the stand-in's empty output; it must not have
    # started Lake before the holder's Lake finished.
    assert any(e["name"] == "entry" for e in runs.events()), waiting.args
    assert runs.interval("holder")[1] <= runs.interval("entry")[0]
