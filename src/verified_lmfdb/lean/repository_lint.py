"""Audit tracked Lean sources and apply the pinned upstream fixers to a staged copy."""

import json
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from difflib import unified_diff
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Annotated

import typer

from verified_lmfdb.lean import lock, style
from verified_lmfdb.lean.cpu import environment, jobs, thread_budget
from verified_lmfdb.paths import checkout

# The pinned script runs `lake build --no-build` to read diagnostics. Give it the
# already collected and filtered output, so it never sees dependency paths.
DEPRECATION_DRIVER = """
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch

result = subprocess.CompletedProcess([], 0, Path(sys.argv[2]).read_text(), "")
with patch.object(subprocess, "run", return_value=result):
    runpy.run_path(sys.argv[1], run_name="__main__")
"""


@dataclass(frozen=True)
class Diagnostic:
    """One warning or error reported by Lean for an explicit source file."""

    path: str
    line: int
    column: int
    severity: str
    kind: str
    message: str

    def render(self, *, column_offset: int = 0) -> str:
        """Render the location format expected by Mathlib's fixers."""
        return f"{self.severity}: {self.path}:{self.line}:{self.column + column_offset}: {self.message}"


BUILD_WARNING = re.compile(r"^warning: (.+\.lean):(\d+):(\d+): (.*)$", re.MULTILINE)


def build_diagnostics(root: Path, files: list[str]) -> list[Diagnostic]:
    """Build the Lake configurations and retain cached warnings on owned sources."""
    diagnostics = []
    owned = set(files)
    for args in (
        ["lake", "build"],
        [*style.CERTIFICATE_LAKE, "build", "RegressionTests"],
    ):
        result = lock.run(args, root=root, cwd=root, text=True, capture_output=True)
        output = result.stdout + result.stderr
        typer.echo(output, nl=False)
        result.check_returncode()
        for match in BUILD_WARNING.finditer(output):
            source, line, column, message = match.groups()
            path = Path(source)
            if path.is_absolute():
                if not path.is_relative_to(root):
                    continue
                path = path.relative_to(root)
            if str(path) in owned:
                diagnostics.append(
                    Diagnostic(
                        str(path),
                        int(line),
                        int(column),
                        "warning",
                        "retained build warning",
                        message,
                    )
                )
    return diagnostics


def tracked_sources(root: Path) -> list[str]:
    """Ask Git for the full tracked Lean source inventory."""
    files = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=root
    ).decode()
    paths = sorted(set(filter(None, files.split("\0"))))
    for path in paths:
        source = root / path
        if source.resolve() != source or not source.is_file():
            raise ValueError(f"Expected a regular tracked Lean source at {path}")
    return paths


def compiler_diagnostics(root: Path, path: str, threads: int) -> list[Diagnostic]:
    """Run the same standard Lean linters used by the changed-file check."""
    result = lock.run(
        [
            *style.CERTIFICATE_LAKE,
            "env",
            "lean",
            "--json",
            "-Dweak.linter.mathlibStandardSet=true",
            "-Dweak.linter.style.longFile=1500",
            "-Dweak.linter.style.longFileDefValue=1500",
            *style.header_options(path, root),
            path,
        ],
        root=root,
        cwd=root,
        env=environment(threads),
        text=True,
        capture_output=True,
    )
    diagnostics = []
    for line in result.stdout.splitlines():
        if not line.startswith("{"):
            continue
        message = json.loads(line)
        if message["severity"] in {"error", "warning"}:
            diagnostics.append(
                Diagnostic(
                    message["fileName"],
                    message["pos"]["line"],
                    message["pos"]["column"],
                    message["severity"],
                    message["kind"],
                    message["data"],
                )
            )
    if result.returncode and not diagnostics:
        raise RuntimeError(f"Lean failed on {path}\n{result.stdout}{result.stderr}")
    return diagnostics


def scan(root: Path, files: list[str]) -> list[Diagnostic]:
    """Elaborate ordinary sources and let Lake elaborate its own DSL files."""
    modules = [path for path in files if not path.startswith("lakefile.")]
    workers = max(1, min(jobs(), thread_budget(), len(modules)))
    threads = max(1, thread_budget() // workers)
    diagnostics = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for index, entries in enumerate(
            pool.map(lambda path: compiler_diagnostics(root, path, threads), modules), 1
        ):
            for diagnostic in entries:
                typer.echo(diagnostic.render())
            diagnostics.extend(entries)
            if index % 25 == 0 or index == len(modules):
                typer.echo(f"Checked {index}/{len(modules)} Lean source files")
    counts = Counter(entry.kind for entry in diagnostics)
    for name, count in sorted(counts.items()):
        typer.echo(f"{count:5}  {name}")
    return diagnostics


def upstream_fixes(root: Path, staging: Path, diagnostics: list[Diagnostic]) -> None:
    """Run the pinned Mathlib fixers on the filtered warning locations."""
    scripts = root / ".lake" / "packages" / "mathlib" / "scripts"
    warnings = [entry for entry in diagnostics if entry.severity == "warning"]
    deprecated = [
        entry.render() for entry in warnings if "has been deprecated" in entry.message
    ]
    if deprecated:
        with TemporaryDirectory(prefix="verified-lmfdb-lean-warnings-") as directory:
            log = Path(directory) / "warnings.log"
            log.write_text("\n".join(deprecated) + "\n")
            subprocess.run(
                [
                    sys.executable,
                    "-c",
                    DEPRECATION_DRIVER,
                    str(scripts / "fix_deprecations.py"),
                    str(log),
                ],
                cwd=staging,
                check=True,
            )
    for script, prefix in (
        ("fix_unused.py", "unused variable `"),
        ("fix_unused_simp_args.py", "This simp argument is unused:"),
    ):
        matches = [
            entry.render(column_offset=1)
            for entry in warnings
            if entry.message.startswith(prefix)
        ]
        if matches:
            subprocess.run(
                [sys.executable, str(scripts / script)],
                input="\n".join(matches) + "\n",
                cwd=staging,
                check=True,
                text=True,
            )


def staged_fixes(
    root: Path,
    files: list[str],
    diagnostics: list[Diagnostic],
    *,
    fix: bool,
    apply: bool,
) -> bool:
    """Run text linting and preview or copy back edits to tracked source files only."""
    owned = set(files)
    local = [entry for entry in diagnostics if entry.path in owned]
    before = {file: (root / file).read_bytes() for file in files}
    # Mathlib's module-name driver quotes dotted components. Lake's dotted DSL
    # filenames are ordinary text inputs under an alias in this temporary copy.
    aliases = {
        file: "Lakefile"
        + Path(file).stem.removeprefix("lakefile").replace(".", "_")
        + ".lean"
        if file.startswith("lakefile.")
        else file
        for file in files
    }
    if len(set(aliases.values())) != len(files):
        raise ValueError("Lint staging filenames collide")
    with TemporaryDirectory(prefix="verified-lmfdb-lean-lint-") as directory:
        staging = Path(directory)
        for file, data in before.items():
            source = staging / aliases[file]
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(data)
        if fix:
            upstream_fixes(root, staging, local)
        result = lock.run(
            [
                *style.CERTIFICATE_LAKE,
                "env",
                "lean",
                "--run",
                str(style.TEXT_STYLE),
                "--directory",
                str(staging),
                *(["--fix"] if fix else []),
                *aliases.values(),
            ],
            root=root,
            cwd=root,
            check=False,
        )
        if fix and result.returncode == 0:
            for file, data in before.items():
                after = (staging / aliases[file]).read_bytes()
                if data == after:
                    continue
                header = data.partition(b"-/")[0]
                has_attribution = data.startswith(b"/-") and (
                    b"Copyright" in header or b"SPDX-License-Identifier" in header
                )
                if has_attribution and after.partition(b"-/")[0] != header:
                    raise ValueError(
                        f"Upstream fixer changed the attribution header of {file}"
                    )
                if apply:
                    source = root / file
                    if source.resolve() != source or source.read_bytes() != data:
                        raise ValueError(f"Source changed during linting: {file}")
                    source.write_bytes(after)
                    typer.echo(f"Updated {file}")
                else:
                    typer.echo(
                        "".join(
                            unified_diff(
                                data.decode().splitlines(keepends=True),
                                after.decode().splitlines(keepends=True),
                                f"a/{file}",
                                f"b/{file}",
                            )
                        ),
                        nl=False,
                    )
    return result.returncode == 0


def main(
    plan: Annotated[
        bool, typer.Option(help="Preview the upstream fixes as a diff")
    ] = False,
    apply: Annotated[
        bool, typer.Option(help="Apply the upstream fixes to tracked sources")
    ] = False,
    no_wait: lock.NoWait = False,
    timeout: lock.Timeout = None,
) -> None:
    """Audit repository-wide Lean lint and documentation, with opt-in pinned fixers."""
    if plan and apply:
        raise typer.BadParameter("Choose either --plan or --apply")
    root = checkout().resolve()
    with lock.held_or_exit(root, wait=not no_wait, timeout=timeout):
        files = tracked_sources(root)
        retained = build_diagnostics(root, files)
        diagnostics = scan(root, files)
        keys = {
            (d.path, d.line, d.column, d.message.partition("\n")[0])
            for d in diagnostics
        }
        for diagnostic in retained:
            key = (
                diagnostic.path,
                diagnostic.line,
                diagnostic.column,
                diagnostic.message,
            )
            if key not in keys:
                diagnostics.append(diagnostic)
                keys.add(key)
        docs_ok = style.check_documentation(root, files, build=False, check=False)
        text_ok = staged_fixes(root, files, diagnostics, fix=plan or apply, apply=apply)
        if apply:
            typer.echo(
                "Review the diff, fix remaining diagnostics, then run lean lint-repository."
            )
        elif not plan and (diagnostics or not docs_ok or not text_ok):
            raise typer.Exit(1)
