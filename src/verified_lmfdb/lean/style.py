"""Run the Mathlib style and declaration documentation checks on a Git range."""

import subprocess
from pathlib import Path
from tempfile import NamedTemporaryFile
from typing import Annotated

import typer

from verified_lmfdb.lean import lock
from verified_lmfdb.paths import checkout

# Runs Mathlib's text linters on the files named on its command line.
TEXT_STYLE = Path(__file__).with_name("LeanTextStyle.lean")
CERTIFICATE_LAKE = ["lake", "-f", "lakefile.certificates.lean"]
MATRIX_SOURCES = [
    "tests/VerifiedLmfdbTests/Fixtures/LmfdbCI.lean",
    "tests/consumers/LmfdbCI.lean",
]
DOC_SCAN = """
open Lean in
run_meta do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let candidates := env.constants.fold (init := #[]) fun acc declName _ =>
    match (env.getModuleIdxFor? declName).bind (fun idx => modules[idx.toNat]?) with
    | some mod => if targets.contains mod then acc.push declName else acc
    | none => acc
  for declName in candidates do
    if let some problem ← Batteries.Tactic.Lint.docBlame.test declName then
      logError m!"{declName}: {problem}"
"""


def header_options(file: str, root: Path) -> list[str]:
    """Recognize the project header while keeping the default for other notices."""
    lines = (root / file).read_text().splitlines()
    if lines[:1] == ["/-"] and lines[2:3] == ["Part of verified-lmfdb."]:
        return ["-Dweak.linter.style.header.license=Part of verified-lmfdb."]
    if lines[:1] == ["/-"] and lines[2:3] == [
        "SPDX-License-Identifier: GPL-2.0-or-later"
    ]:
        return [
            "-Dweak.linter.style.header.license=SPDX-License-Identifier: GPL-2.0-or-later"
        ]
    return []


def changed_lean_files(
    base: str, working_tree: bool, cwd: Path | None = None
) -> set[str]:
    """Lean sources changed since `base`, in `HEAD` or, with `working_tree`, on disk.

    The working-tree comparison covers staged and unstaged edits to tracked files.
    """
    changed = subprocess.check_output(
        [
            "git",
            "diff",
            "--name-only",
            "--diff-filter=ACMR",
            "-z",
            base,
            *([] if working_tree else ["HEAD"]),
            "--",
            "*.lean",
        ],
        cwd=cwd,
    ).decode()
    # Lake DSL files are elaborated by Lake itself when loading the configuration.
    return {
        file
        for file in changed.split("\0")
        if file and not file.startswith("lakefile.")
    }


def main(
    base: Annotated[
        str, typer.Argument(help="compare the current checkout to this Git revision")
    ],
    working_tree: Annotated[
        bool,
        typer.Option(
            "--working-tree",
            help="check uncommitted edits too, by comparing base to the working tree",
        ),
    ] = False,
    no_wait: lock.NoWait = False,
    timeout: lock.Timeout = None,
) -> None:
    """Run the Mathlib style and declaration documentation checks on a Git range.

    Paths, Git queries and Lean runs are relative to the checkout root, wherever in
    the checkout the command starts. The Lake runs hold the build lock of the
    checkout's dependency directory and, outside CI, the local CPU cap (see
    `verified-lmfdb lean lock`); started by `lean check`, they share its lock.
    """
    root = checkout()
    with lock.held_or_exit(root, wait=not no_wait, timeout=timeout):
        check(root, base, working_tree)


def lake(args: list[str], root: Path) -> None:
    """Run a Lake command in `root` under the build lock and the local CPU cap."""
    lock.run(args, root=root, cwd=root, check=True)


def check(root: Path, base: str, working_tree: bool) -> None:
    """The checks of `main`, run while it holds the build lock."""
    sources = changed_lean_files(base, working_tree, root)
    files = sorted(sources.union(MATRIX_SOURCES))
    for file in files:
        # The alternate Lake configuration provides the compiled certificate examples.
        # `lake lean` first builds only this file's imports, so the check can run
        # before the full build and fail fast.
        lake(
            [
                *CERTIFICATE_LAKE,
                "lean",
                file,
                "--",
                "-Dweak.linter.mathlibStandardSet=true",
                "-Dweak.linter.style.longFile=1500",
                "-Dweak.linter.style.longFileDefValue=1500",
                "-DwarningAsError=true",
                *header_options(file, root),
            ],
            root,
        )
    lake(
        [
            *CERTIFICATE_LAKE,
            "env",
            "lean",
            "--run",
            str(TEXT_STYLE),
            *files,
        ],
        root,
    )

    check_documentation(root, files, build=True)


def check_documentation(
    root: Path, files: list[str], *, build: bool, check: bool = True
) -> bool:
    """Run docBlame for declarations belonging to the selected production modules."""
    # Legacy imports expose the declaration kinds and docs that module imports hide.
    modules = [
        ".".join(Path(file).with_suffix("").parts)
        for file in files
        if file == "VerifiedLmfdb.lean" or file.startswith("VerifiedLmfdb/")
    ]
    if not modules:
        return True
    if build:
        lake(["lake", "build", *modules], root)
    imports = "\n".join(f"import {module}" for module in modules)
    targets = ", ".join(f"`{module}" for module in modules)
    with NamedTemporaryFile(mode="w", suffix=".lean", dir=root / ".lake") as driver:
        driver.write(
            f"import Mathlib.Tactic.Linter.Lint\n{imports}\n\n"
            f"private def targets : Array Lean.Name := #[{targets}]\n{DOC_SCAN}"
        )
        driver.flush()
        result = lock.run(
            [*CERTIFICATE_LAKE, "env", "lean", driver.name],
            root=root,
            cwd=root,
            check=check,
        )
        return result.returncode == 0
