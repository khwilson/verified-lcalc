"""Run the Mathlib style and declaration documentation checks on a Git range."""

import subprocess
from pathlib import Path
from tempfile import NamedTemporaryFile
from typing import Annotated

import typer

from verified_lmfdb.maintenance import rename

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


def header_options(file: str) -> list[str]:
    """Recognize the project header while keeping the default for other notices."""
    lines = Path(file).read_text().splitlines()
    if lines[:1] == ["/-"] and lines[2:3] == ["Part of verified-lmfdb."]:
        return ["-Dweak.linter.style.header.license=Part of verified-lmfdb."]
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
        if file
        and not file.startswith("lakefile.")
        # Temporary exception for the verified-lmfdb rename; remove it together with
        # the rename tool, `verified-lmfdb maintenance rename`.
        and not only_renamed(base, file, working_tree, cwd)
    }


def only_renamed(base: str, file: str, working_tree: bool, cwd: Path | None) -> bool:
    """Whether `file` differs from `base` only by the verified-lmfdb rename (#126).

    The rename touches every Lean source. Without this, the gate would lint all of
    them against rules they predate. Remove this function and its caller together
    with the rename tool, `verified_lmfdb.maintenance.rename`.
    """
    old = file
    for before_name, after_name in rename.PATH_RENAMES:
        old = old.replace(after_name, before_name)
    before = subprocess.run(
        ["git", "show", f"{base}:{old}"], cwd=cwd, capture_output=True, check=False
    )
    if before.returncode:
        return False
    if working_tree:
        after = (Path(cwd or ".") / file).read_bytes()
    else:
        after = subprocess.check_output(["git", "show", f"HEAD:{file}"], cwd=cwd)
    try:
        return rename.rewrite(before.stdout.decode(), file) == after.decode()
    except UnicodeDecodeError:
        return False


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
) -> None:
    """Run the Mathlib style and declaration documentation checks on a Git range."""
    sources = changed_lean_files(base, working_tree)
    files = sorted(sources.union(MATRIX_SOURCES))
    for file in files:
        # The alternate Lake configuration provides the compiled certificate examples.
        # `lake lean` first builds only this file's imports, so the check can run
        # before the full build and fail fast.
        subprocess.run(
            [
                *CERTIFICATE_LAKE,
                "lean",
                file,
                "--",
                "-Dweak.linter.mathlibStandardSet=true",
                "-Dweak.linter.style.longFile=1500",
                "-Dweak.linter.style.longFileDefValue=1500",
                "-DwarningAsError=true",
                *header_options(file),
            ],
            check=True,
        )
    subprocess.run(
        [
            *CERTIFICATE_LAKE,
            "env",
            "lean",
            "--run",
            str(TEXT_STYLE),
            *files,
        ],
        check=True,
    )

    # Legacy imports expose the declaration kinds and docs that module imports hide.
    modules = [
        ".".join(Path(file).with_suffix("").parts)
        for file in files
        if file == "VerifiedLmfdb.lean" or file.startswith("VerifiedLmfdb/")
    ]
    if modules:
        subprocess.run(["lake", "build", *modules], check=True)
        imports = "\n".join(f"import {module}" for module in modules)
        targets = ", ".join(f"`{module}" for module in modules)
        with NamedTemporaryFile(mode="w", suffix=".lean", dir=".lake") as driver:
            driver.write(
                f"import Mathlib.Tactic.Linter.Lint\n{imports}\n\n"
                f"private def targets : Array Lean.Name := #[{targets}]\n{DOC_SCAN}"
            )
            driver.flush()
            subprocess.run([*CERTIFICATE_LAKE, "env", "lean", driver.name], check=True)
