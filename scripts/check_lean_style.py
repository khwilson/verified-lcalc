"""Run the Mathlib style and declaration documentation checks on a Git range."""

import argparse
import importlib.util
import subprocess
from functools import cache
from pathlib import Path
from tempfile import NamedTemporaryFile
from types import ModuleType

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
        # Temporary exception for the verified-lmfdb rename; remove it in #127.
        and not only_renamed(base, file, working_tree, cwd)
    }


def only_renamed(base: str, file: str, working_tree: bool, cwd: Path | None) -> bool:
    """Whether `file` differs from `base` only by the verified-lmfdb rename (#126).

    The rename touches every Lean source. Without this, the gate would lint all of
    them against rules they predate. Remove this function and its caller together
    with scripts/rename_to_verified_lmfdb.py when scripts/ moves into the package
    (#127).
    """
    script = rename_script()
    old = file
    for before_name, after_name in script.PATH_RENAMES:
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
        return script.rewrite(before.stdout.decode(), file) == after.decode()
    except UnicodeDecodeError:
        return False


@cache
def rename_script() -> ModuleType:
    """Load the replayable rename script, whichever way this module was imported."""
    path = Path(__file__).with_name("rename_to_verified_lmfdb.py")
    spec = importlib.util.spec_from_file_location("rename_to_verified_lmfdb", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"Cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "base", help="compare the current checkout to this Git revision"
    )
    parser.add_argument(
        "--working-tree",
        action="store_true",
        help="check uncommitted edits too, by comparing base to the working tree",
    )
    args = parser.parse_args()
    sources = changed_lean_files(args.base, args.working_tree)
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
            "scripts/LeanTextStyle.lean",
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


if __name__ == "__main__":
    main()
