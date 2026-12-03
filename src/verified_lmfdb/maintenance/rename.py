"""Rename the project from verified-lcalc to verified-lmfdb (issue #126).

The command moves every tracked path that contains ``VerifiedLcalc`` with ``git mv``
and rewrites the project name in every tracked text file. It is idempotent: a
second run changes nothing. A branch started before the rename can rebase onto
it by running the command on the branch, committing the result and rebasing, or
by resolving rebase conflicts in favour of its own side and running the command
again before continuing.

Run it from any directory inside the checkout::

    uv run --locked verified-lmfdb maintenance rename

A branch that predates the package has no such command. Run the module from a
checkout of a later revision instead, with the old branch as working directory::

    cd old-branch && uv run --project ../later-checkout verified-lmfdb maintenance rename

This is a one-shot tool. It goes away, together with the rename exception in the
Lean style gate (`verified_lmfdb.lean.style.only_renamed`), once no open branch
predates the rename.

Some strings stay on purpose. The GitHub repository, its Pages URL and the CI
checkout directory keep ``verified-lcalc`` until the maintainer renames the
repository (#140). Versioned wire-format identifiers, historical baselines,
author attribution ("verified-lcalc contributors") and the historical TauCeti
port provenance keep their recorded text.
"""

import re
import subprocess
import sys
from pathlib import Path

PATH_RENAMES = (("VerifiedLcalc", "VerifiedLmfdb"),)

TEXT_RENAMES = (
    ("VerifiedLcalc", "VerifiedLmfdb"),
    ("VERIFIED_LCALC_", "VERIFIED_LMFDB_"),
    ("verified-lcalc", "verified-lmfdb"),
    ("lcalc_library_path", "lmfdb_library_path"),
)

# Old module names no longer match the cached artifacts, so a new key prefix
# keeps CI from restoring useless caches.
FILE_RENAMES = {
    ".github/actions/setup-lean/action.yml": (
        ("lean-project-v1-", "lean-project-v2-"),
    ),
}

# Files whose content records history and keeps its old paths.
SKIP_FILES = {
    "scripts/rename_to_verified_lmfdb.py",
    "src/verified_lmfdb/maintenance/rename.py",
    "tests/test_rename_to_verified_lmfdb.py",
    "VerifiedLcalc/Upstream/TauCeti/PROVENANCE.json",
    "VerifiedLmfdb/Upstream/TauCeti/PROVENANCE.json",
}

URL_END = r"[^\s)\]>\"'`]*"

# Text that keeps the old name wherever it occurs.
PROTECTED = [
    # The repository, its Pages site and links into its history (#140).
    re.compile(r"https?://github\.com/khwilson/verified-lcalc" + URL_END),
    re.compile(r"https?://khwilson\.github\.io/verified-lcalc" + URL_END),
    re.compile(r"khwilson/verified-lcalc"),
    # Versioned wire-format identifiers already written to data files.
    re.compile(r"verified-lcalc-lmfdb-native-v\d+"),
    re.compile(r"verified-lcalc\.certify-ec-benchmark\.v\d+"),
    # Historical baselines recorded as "verified-lcalc `abc1234`".
    re.compile(r"verified-lcalc(?=\s*\|\s*implementation commit)"),
    re.compile(r"verified-lcalc(?= `[0-9a-f]{7,40}`)"),
    # Author attribution stays as written, including the GPL notice of the wild
    # root-number table.
    re.compile(r"verified-lcalc contributors"),
]

# The workflow checkout directory is the repository name.
PROTECTED_GITHUB = [re.compile(r"verified-lcalc(?=/|'|[ \t]*$)", re.MULTILINE)]

# Text that keeps the old name in one file only.
PROTECTED_IN_FILE = {
    # Published certificate releases and their catalogs predate the rename, so
    # their instructions name the modules and axioms those releases contain.
    "docs/CERTIFIED_ARTIFACTS.md": [re.compile(r"VerifiedLcalc[\w.]*")],
}


def git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=root, check=True, text=True, stdout=subprocess.PIPE
    ).stdout


def tracked_files(root: Path) -> list[str]:
    return [p for p in git(root, "ls-files", "-z").split("\0") if p]


def renamed_path(path: str) -> str:
    for old, new in PATH_RENAMES:
        path = path.replace(old, new)
    return path


def move_paths(root: Path) -> int:
    moved = 0
    for path in tracked_files(root):
        target = renamed_path(path)
        if target == path or not (root / path).exists():
            continue
        if (root / target).exists():
            sys.exit(f"Refusing to overwrite {target} while moving {path}")
        (root / target).parent.mkdir(parents=True, exist_ok=True)
        git(root, "mv", path, target)
        moved += 1
    return moved


def rewrite(text: str, path: str) -> str:
    patterns = PROTECTED + PROTECTED_IN_FILE.get(path, [])
    if path.startswith(".github/"):
        patterns += PROTECTED_GITHUB
    kept: list[str] = []

    def hold(match: re.Match[str]) -> str:
        kept.append(match.group(0))
        return f"\0{len(kept) - 1}\0"

    for pattern in patterns:
        text = pattern.sub(hold, text)
    for old, new in TEXT_RENAMES + FILE_RENAMES.get(path, ()):
        text = text.replace(old, new)
    return re.sub("\0(\\d+)\0", lambda m: kept[int(m.group(1))], text)


def rewrite_files(root: Path) -> int:
    changed = 0
    for path in tracked_files(root):
        file = root / path
        if path in SKIP_FILES or not file.is_file() or file.is_symlink():
            continue
        raw = file.read_bytes()
        if b"\0" in raw:
            continue
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            continue
        new = rewrite(text, path)
        if new != text:
            file.write_bytes(new.encode("utf-8"))
            changed += 1
    return changed


def main() -> None:
    """Move and rewrite every tracked file that still uses the old project name."""
    root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel").strip())
    moved = move_paths(root)
    changed = rewrite_files(root)
    print(f"moved {moved} paths, rewrote {changed} files")
