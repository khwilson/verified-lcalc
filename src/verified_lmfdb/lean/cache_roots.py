"""Print Mathlib cache roots used by tracked Lean sources and their TauCeti imports."""

import json
import re
import subprocess
from pathlib import Path

from verified_lmfdb.paths import ROOT, checkout

IMPORT = re.compile(
    r"^(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?"
    r"((?:Mathlib|TauCeti)(?:\.[\w']+)*)(?=[ \t\r\n]|$)",
    re.MULTILINE,
)


def collect(root: Path) -> tuple[list[str], list[str]]:
    """Return Mathlib roots and visited TauCeti modules for the current checkout."""
    manifest = json.loads((root / "lake-manifest.json").read_text())
    tauceti = root / manifest["packagesDir"] / "TauCeti"
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=root
    ).decode()
    sources = (root / path for path in tracked.split("\0") if path)
    pending = [path for path in sources if path.is_file()]
    mathlib: set[str] = set()
    visited: set[str] = set()
    while pending:
        for module in IMPORT.findall(pending.pop().read_text()):
            if module == "Mathlib" or module.startswith("Mathlib."):
                mathlib.add(module)
            elif module not in visited:
                visited.add(module)
                pending.append(
                    tauceti.joinpath(*module.split(".")).with_suffix(".lean")
                )
    return sorted(mathlib), sorted(visited)


def main() -> None:
    """Print Mathlib cache roots used by tracked Lean sources and their TauCeti imports."""
    checkout()
    mathlib, _ = collect(ROOT)
    for module in mathlib:
        print(module)
