"""Verify the companion's Lean field contract locations against the compiler."""

import json
import subprocess
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.lean import lock
from verified_lmfdb.paths import ROOT, checkout

EXPORTER = Path(__file__).with_name("export_lmfdb_dependency_contracts.lean")
SNAPSHOT = ROOT / "docs/roadmaps/lmfdb-field-contracts.json"


def main(
    write: Annotated[
        bool, typer.Option("--write", help="Regenerate the snapshot")
    ] = False,
) -> None:
    """Verify the companion's Lean field contract locations against the compiler."""
    checkout()
    compiled = lock.run(
        ["lake", "-f", "lakefile.certificates.lean", "env", "lean", str(EXPORTER)],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        check=False,
    )
    if compiled.returncode:
        raise SystemExit(compiled.stdout or compiled.returncode)
    routes = json.loads(compiled.stdout)
    rows = (json.dumps(row, ensure_ascii=False, sort_keys=True) for row in routes)
    rendered = "[\n" + ",\n".join("  " + row for row in rows) + "\n]\n"
    if write:
        SNAPSHOT.write_text(rendered, encoding="utf-8")
    elif not SNAPSHOT.is_file() or SNAPSHOT.read_text(encoding="utf-8") != rendered:
        raise SystemExit("Regenerate with verified-lmfdb reports contracts --write")
