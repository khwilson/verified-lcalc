"""Reproduce the single-curve native producer evidence used in the roadmap."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.paths import ROOT, checkout

CLI = [sys.executable, "-m", "verified_lmfdb"]
CAPTURE = ROOT / "tests/fixtures/lmfdb/112.a2-native.json"
SNAPSHOT = ROOT / "docs/roadmaps/lmfdb-112-a2-producer-example.json"


def main(
    write: Annotated[
        bool, typer.Option("--write", help="Regenerate the snapshot")
    ] = False,
) -> None:
    """Reproduce the single-curve native producer evidence used in the roadmap."""
    checkout()
    with tempfile.TemporaryDirectory(prefix="lmfdb-roadmap-example-") as directory:
        projection = Path(directory) / "projection.json"
        witness = Path(directory) / "witness.json"
        subprocess.run(
            [
                *CLI,
                "lmfdb",
                "replay",
                str(CAPTURE),
                "--output",
                str(projection),
            ],
            cwd=ROOT,
            check=True,
        )
        result = subprocess.run(
            [
                *CLI,
                "produce",
                "ec-witness",
                str(projection),
                "--output",
                str(witness),
            ],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            text=True,
            check=False,
        )
        if result.returncode:
            raise SystemExit(result.stdout or result.returncode)
    report = json.loads(result.stdout)
    if report.get("status") != "checked":
        raise SystemExit("Expected a checked producer run for native 112.a2")
    rendered = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if write:
        SNAPSHOT.write_text(rendered, encoding="utf-8")
    elif not SNAPSHOT.is_file() or SNAPSHOT.read_text(encoding="utf-8") != rendered:
        raise SystemExit("Regenerate with verified-lmfdb produce example --write")
