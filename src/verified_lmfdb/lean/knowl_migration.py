"""Reapply the consolidated certificate migration from its source commit range."""

import subprocess
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.paths import checkout


def main(
    before: Annotated[str, typer.Argument(help="revision before the migration")],
    after: Annotated[str, typer.Argument(help="revision with the migration")],
    target: Annotated[
        Path | None,
        typer.Option(help="checkout to migrate, defaulting to this checkout"),
    ] = None,
) -> None:
    """Apply the recorded source changes together, refusing edited regions."""
    source = checkout()
    root = source if target is None else target.resolve()
    revisions = [
        subprocess.check_output(
            ["git", "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}"],
            cwd=source,
            text=True,
        ).strip()
        for ref in (before, after)
    ]
    patch = subprocess.check_output(
        [
            "git",
            "diff",
            "--binary",
            *revisions,
            "--",
            "VerifiedLmfdb",
            "tests",
            "src",
            "examples",
        ],
        cwd=source,
    )
    if not patch:
        raise typer.BadParameter("the selected range has no source changes")

    def apply(*args: str) -> int:
        return subprocess.run(
            ["git", "apply", *args],
            input=patch,
            cwd=root,
            stderr=subprocess.DEVNULL if "--reverse" in args else None,
            check=False,
        ).returncode

    if apply("--reverse", "--check") == 0:
        typer.echo("Migration already applied.")
    elif apply("--check") != 0 or apply() != 0:
        raise typer.Exit(1)
    else:
        typer.echo("Applied the consolidated certificate migration.")
