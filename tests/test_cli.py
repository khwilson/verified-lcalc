"""Every subcommand of the `verified-lmfdb` command line loads and prints its help."""

from __future__ import annotations

import subprocess
import sys

import pytest
import typer
from typer.core import TyperGroup
from typer.testing import CliRunner

from verified_lmfdb.cli import app


def command_paths(command: object, path: tuple[str, ...] = ()) -> list[tuple[str, ...]]:
    """Return the path of `command` and of every subcommand below it."""
    paths = [path]
    if isinstance(command, TyperGroup):
        for name, child in sorted(command.commands.items()):
            paths += command_paths(child, (*path, name))
    return paths


PATHS = command_paths(typer.main.get_command(app))


@pytest.mark.parametrize("path", PATHS, ids=[" ".join(p) or "root" for p in PATHS])
def test_help(path: tuple[str, ...]) -> None:
    result = CliRunner().invoke(app, [*path, "--help"])
    assert result.exit_code == 0, result.output
    assert "Usage:" in result.output


def test_the_module_runs_the_same_command_line() -> None:
    result = subprocess.run(
        [sys.executable, "-m", "verified_lmfdb", "--help"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    assert "queue" in result.stdout
