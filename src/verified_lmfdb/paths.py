"""Locate the verified-lmfdb checkout that the commands work on."""

from pathlib import Path


def _checkout() -> Path:
    """Return the checkout root, the directory that holds `lakefile.toml`.

    A source checkout or an editable install finds it next to `src/`. Otherwise the
    commands work on the checkout that contains the current directory.
    """
    source = Path(__file__).resolve().parents[2]
    if (source / "lakefile.toml").is_file():
        return source
    here = Path.cwd().resolve()
    for directory in (here, *here.parents):
        if (directory / "lakefile.toml").is_file():
            return directory
    return here


ROOT = _checkout()
"""The root of the verified-lmfdb checkout."""
