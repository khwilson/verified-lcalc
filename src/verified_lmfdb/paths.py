"""Locate the verified-lmfdb checkout that the commands work on.

The commands work on the checkout that contains the current directory, never on the
checkout the package happens to be installed from. Run from a second worktree, an
editable install of the first one therefore reads and writes the second.
"""

from pathlib import Path

# Files that only the root of a verified-lmfdb checkout has.
MARKERS = ("lakefile.toml", "lakefile.certificates.lean", "VerifiedLmfdb.lean")


def find_checkout(start: Path) -> Path | None:
    """Return the innermost verified-lmfdb checkout containing `start`, if any."""
    start = start.resolve()
    for directory in (start, *start.parents):
        if all((directory / marker).is_file() for marker in MARKERS):
            return directory
    return None


_FOUND = find_checkout(Path.cwd())

ROOT = _FOUND or Path.cwd().resolve()
"""The root of the checkout containing the current directory.

Outside a checkout this is the current directory, so that `--help` works anywhere.
Commands that read or write the checkout call `checkout()` first.
"""


def checkout() -> Path:
    """Return `ROOT`, or stop with an error when the current directory is not in a
    verified-lmfdb checkout."""
    if _FOUND is None:
        raise SystemExit(
            f"{Path.cwd()} is not inside a verified-lmfdb checkout (no directory "
            f"above it contains {', '.join(MARKERS)}). Run the command from a checkout."
        )
    return _FOUND
