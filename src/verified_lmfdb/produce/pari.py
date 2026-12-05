"""Load the pinned PARI runtime used for untrusted witness proposals."""

from importlib import import_module
from importlib.metadata import version
from types import ModuleType
from typing import Any

CYPARI_VERSION = "2.2.9"
PARI_VERSION = "2.19.1"


def session() -> tuple[ModuleType, Any]:
    """Open a PARI instance and check the Python wheel and library versions."""
    try:
        cypari = import_module("cypari2")
    except ImportError as error:
        raise ValueError("Install the pinned PARI wheels with --extra pari") from error
    pari = cypari.Pari()
    libpari = ".".join(str(part) for part in pari("version()"))
    if version("cypari2") != CYPARI_VERSION or libpari != PARI_VERSION:
        raise ValueError(f"Expected cypari2 {CYPARI_VERSION} with PARI {PARI_VERSION}")
    return cypari, pari
