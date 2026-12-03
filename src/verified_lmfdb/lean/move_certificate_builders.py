"""Reapply group G2 of the Certificate layout migration after rebasing a branch.

This changes file and import paths, not mathematical declarations or proofs.
Run from the checkout to migrate; it is safe to rerun after the files have moved.
"""

import re
import subprocess
from pathlib import Path

from verified_lmfdb.paths import checkout

MOVES = (
    (
        "VerifiedLmfdb.Certificate.AnalyticFacts",
        "VerifiedLmfdb.Verification.Support.Analytic",
    ),
    (
        "VerifiedLmfdb.Certificate.ArithmeticFacts",
        "VerifiedLmfdb.Verification.Support.Arithmetic",
    ),
    (
        "VerifiedLmfdb.Certificate.CheckedElliptic",
        "VerifiedLmfdb.Verification.Support.CheckedElliptic",
    ),
    (
        "VerifiedLmfdb.Certificate.EllipticWitness",
        "VerifiedLmfdb.Verification.Support.EllipticWitness",
    ),
    (
        "VerifiedLmfdb.Certificate.SerreInvariants",
        "VerifiedLmfdb.Verification.Support.SerreInvariants",
    ),
    (
        "VerifiedLmfdb.Certificate.Analytic.BSDQuotient",
        "VerifiedLmfdb.Verification.Support.BSDQuotient",
    ),
    ("VerifiedLmfdb.Certificate", "VerifiedLmfdb.Verification.ArtifactCheck"),
)
"""Old and new module names, with the loose Certificate module matched exactly."""

HEADER = """\
/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
"""

MODULE_REFERENCES = re.compile(
    r"(?<![\w.])(" + "|".join(re.escape(old) for old, _ in MOVES[:-1]) + r")(?![\w.])"
)
ROOT_IMPORT = re.compile(
    r"(?m)^((?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+)"
    r"VerifiedLmfdb\.Certificate(?=[ \t]*(?:--[^\n]*)?$)"
)


def rewrite_references(text: str) -> str:
    """Rewrite module paths while preserving the mathematical Certificate type.

    The loose module and the data type both have the name
    `VerifiedLmfdb.Certificate`; only an import of that name is a module reference.
    """
    text = MODULE_REFERENCES.sub(lambda match: dict(MOVES)[match[0]], text)
    return ROOT_IMPORT.sub(r"\1VerifiedLmfdb.Verification.ArtifactCheck", text)


def module_path(root: Path, module: str) -> Path:
    """The Lean source path of a module in this checkout."""
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def main() -> None:
    """Move Certificate fact builders/checker to Verification (#130 G2).

    Rewrites tracked Lean, Python, Lake configuration and Makefile references,
    including changes added on an open branch after the original move. Existing
    destination files are never overwritten. Current artifact-interface docs are
    updated; historical migration tables are left for their authors to maintain.
    """
    root = checkout()
    paths = [(module_path(root, old), module_path(root, new)) for old, new in MOVES]
    for old, new in paths:
        if old.exists() and new.exists():
            raise SystemExit(
                f"Both {old} and {new} exist; reconcile them before migrating."
            )
        if not old.exists() and not new.exists():
            raise SystemExit(
                f"Neither {old} nor {new} exists; check the branch and base."
            )
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
    files = {root / name for name in tracked.split("\0") if name}
    moved = 0
    for old, new in paths:
        if old.exists():
            new.parent.mkdir(parents=True, exist_ok=True)
            old.rename(new)
            moved += 1
        files.add(new)
    targets = re.compile(
        r"(?<![\w.])(" + "|".join(re.escape(new) for _, new in MOVES) + r")(?![\w.])"
    )
    rewritten = 0
    for path in sorted(files):
        if not path.is_file() or path.resolve() == Path(__file__).resolve():
            continue
        # This fixture deliberately contains both old and new module imports.
        if path == root / "tests/test_move_certificate_builders.py":
            continue
        if path.suffix not in (".lean", ".py", ".toml") and path.name != "Makefile":
            continue
        before = path.read_text()
        after = rewrite_references(before)
        if path == root / "tests/consumers/CertificateContracts.lean":
            after = after.replace(
                "`VerifiedLmfdb.Certificate,",
                "`VerifiedLmfdb.Verification.ArtifactCheck,",
            )
        if path == root / "VerifiedLmfdb/Certificate/Witnesses/Analytic.lean":
            after = after.replace(
                "* `VerifiedLmfdb.Certificate`",
                "* `VerifiedLmfdb.Verification.ArtifactCheck`",
            )
        if (
            path.suffix == ".lean"
            and (after != before or targets.search(after))
            and not after.startswith("/-")
        ):
            after = HEADER + after
        if after != before:
            path.write_text(after)
            rewritten += 1
    for name in ("CheckedElliptic", "EllipticWitness"):
        path = root / f"VerifiedLmfdb/Verification/Support/{name}.lean"
        text = path.read_text()
        if not text.startswith("/-"):
            path.write_text(HEADER + text)
    docs = root / "docs/CERTIFICATES.md"
    text = docs.read_text()
    docs.write_text(
        text.replace(
            "VerifiedLmfdb/Certificate.lean",
            "VerifiedLmfdb/Verification/ArtifactCheck.lean",
        )
    )
    print(f"Moved {moved} modules and rewrote {rewritten} source/configuration files.")
