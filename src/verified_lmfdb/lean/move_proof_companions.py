"""Reapply the approved #130 G3 specification/proof split after rebasing."""

import subprocess
from pathlib import Path

from verified_lmfdb.lean.move_certificate_builders import HEADER, module_path
from verified_lmfdb.paths import checkout

OLD_ENCLOSURES = "VerifiedLmfdb.Certificate.Analytic.Enclosures"
NEW_ENCLOSURES = "VerifiedLmfdb.Verification.Support.Enclosures"
SPLITS = (
    (
        "VerifiedLmfdb.Certificate.Analytic.EvidencePredicates",
        "VerifiedLmfdb.Verification.Support.Evidence",
        "VerifiedLmfdb.Artifacts",
        (("/-- Data checks alone", "end VerifiedLmfdb.Artifacts"),),
    ),
    (
        "VerifiedLmfdb.Certificate.Artifacts.Contracts",
        "VerifiedLmfdb.Verification.Support.ArtifactContracts",
        "VerifiedLmfdb.Artifacts",
        (("/-- The center implementation", "end VerifiedLmfdb.Artifacts"),),
    ),
    (
        "VerifiedLmfdb.Certificate.SerreInvariantSpecs",
        "VerifiedLmfdb.Verification.Support.SerreRecipe",
        "VerifiedLmfdb",
        (
            ("private theorem mem_serreCandidatePrimes", "/-- The entire list"),
            ("/-- The enumeration contains", "end VerifiedLmfdb"),
        ),
    ),
)


def extract(source: str, start: str, stop: str) -> tuple[str, str]:
    """Remove one complete declaration region, preserving its exact proof text.

    Missing end markers fail before writing, so an edited source requires human
    reconciliation instead of silently dropping trailing specification terms.
    """
    first = source.index(start)
    last = source.index(stop, first + len(start))
    return source[:first] + source[last:], source[first:last]


def migrate(root: Path) -> None:
    """Move and split proof companions, then add explicit proof-only imports."""
    old = module_path(root, OLD_ENCLOSURES)
    new = module_path(root, NEW_ENCLOSURES)
    if old.exists() and new.exists():
        raise SystemExit("Both enclosure modules exist; reconcile before migrating")
    if old.exists():
        new.parent.mkdir(parents=True, exist_ok=True)
        old.rename(new)
    if not new.exists():
        raise SystemExit("No enclosure module; check the branch and base")
    for old_module, new_module, namespace, regions in SPLITS:
        source_path = module_path(root, old_module)
        target = module_path(root, new_module)
        source = source_path.read_text()
        if target.exists():
            if any(start in source for start, _ in regions):
                raise SystemExit(f"Both split proofs exist for {old_module}")
            continue
        proofs = []
        for start, stop in regions:
            source, proof = extract(source, start, stop)
            proofs.append(proof)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(
            HEADER
            + f"module\n\npublic import {old_module}\n\n"
            + (
                "public import Mathlib.Data.Nat.Factorization.Basic\n"
                "import Mathlib.Data.List.Sort\n\n"
                if old_module.endswith("SerreInvariantSpecs")
                else ""
            )
            + f"/-! Proof companion for `{old_module}` (#130 G3). -/\n\n"
            + f"@[expose] public section\n\nnamespace {namespace}\n\n"
            + "".join(proofs)
            + f"end {namespace}\n"
        )
        if old_module.endswith("SerreInvariantSpecs"):
            source = source.replace(
                "This module proves completeness of the finite enumeration for those formulas.",
                "This module defines the finite enumeration for those formulas.\n"
                "Its completeness proofs live in `Verification.Support.SerreRecipe`.",
            )
        source_path.write_text(source)
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
    for name in tracked.split("\0"):
        path = root / name
        if not name.endswith(".lean") or not path.is_file():
            continue
        text = path.read_text()
        if name == "VerifiedLmfdb/Certificates.lean":
            # The contract umbrella exports predicates/data, not their proofs.
            text = text.replace(
                "public import " + OLD_ENCLOSURES,
                "public import VerifiedLmfdb.Certificate.Artifacts.ScanWitness\n"
                "public import VerifiedLmfdb.Certificate.Analytic.EnclosurePredicates",
            )
        else:
            text = text.replace(OLD_ENCLOSURES, NEW_ENCLOSURES)
            text = text.replace(
                "public import " + NEW_ENCLOSURES, "import " + NEW_ENCLOSURES
            )
        path.write_text(text)
    additions = {
        "VerifiedLmfdb/Analytic.lean": (NEW_ENCLOSURES,),
        "VerifiedLmfdb/EllipticCurve/Central.lean": (NEW_ENCLOSURES,),
        "VerifiedLmfdb/Verification/DerivativeEvaluator.lean": (NEW_ENCLOSURES,),
        "VerifiedLmfdb/Tactic/CertifyECInvariants.lean": (
            "VerifiedLmfdb.Verification.Support.SerreRecipe",
        ),
        "tests/audits/Audit.lean": tuple(row[1] for row in SPLITS) + (NEW_ENCLOSURES,),
    }
    for name, modules in additions.items():
        path = root / name
        text = path.read_text()
        position = text.index("import ")
        # Insert ordinary proof-only imports before the existing import command.
        position = text.rfind("\n", 0, position) + 1
        missing = [module for module in modules if "import " + module not in text]
        text = (
            text[:position]
            + "".join(f"import {m}\n" for m in missing)
            + text[position:]
        )
        if name == "VerifiedLmfdb/Tactic/CertifyECInvariants.lean":
            text = text.replace(
                "\nimport VerifiedLmfdb.Verification.Support.SerreRecipe",
                "\n-- Generated Serre certificates use this theorem in the caller's environment.\n"
                "public import VerifiedLmfdb.Verification.Support.SerreRecipe",
            )
        if not text.startswith("/-"):
            text = HEADER + text
        path.write_text(text)


def main() -> None:
    """Split specification proof companions into Verification (#130 G3)."""
    migrate(checkout())
    print("Moved enclosure proofs and split three specification companions (#130 G3).")
