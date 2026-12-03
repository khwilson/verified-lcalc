"""Reapply the approved #130 G5 general mathematics / Fact companion split."""

import re
import subprocess
from pathlib import Path

from verified_lmfdb.lean.move_certificate_builders import HEADER, module_path
from verified_lmfdb.lean.move_proof_companions import extract
from verified_lmfdb.paths import checkout

GENERAL = "VerifiedLmfdb.Upstream.AdelicImages"
OLD_FACTS = "VerifiedLmfdb.Certificate.Support.GaloisImage"
FACTS = "VerifiedLmfdb.Verification.Support.GaloisImage"
OLD_INSTANCES = "VerifiedLmfdb.Certificate.Support.WeierstrassInstances"
INSTANCES = "VerifiedLmfdb.Upstream.WeierstrassInstances"
MOVES = {OLD_FACTS: FACTS, OLD_INSTANCES: INSTANCES}
REFERENCES = re.compile(
    r"(?<![\w'.])(" + "|".join(re.escape(old) for old in MOVES) + r")(?![\w'.])"
)
MIT = "-- SPDX-License-Identifier: MIT\n"


def specification(text: str, title: str) -> str:
    """Keep a specification file's data terms and remove its unused mathematical imports."""
    imports = (
        "Mathlib.Data.PNat.Defs",
        "Mathlib.Data.ZMod.QuotientRing",
        "Mathlib.NumberTheory.Padics.RingHoms",
        "TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup",
        "VerifiedLmfdb.Certificate.AdelicImageSpecs",
        "VerifiedLmfdb.Certificate.ResidualImageLabels",
    )
    for module in imports:
        text = text.replace(f"public import {module}\n", "")
    text = text.replace("open scoped MatrixGroups\nopen Matrix\n\n", "")
    if "import Mathlib.Data.Nat.Basic" not in text:
        text = text.replace(
            "module\n", "module\n\npublic import Mathlib.Data.Nat.Basic\n", 1
        )
    text = re.sub(r"/-![\s\S]*?-/", f"/-! {title} -/", text, count=1)
    return re.sub(r"\n{3,}", "\n\n", text)


def add_import(root: Path, file: str, module: str, comment: str = "") -> None:
    """Intentionally re-export an API used by data signatures or generated proof terms."""
    path = root / file
    text = path.read_text()
    if "import " + module not in text:
        position = text.rfind("\n", 0, text.index("import ")) + 1
        text = text[:position] + comment + f"public import {module}\n" + text[position:]
    path.write_text(text)


def migrate(root: Path) -> None:
    """Split general adelic mathematics from catalogue data and Fact projections."""
    target = module_path(root, GENERAL)
    adelic = module_path(root, "VerifiedLmfdb.Certificate.AdelicImageSpecs")
    catalogue = module_path(root, "VerifiedLmfdb.Certificate.ImageCatalogue")
    old_facts, facts = module_path(root, OLD_FACTS), module_path(root, FACTS)
    if target.exists() and (
        "/-- Give the padic ring" in adelic.read_text()
        or "/-- Integral-prime matrix reduction" in catalogue.read_text()
    ):
        raise SystemExit(
            "Both original and moved adelic definitions exist; reconcile first"
        )
    if old_facts.exists() and facts.exists():
        raise SystemExit(
            "Both Galois proof companions exist; reconcile before migrating"
        )
    if not target.exists():
        if not old_facts.exists():
            raise SystemExit("Missing original Galois helper module")
        adelic_text, definitions = extract(
            adelic.read_text(), "/-- Give the padic ring", "/-- The native incomplete"
        )
        catalogue_text, local = extract(
            catalogue.read_text(),
            "/-- Integral-prime matrix reduction",
            "/-- Selected representatives",
        )
        facts_text, proofs = extract(
            old_facts.read_text(),
            "private theorem padicGL_map_surjective",
            "/-- The genus recorded",
        )
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(
            HEADER + MIT + "module\n\n"
            "public import Mathlib.Data.PNat.Defs\n"
            "public import Mathlib.Data.ZMod.QuotientRing\n"
            "public import Mathlib.NumberTheory.Padics.RingHoms\n"
            "public import Mathlib.GroupTheory.Index\n"
            "public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup\n"
            "import TauCeti.NumberTheory.Padics.RingHoms\n"
            "import Mathlib.Tactic.Choose\n\n"
            "/-! # Integral adelic matrix groups and finite reduction\n\n"
            "The integral adelic group is the product of prime-adic GL₂ groups, with surjective\n"
            "CRT reduction at positive moduli. Its integral SL₂ pullbacks have effective projective images.\n"
            "Index and comap results require containment of the full reduction kernel.\n"
            "-/\n\n@[expose] public section\n\nnamespace VerifiedLmfdb\n\n"
            "open scoped MatrixGroups\nopen Matrix\n\n"
            + definitions
            + local
            + proofs
            + "end VerifiedLmfdb\n"
        )
        adelic.write_text(
            specification(adelic_text, "# Native incomplete adelic image labels")
        )
        catalogue.write_text(
            specification(
                catalogue_text, "# Native prime-adic and finite-image reference tables"
            )
        )
        facts.parent.mkdir(parents=True, exist_ok=True)
        facts.write_text(
            facts_text.replace("import TauCeti.NumberTheory.Padics.RingHoms\n", "")
        )
        old_facts.unlink()
    elif old_facts.exists() or not facts.exists():
        raise SystemExit(
            "Incomplete adelic split; reconcile the source and destinations"
        )
    original, instances = module_path(root, OLD_INSTANCES), module_path(root, INSTANCES)
    if original.exists() and instances.exists():
        raise SystemExit("Both Weierstrass instance modules exist; reconcile first")
    if original.exists():
        instances.parent.mkdir(parents=True, exist_ok=True)
        instances.write_text(
            original.read_text().replace("-/\nmodule", "-/\n" + MIT + "module", 1)
        )
        original.unlink()
    if not instances.exists():
        raise SystemExit("Missing Weierstrass instance module")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
    files = {root / name for name in tracked.split("\0") if name}
    files |= {target, facts, instances}
    for path in sorted(files):
        if not path.is_file() or path.resolve() == Path(__file__).resolve():
            continue
        if path.suffix not in (".lean", ".toml") and path.name != "Makefile":
            continue
        text = REFERENCES.sub(lambda match: MOVES[match[0]], path.read_text())
        path.write_text(text)
    add_import(root, "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean", GENERAL)
    add_import(
        root,
        "VerifiedLmfdb/Tactic/CertifyECGalois.lean",
        GENERAL,
        "-- Generated Galois certificates use these reduction theorems in the caller.\n",
    )


def main() -> None:
    """Move general adelic mathematics and curve instances to Upstream (#130 G5)."""
    migrate(checkout())
    print(
        "Moved general adelic mathematics, Fact projections and Weierstrass instances."
    )
