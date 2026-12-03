"""Reapply the approved #130 G4 numerical primitive migration after rebasing."""

import re
import subprocess
from pathlib import Path

from verified_lmfdb.lean.move_certificate_builders import HEADER, module_path
from verified_lmfdb.lean.move_proof_companions import extract
from verified_lmfdb.paths import checkout

MOVES = {
    f"VerifiedLmfdb.Certificate.Numerical.{name}": f"VerifiedLmfdb.Numerics.{name}"
    for name in ("Intervals", "Precision", "CoefficientDefinitions")
}
PATTERN = re.compile(
    r"(?<![\w'.])(" + "|".join(re.escape(old) for old in MOVES) + r")(?![\w'.])"
)


def split(
    root: Path,
    source_module: str,
    target_module: str,
    start: str,
    stop: str,
    imports: str,
    title: str,
) -> None:
    """Extract one exact source region; never overwrite an existing destination."""
    source = module_path(root, source_module)
    target = module_path(root, target_module)
    text = source.read_text()
    if target.exists():
        if start in text:
            raise SystemExit(f"Both copies exist for {target_module}; reconcile first")
        return
    text, region = extract(text, start, stop)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(
        HEADER
        + f"module\n\n{imports}\n\n/-! {title} -/\n\n"
        + "@[expose] public section\n\nnamespace VerifiedLmfdb\n\n"
        + region
        + "end VerifiedLmfdb\n"
    )
    source.write_text(text)


def add_import(root: Path, name: str, module: str, public: bool = False) -> None:
    """Add a missing direct import while retaining the project source header."""
    path = root / name
    text = path.read_text()
    if "import " + module not in text:
        position = text.rfind("\n", 0, text.index("import ")) + 1
        text = (
            text[:position]
            + ("public " if public else "")
            + f"import {module}\n"
            + text[position:]
        )
    if not text.startswith("/-"):
        text = HEADER + text
    path.write_text(text)


def format_derivative_headers(text: str) -> str:
    """Normalize two existing arithmetic statements without editing proof tokens."""
    for name in ("derivativeInfiniteTail_correct", "derivativePayload_contains"):
        first = text.index("theorem " + name)
        last = text.index(":= by", first)
        header = text[first:last]
        if '"' in header:
            raise SystemExit(
                "Reconcile the edited derivative statement before formatting"
            )
        header = re.sub(r"(?<=[\w).'])\s*([+*/^\-])\s*(?=[\w(])", r" \1 ", header)
        header = re.sub(r",(?!\s)", ", ", header)
        header = header.replace(
            "      (fun j => (a (j + 1) : ℝ) * Real.exp",
            "      (fun j => (a (j + 1) : ℝ) *\n        Real.exp",
        )
        text = text[:first] + header + text[last:]
    return text


def migrate(root: Path) -> None:
    """Move numerical computation and split generic data/proofs from certificates."""
    split(
        root,
        "VerifiedLmfdb.Certificate.Witnesses.InputData",
        "VerifiedLmfdb.Numerics.InputData",
        "/-- Closed rational rectangle",
        "/-- An exact rational interpretation",
        "public import Mathlib.Data.Rat.Defs",
        "Shared exact numerical input data, independent of certificate records.",
    )
    add_import(
        root,
        "VerifiedLmfdb/Certificate/Witnesses/InputData.lean",
        "VerifiedLmfdb.Numerics.InputData",
        public=True,
    )
    split(
        root,
        "VerifiedLmfdb.Certificate.Analytic.EnclosurePredicates",
        "VerifiedLmfdb.Numerics.BoxPredicates",
        "/-- A complex value lies in a box",
        "/-- Every box in the list",
        "public import VerifiedLmfdb.Numerics.InputData\n"
        "public import Mathlib.Basic.Complex.Basic",
        "Exact coordinate-rectangle semantics for complex numerical enclosures.",
    )
    split(
        root,
        "VerifiedLmfdb.Verification.Support.Enclosures",
        "VerifiedLmfdb.Numerics.BoxSound",
        "/-- A singleton-zero rectangle",
        "/-- A finite box witness",
        "public import VerifiedLmfdb.Numerics.Intervals\n"
        "public import VerifiedLmfdb.Numerics.BoxPredicates\n"
        "import Mathlib.Data.Rat.Cast.Order\nimport Mathlib.Tactic",
        "Generic exact zero/nonzero soundness for rational rectangles.",
    )
    for old, new in MOVES.items():
        source, target = module_path(root, old), module_path(root, new)
        if source.exists() and target.exists():
            raise SystemExit(f"Both {old} and {new} exist; reconcile first")
        if source.exists():
            source.rename(target)
        if not target.exists():
            raise SystemExit(f"No source for {new}; check the branch and base")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
    paths = {root / name for name in tracked.split("\0") if name}
    paths |= {module_path(root, new) for new in MOVES.values()}
    for path in sorted(paths):
        if not path.is_file() or path.resolve() == Path(__file__).resolve():
            continue
        if path.suffix not in (".lean", ".toml") and path.name != "Makefile":
            continue
        text = PATTERN.sub(lambda match: MOVES[match[0]], path.read_text())
        if path in {module_path(root, MOVES[old]) for old in MOVES}:
            text = text.replace(
                "VerifiedLmfdb.Certificate.Witnesses.InputData",
                "VerifiedLmfdb.Numerics.InputData",
            )
        if path == root / "VerifiedLmfdb/Certificate/Analytic/EnclosurePredicates.lean":
            text = text.replace(
                "VerifiedLmfdb.Certificate.Witnesses.InputData",
                "VerifiedLmfdb.Numerics.BoxPredicates",
            )
        if path == root / "VerifiedLmfdb/EllipticCurve/Arithmetic.lean":
            text = text.replace(
                "VerifiedLmfdb.Certificate.Support.WeierstrassInstances",
                "Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass",
            )
            if not text.startswith("/-"):
                text = HEADER + text
        if path == root / "VerifiedLmfdb/Numerics/RationalExp.lean":
            text = text.replace(
                "public import VerifiedLmfdb.Analytic",
                "import Mathlib.Data.Rat.Cast.Order",
            )
            if (
                "# Correctness bounds for exact rational exponential intervals"
                not in text
            ):
                text = text.replace(
                    "\n@[expose] public section",
                    "\n/-! # Correctness bounds for exact rational exponential intervals -/\n\n"
                    "@[expose] public section",
                )
            text = text.replace(
                "\n\ntheorem rationalExpBounds_correct",
                "\n\n/-- The rational exponential endpoints enclose every real argument between the bounds. -/\n"
                "theorem rationalExpBounds_correct",
            ).replace(
                "\n\ntheorem rationalWeightedBounds_correct",
                "\n\n/-- Multiplication by a signed rational coefficient preserves the outward enclosure. -/\n"
                "theorem rationalWeightedBounds_correct",
            )
            if not text.startswith("/-"):
                text = HEADER + text
        if path == root / "VerifiedLmfdb/EllipticCurve/Derivative.lean":
            text = text.replace("module\npublic import", "module\n\npublic import")
            if "# Soundness of exact first-derivative payload bounds" not in text:
                text = text.replace(
                    "\n@[expose] public section",
                    "\n\n/-! # Soundness of exact first-derivative payload bounds -/\n\n"
                    "@[expose] public section",
                )
            text = text.replace(
                "\n\ntheorem derivativeInfiniteTail_correct",
                "\n\n/-- A successful tail evaluation returns its exact positivity constraints and formula. -/\n"
                "theorem derivativeInfiniteTail_correct",
            ).replace("simp [Set.mem_Icc]", "simp")
            text = text.replace(
                "    r.policy.precisionBits r.stepsPerUnit r.cutoff r.finite alpha f hs ha ha0 hc' hb hf hi hcut.le hfinite",
                "    r.policy.precisionBits r.stepsPerUnit r.cutoff r.finite alpha f hs ha ha0 hc'\n"
                "    hb hf hi hcut.le hfinite",
            ).replace(
                "  let Q : Rat := (rationalExpBounds (-r.alphaLo*r.cutoff) (-r.alphaLo*r.cutoff) r.policy.precisionBits).2",
                "  let Q : Rat :=\n"
                "    (rationalExpBounds (-r.alphaLo*r.cutoff) (-r.alphaLo*r.cutoff) r.policy.precisionBits).2",
            )
            text = format_derivative_headers(text)
        if path == root / "VerifiedLmfdb/Verification/Support/Enclosures.lean":
            text = text.replace("import Mathlib.Data.Rat.Cast.Order\n", "")
        if path in {
            root / "VerifiedLmfdb/EllipticCurve/Central.lean",
            root / "VerifiedLmfdb/Verification/DerivativeEvaluator.lean",
        }:
            text = text.replace(
                "VerifiedLmfdb.Verification.Support.Enclosures",
                "VerifiedLmfdb.Numerics.BoxSound",
            )
        if path == root / "tests/consumers/RawWitnessImports.lean":
            text = text.replace(
                "  let equationInstances := `VerifiedLmfdb.Certificate.Support.WeierstrassInstances",
                "  -- Shared rectangle/precision inputs are also an isolated data-only adapter.\n"
                "  let dataAdapters := #[`VerifiedLmfdb.Certificate.Support.WeierstrassInstances,\n"
                "    `VerifiedLmfdb.Numerics.InputData]",
            ).replace("mod != equationInstances", "!dataAdapters.contains mod")
            text = text.replace(
                "    if (`VerifiedLmfdb).isPrefixOf mod && !witnesses.isPrefixOf mod && !dataAdapters.contains mod then",
                "    if (`VerifiedLmfdb).isPrefixOf mod && !witnesses.isPrefixOf mod &&\n"
                "        !dataAdapters.contains mod then",
            )
            if not text.startswith("/-"):
                text = HEADER + text
        if path == root / "tests/consumers/WitnessLayout.lean":
            text = text.replace(
                "  for path in ← dir.walkDir do",
                "  let files ← dir.walkDir\n"
                '  for path in files.push "VerifiedLmfdb/Numerics/InputData.lean" do',
            )
            if not text.startswith("/-"):
                text = HEADER + text
        path.write_text(text)
    for name in (
        "VerifiedLmfdb/Verification/Support/Enclosures.lean",
        "tests/audits/Audit.lean",
        "tests/consumers/CertificateProofCompanions.lean",
    ):
        add_import(root, name, "VerifiedLmfdb.Numerics.BoxSound")
    add_import(
        root,
        "VerifiedLmfdb/EllipticCurve/Derivative.lean",
        "VerifiedLmfdb.Numerics.BoxPredicates",
        public=True,
    )
    doc = root / "docs/NUMERICAL_RANK.md"
    doc.write_text(
        doc.read_text().replace(
            "VerifiedLmfdb/Certificate/Numerical/Precision.lean",
            "VerifiedLmfdb/Numerics/Precision.lean",
        )
    )


def main() -> None:
    """Move shared numerical primitives into Numerics (#130 G4)."""
    migrate(checkout())
    print("Moved numerical primitives, shared input types and generic Box soundness.")
