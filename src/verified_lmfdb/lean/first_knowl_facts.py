"""Reapply #175's first knowl-keyed Fact migration after a rebase."""

import re
import subprocess
from pathlib import Path

from verified_lmfdb.paths import checkout

FACTS = """\
/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.EllipticCurve.Tate.PotentialGoodReductionSpec
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-! # Knowl-keyed checked facts

Each record contains the reported data and one `correct` field about the indexed curve.
The first migration group covers `ec.discriminant`, `ec.semistable` and four column-named
outputs without a dedicated curve-page knowl in the pinned LMFDB templates. Coefficient lists
certify supplied indices; they assert neither primality nor completeness of prime support.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve

/-- The absolute discriminant of a checked globally minimal equation (`ec.discriminant`). -/
structure DiscriminantFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The absolute minimal discriminant. -/
  value : ℕ
  /-- The equation is globally minimal and its absolute discriminant is the reported value. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ curve.Δ.natAbs = value

/-- The truth value of semistability of the rational curve (`ec.semistable`). -/
structure SemistableFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- Whether the curve has everywhere good or multiplicative reduction. -/
  value : Bool
  /-- Equivalence with the intrinsic semistability predicate. -/
  correct : IsSemistable (𝓞 ℚ) (curve.baseChange ℚ) ↔ value = true

/-- Squarefreeness of a globally minimal equation's absolute discriminant (`squarefree_disc`). -/
structure SquarefreeDiscriminantFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] where
  /-- The reported squarefreeness value. -/
  value : Bool
  /-- Global minimality and equivalence with squarefreeness of the absolute discriminant. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧
    (Squarefree curve.Δ.natAbs ↔ value = true)

/-- Potential good reduction at every rational prime (`potential_good_reduction`). -/
structure PotentialGoodReductionFact (curve : WeierstrassCurve ℤ) where
  /-- Whether the curve acquires good reduction at every rational prime. -/
  value : Bool
  /-- Equivalence with potential good reduction over every rational p-adic field. -/
  correct : HasEverywherePotentialGoodReduction (curve.baseChange ℚ) ↔ value = true

/-- Actual rational L-function coefficients at the supplied indices (`aplist`).
This partial evidence makes no assertion that the indices exhaust any prime interval. -/
structure PrimeCoefficientsFact (curve : WeierstrassCurve ℤ) where
  /-- Supplied index/coefficient pairs, in the submitted order. -/
  rows : List (ℕ × ℤ)
  /-- Every supplied pair agrees with the actual arithmetic L-function. -/
  correct : ∀ (p : ℕ) (a : ℤ), (p, a) ∈ rows → (curve.baseChange ℚ).LFunction p = a

/-- Consecutive actual rational L-function coefficients starting at one (`anlist`). -/
structure DirichletCoefficientsFact (curve : WeierstrassCurve ℤ) where
  /-- Consecutive values starting at a₁; the native a₀ sentinel is not included. -/
  values : List ℤ
  /-- The supplied vector is the actual coefficient vector on these consecutive indices. -/
  correct : (List.range values.length).map (fun n => (curve.baseChange ℚ).LFunction (n + 1)) =
    values

end VerifiedLmfdb
"""

WITNESSES = """\

@[expose] public section

namespace VerifiedLmfdb

/-- A claimed absolute minimal discriminant (`ec.discriminant`).
Global minimality and the value equality must be verified before constructing a Fact. -/
structure DiscriminantWitness where
  /-- Proposed absolute minimal discriminant. -/
  value : ℕ
  deriving Repr, DecidableEq

/-- A claimed semistability value (`ec.semistable`), with no validity assertion. -/
structure SemistableWitness where
  /-- Proposed truth value of semistability. -/
  value : Bool
  deriving Repr, DecidableEq

/-- A proposed squarefreeness value for the minimal discriminant (`squarefree_disc`). -/
structure SquarefreeDiscriminantWitness where
  /-- Proposed truth value; the checker separately establishes model minimality. -/
  value : Bool
  deriving Repr, DecidableEq

/-- A proposed everywhere-potential-good-reduction value (`potential_good_reduction`). -/
structure PotentialGoodReductionWitness where
  /-- Proposed truth value of potential good reduction at every rational prime. -/
  value : Bool
  deriving Repr, DecidableEq

/-- Supplied arithmetic coefficients at selected indices (`aplist`). -/
structure PrimeCoefficientsWitness where
  /-- Proposed index/coefficient pairs; no completeness or primality claim is implicit. -/
  rows : List (ℕ × ℤ)
  deriving Repr, DecidableEq

/-- Supplied consecutive arithmetic coefficients starting at one (`anlist`). -/
structure DirichletCoefficientsWitness where
  /-- Proposed values beginning with a₁, after validating the JSON a₀ sentinel. -/
  values : List ℤ
  deriving Repr, DecidableEq

end VerifiedLmfdb
"""

VERIFICATION = """\
/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import VerifiedLmfdb.Certificate.Witnesses

/-! # Package checked knowl witnesses

The raw Lean/JSON submission remains the compatibility adapter during the staged migration.
These constructors take the per-knowl claim and its already checked mathematical proof.
They perform no search and cannot turn an unchecked claim into a Fact.
-/

@[expose] public section

namespace VerifiedLmfdb

open EllipticCurve NumberField WeierstrassCurve

/-- Retain the supplied Discriminant claim only with its exact checked conclusion. -/
def DiscriminantWitness.toFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (w : DiscriminantWitness)
    (h : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ curve.Δ.natAbs = w.value) :
    DiscriminantFact curve := ⟨w.value, h⟩

/-- Retain the supplied Semistable claim only with its exact checked conclusion. -/
def SemistableWitness.toFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (w : SemistableWitness)
    (h : IsSemistable (𝓞 ℚ) (curve.baseChange ℚ) ↔ w.value = true) :
    SemistableFact curve := ⟨w.value, h⟩

/-- Retain the supplied SquarefreeDiscriminant claim only with its exact checked conclusion. -/
def SquarefreeDiscriminantWitness.toFact {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (w : SquarefreeDiscriminantWitness)
    (h : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧
      (Squarefree curve.Δ.natAbs ↔ w.value = true)) :
    SquarefreeDiscriminantFact curve := ⟨w.value, h⟩

/-- Retain the supplied PotentialGoodReduction claim only with its exact checked conclusion. -/
def PotentialGoodReductionWitness.toFact {curve : WeierstrassCurve ℤ}
    (w : PotentialGoodReductionWitness)
    (h : HasEverywherePotentialGoodReduction (curve.baseChange ℚ) ↔ w.value = true) :
    PotentialGoodReductionFact curve := ⟨w.value, h⟩

/-- Retain the supplied PrimeCoefficients claim only with its exact checked conclusion. -/
def PrimeCoefficientsWitness.toFact {curve : WeierstrassCurve ℤ}
    (w : PrimeCoefficientsWitness)
    (h : ∀ (p : ℕ) (a : ℤ), (p, a) ∈ w.rows → (curve.baseChange ℚ).LFunction p = a) :
    PrimeCoefficientsFact curve := ⟨w.rows, h⟩

/-- Retain the supplied DirichletCoefficients claim only with its exact checked conclusion. -/
def DirichletCoefficientsWitness.toFact {curve : WeierstrassCurve ℤ}
    (w : DirichletCoefficientsWitness)
    (h : (List.range w.values.length).map (fun n => (curve.baseChange ℚ).LFunction (n + 1)) =
      w.values) :
    DirichletCoefficientsFact curve := ⟨w.values, h⟩

end VerifiedLmfdb
"""

FINITE_FIELDS = [
    (
        "  minimalDiscriminantAbs : Option { d : ℕ //\n    IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ) ∧ curve.Δ.natAbs = d } := none",
        "  minimalDiscriminantAbs : Option (DiscriminantFact curve) := none",
    ),
    (
        "  semistable : Option { b : Bool //\n    IsSemistable (𝓞 ℚ) (curve.baseChange ℚ) ↔ b = true } := none",
        "  semistable : Option (SemistableFact curve) := none",
    ),
    (
        "  squarefreeDiscriminant : Option { b : Bool // Squarefree curve.Δ.natAbs ↔ b = true } := none",
        "  squarefreeDiscriminant : Option (SquarefreeDiscriminantFact curve) := none",
    ),
    (
        "  potentialGoodReduction : Option { b : Bool //\n    HasEverywherePotentialGoodReduction (curve.baseChange ℚ) ↔ b = true } := none",
        "  potentialGoodReduction : Option (PotentialGoodReductionFact curve) := none",
    ),
    (
        "  primeCoefficients : Option { rows : List (ℕ × ℤ) //\n    ∀ (p : ℕ) (a : ℤ), (p, a) ∈ rows → (curve.baseChange ℚ).LFunction p = a } := none",
        "  primeCoefficients : Option (PrimeCoefficientsFact curve) := none",
    ),
    (
        "  dirichletCoefficients : Option { values : List ℤ //\n    (List.range values.length).map (fun n => (curve.baseChange ℚ).LFunction (n + 1)) =\n      values } := none",
        "  dirichletCoefficients : Option (DirichletCoefficientsFact curve) := none",
    ),
]


INSERTION_CONTEXTS = {
    (
        "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
        "public import VerifiedLmfdb.Upstream.AdelicImages",
    ): "module\n\n",
    (
        "VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean",
        "  /-- Checked ring-valued invariants about the fixed equation. -/",
    ): "  nonsingular : curve.Δ ≠ 0\n",
    (
        "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
        "  let specialized : Array (Name × TSyntax `term) := #[",
    ): "  else `({})\n",
    (
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "public import VerifiedLmfdb.Verification.Support.Arithmetic",
    ): "module\n\n",
    (
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "private def modularFactsTerm",
    ): "private def simpleArithmeticFact (base value proof : Name) : CommandElabM (TSyntax `term) := do\n  if (← getEnv).contains (base ++ proof) then\n    `(some ⟨$(rootIdent (base ++ value)), $(rootIdent (base ++ proof))⟩)\n  else\n    `(none)\n\n",
}


def replace_once(text: str, old: str, new: str, path: Path) -> str:
    """Accept exactly the original region or the already migrated region."""
    if old in new:
        raise ValueError("Insertion patches must consume context on both sides")
    if new in text:
        if text.count(new) != 1:
            raise SystemExit(f"Ambiguous migrated region in {path}")
        return text
    if text.count(old) != 1:
        raise SystemExit(
            f"Edited or ambiguous migration region in {path}; reconcile before migrating"
        )
    return text.replace(old, new, 1)


def migrate(root: Path) -> None:
    """Plan all guarded updates, then write the independently reviewable migration."""
    pending = {
        path: path.read_text()
        for path in root.rglob("*.lean")
        if ".lake" not in path.parts and ".venv" not in path.parts
    }
    for relative in ["docs/CERTIFY_EC.md", "docs/CERTIFICATE_CONTRACT_LAYOUT.md"]:
        path = root / relative
        if path.exists():
            pending[path] = path.read_text()
    invariants = pending[root / "VerifiedLmfdb/Certificate/Witnesses/Invariants.lean"]
    if "structure DiscriminantWitness (R : Type*)" in invariants:
        for path, text in pending.items():
            pending[path] = re.sub(
                r"\bDiscriminantWitness\b", "EquationDiscriminantWitness", text
            )
    elif "structure EquationDiscriminantWitness (R : Type*)" not in invariants:
        raise SystemExit("Edited generic equation witness; reconcile before migrating")

    def replace(relative: str, old: str, new: str) -> None:
        path = root / relative
        if old in new:
            context = INSERTION_CONTEXTS[(relative, old)]
            old, new = context + old, context + new
        pending[path] = replace_once(pending[path], old, new, path)

    def create(relative: str, source: str) -> None:
        path = root / relative
        if path.exists() and path.read_text() != source:
            raise SystemExit(f"Edited new module {path}; reconcile before migrating")
        pending[path] = source

    # Restore the new per-knowl name on reruns; only the legacy generic type is renamed.
    umbrella = root / "VerifiedLmfdb/Certificate/Witnesses.lean"
    if WITNESSES in umbrella.read_text():
        pending[umbrella] = umbrella.read_text()
    elif re.search(
        r"(?m)^(?:@\[|(?:structure|inductive|namespace|def|theorem|axiom|opaque|section|public section)\b)",
        umbrella.read_text(),
    ):
        raise SystemExit("Edited knowl Witness definitions; reconcile before migrating")
    else:
        pending[umbrella] += WITNESSES
    replace(
        "VerifiedLmfdb/Verification/Support/CurveProofs.lean",
        "def EquationDiscriminantWitness.toProofs {R : Type*} [CommRing R] (w : EquationDiscriminantWitness R) :",
        "def EquationDiscriminantWitness.toProofs {R : Type*} [CommRing R]\n    (w : EquationDiscriminantWitness R) :",
    )
    create("VerifiedLmfdb/Certificate/Facts.lean", FACTS)
    create("VerifiedLmfdb/Verification/KnowlFacts.lean", VERIFICATION)
    for old, new in FINITE_FIELDS:
        replace("VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean", old, new)
    replace(
        "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
        "public import VerifiedLmfdb.Upstream.AdelicImages",
        "public import VerifiedLmfdb.Certificate.Facts\npublic import VerifiedLmfdb.Upstream.AdelicImages",
    )
    replace(
        "VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean",
        "  /-- Checked ring-valued invariants about the fixed equation. -/",
        "  /-- Absolute minimal discriminant (`ec.discriminant`). -/\n  discriminant : Option (DiscriminantFact curve) := none\n  /-- Intrinsic semistability (`ec.semistable`). -/\n  semistable : Option (SemistableFact curve) := none\n  /-- Squarefreeness of the checked minimal equation's discriminant. -/\n  squarefreeDiscriminant : Option (SquarefreeDiscriminantFact curve) := none\n  /-- Potential good reduction at every rational prime. -/\n  potentialGoodReduction : Option (PotentialGoodReductionFact curve) := none\n  /-- Exact coefficients at the supplied indices, with no completeness claim. -/\n  primeCoefficients : Option (PrimeCoefficientsFact curve) := none\n  /-- Exact consecutive L-function coefficients starting at one. -/\n  dirichletCoefficients : Option (DirichletCoefficientsFact curve) := none\n  /-- Checked ring-valued invariants about the fixed equation. -/",
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        "[arith, minimalModel, vl[`MinimalModelArithmeticFacts.minimalDiscriminantAbs]]",
        "[vl[`EllipticCertificate.discriminant], vl[`DiscriminantFact.correct]]",
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        "[arith, minimalModel, vl[`MinimalModelArithmeticFacts.semistable]]",
        "[vl[`EllipticCertificate.semistable], vl[`SemistableFact.correct]]",
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        "[arith, minimalModel, vl[`MinimalModelArithmeticFacts.squarefreeDiscriminant]]",
        "[vl[`EllipticCertificate.squarefreeDiscriminant], vl[`SquarefreeDiscriminantFact.correct]]",
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        "[arith, vl[`ArithmeticFacts.potentialGoodReduction]]",
        "[vl[`EllipticCertificate.potentialGoodReduction], vl[`PotentialGoodReductionFact.correct]]",
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        '[arith, vl[`ArithmeticFacts.primeCoefficients]]\n      "Prime coefficients of the curve with checked local minimality at the given indices."',
        '[vl[`EllipticCertificate.primeCoefficients], vl[`PrimeCoefficientsFact.correct]]\n      "Prime coefficients of the curve with checked local minimality at the given indices."',
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        '[arith, vl[`ArithmeticFacts.primeCoefficients]]\n      "Explicit prime-indexed coefficient pairs."',
        '[vl[`EllipticCertificate.primeCoefficients], vl[`PrimeCoefficientsFact.correct]]\n      "Explicit prime-indexed coefficient pairs."',
    )
    replace(
        "VerifiedLmfdb/Tactic/FieldCatalogue.lean",
        "[arith, vl[`ArithmeticFacts.dirichletCoefficients]]",
        "[vl[`EllipticCertificate.dirichletCoefficients], vl[`DirichletCoefficientsFact.correct]]",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
        "  let specialized : Array (Name × TSyntax `term) := #[",
        "  let arithmeticName := mkIdent (← liftCoreM <| mkFreshUserName `checkedArithmetic)\n  let specialized : Array (Name × TSyntax `term) := #[",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
        "(`rational, rational), (`algebraic, algebraic), (`arithmetic, arithmetic),",
        "(`rational, rational), (`algebraic, algebraic), (`arithmetic, ← `($arithmeticName)),\n    (`discriminant, ← `(($arithmeticName).minimalModel.bind (·.minimalDiscriminantAbs))),\n    (`semistable, ← `(($arithmeticName).minimalModel.bind (·.semistable))),\n    (`squarefreeDiscriminant, ←\n      `(($arithmeticName).minimalModel.bind (·.squarefreeDiscriminant))),\n    (`potentialGoodReduction, ← `(($arithmeticName).potentialGoodReduction)),\n    (`primeCoefficients, ← `(($arithmeticName).primeCoefficients)),\n    (`dirichletCoefficients, ← `(($arithmeticName).dirichletCoefficients)),",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
        "  let record ← `({ $fields:structInstField,* })",
        "  let record ← `(let $arithmeticName:ident : ArithmeticFacts $curve := $arithmetic\n    { $fields:structInstField,* })",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "public import VerifiedLmfdb.Verification.Support.Arithmetic",
        "public import VerifiedLmfdb.Verification.KnowlFacts\npublic import VerifiedLmfdb.Verification.Support.Arithmetic",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "private def modularFactsTerm",
        "private def knowlArithmeticFact (base value proof : Name) (constructor : Name) :\n    CommandElabM (TSyntax `term) := do\n  if (← getEnv).contains (base ++ proof) then\n    `(some ($(rootIdent constructor) ⟨$(rootIdent (base ++ value))⟩\n      $(rootIdent (base ++ proof))))\n  else\n    `(none)\n\nprivate def modularFactsTerm",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "simpleArithmeticFact base `claimed_minimal_discriminant_abs `minimal_discriminant_abs",
        "knowlArithmeticFact base `claimed_minimal_discriminant_abs `minimal_discriminant_abs\n    ``DiscriminantWitness.toFact",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "simpleArithmeticFact base `claimed_semistable `semistable",
        "knowlArithmeticFact base `claimed_semistable `semistable\n    ``SemistableWitness.toFact",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "simpleArithmeticFact base `claimed_potential_good_reduction `potential_good_reduction",
        "knowlArithmeticFact base `claimed_potential_good_reduction `potential_good_reduction\n    ``PotentialGoodReductionWitness.toFact",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "else simpleArithmeticFact base `claimed_dirichlet_coefficients `dirichlet_coefficients",
        "else\n    knowlArithmeticFact base `claimed_dirichlet_coefficients `dirichlet_coefficients\n      ``DirichletCoefficientsWitness.toFact",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "simpleArithmeticFact base\n    `claimed_squarefree_discriminant `squarefree_discriminant",
        "if env.contains (base ++ `squarefree_discriminant) then\n    `(some (SquarefreeDiscriminantWitness.toFact\n      ⟨$(rootIdent (base ++ `claimed_squarefree_discriminant))⟩\n      ⟨$hglobal, $(rootIdent (base ++ `squarefree_discriminant))⟩))\n  else `(none)",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "`(some ⟨($witness).primeCoefficients.getD [], $(rootIdent (base ++ `ap_correct))⟩)",
        "`(some (PrimeCoefficientsWitness.toFact ⟨($witness).primeCoefficients.getD []⟩\n      $(rootIdent (base ++ `ap_correct))))",
    )
    replace(
        "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
        "`(some ⟨($(rootIdent (base ++ `result))).coefficients,\n      $(rootIdent (base ++ `l_function_coefficients))⟩)",
        "`(some (DirichletCoefficientsWitness.toFact ⟨($(rootIdent (base ++ `result))).coefficients⟩\n      $(rootIdent (base ++ `l_function_coefficients))))",
    )
    replace(
        "tests/consumers/FieldCatalogue.lean",
        "  let specialized := #[`nonsingular, `equationFacts, `rational, `algebraic, `arithmetic,\n    `analytic, `torsion, `isogeny, `isogenyClass, `lmfdbCatalogue]",
        "  let specialized := #[`nonsingular, `equationFacts, `rational, `algebraic, `arithmetic,\n    `discriminant, `semistable, `squarefreeDiscriminant, `potentialGoodReduction,\n    `primeCoefficients, `dirichletCoefficients,\n    `analytic, `torsion, `isogeny, `isogenyClass, `lmfdbCatalogue]",
    )
    for relative in [
        "tests/consumers/CertifiedECConsumer.lean",
        "tests/consumers/LmfdbCI.lean",
        "tests/consumers/FixtureFieldCoverage.lean",
    ]:
        path = root / relative
        text = pending[path]
        text = re.sub(
            r"\.certificate\.arithmetic\.(primeCoefficients|dirichletCoefficients)",
            r".certificate.\1",
            text,
        )
        text = re.sub(
            r"(\.certificate\.(?:primeCoefficients|dirichletCoefficients)\.get \(by rfl\)\))\.property",
            r"\1.correct",
            text,
        )
        text = text.replace(
            ".certificate.primeCoefficients.map Subtype.val",
            ".certificate.primeCoefficients.map PrimeCoefficientsFact.rows",
        )
        if relative.endswith("FixtureFieldCoverage.lean"):
            text = text.replace("facts.val.length = 25", "facts.rows.length = 25")
            text = text.replace("∈ facts.val →", "∈ facts.rows →")
        pending[path] = text
    for path, text in pending.items():
        if not path.exists() or path.read_text() != text:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)


def main() -> None:
    """Migrate the first six knowl Facts, refusing changed source regions before writing."""
    checkout()
    root = Path(
        subprocess.check_output(
            ["git", "rev-parse", "--show-toplevel"], text=True
        ).strip()
    )
    migrate(root)
