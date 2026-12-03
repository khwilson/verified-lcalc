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
