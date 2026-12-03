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

/-- Checked global minimality of the indexed integral equation
(`ec.q.minimal_weierstrass_equation`). The equation is the indexed data. -/
structure GlobalMinimalityFact (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] : Type where
  /-- The equation is globally minimal over the rational integers. -/
  correct : IsGlobalMinimal (𝓞 ℚ) (curve.baseChange ℚ)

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
