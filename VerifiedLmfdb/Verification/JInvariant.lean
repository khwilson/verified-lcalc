/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
import Mathlib.RingTheory.Localization.Rat

/-! # Verify the exact rational j-invariant of an indexed integral equation -/

@[expose] public section

namespace VerifiedLmfdb

/-- Mathlib's actual j-invariant, evaluated by an exact rational formula. -/
theorem Certification.j_invariant_of_exact_formula (e : WeierstrassCurve ℤ)
    [(e.baseChange ℚ).IsElliptic] (q : Rat)
    (h : (e.c₄ : Rat) ^ 3 / (e.Δ : Rat) = q) : (e.baseChange ℚ).j = q := by
  rw [WeierstrassCurve.j_eq]
  simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_Δ, eq_intCast, map_intCast, div_eq_mul_inv, mul_comm] using h

/-- Build the typed fact from an already checked equality with the exact coefficient formula. -/
def JInvariantFact.ofCheckedFormula (curve : WeierstrassCurve ℤ)
    [(curve.baseChange ℚ).IsElliptic] (value : ℚ)
    (checkedValue : (curve.c₄ : ℚ) ^ 3 / (curve.Δ : ℚ) = value) : JInvariantFact curve :=
  ⟨value, Certification.j_invariant_of_exact_formula curve value checkedValue⟩

/-- Compare the submitted rational j-invariant with the exact coefficient formula. -/
def verifyJInvariant {curve : WeierstrassCurve ℤ} [(curve.baseChange ℚ).IsElliptic]
    (value : ℚ) : Except String (JInvariantFact curve) :=
  if h : (curve.c₄ : ℚ) ^ 3 / (curve.Δ : ℚ) = value then
    .ok (JInvariantFact.ofCheckedFormula curve value h)
  else .error "j-invariant does not match the equation"

end VerifiedLmfdb
