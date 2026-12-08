/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
import Mathlib.RingTheory.Localization.Rat

/-!
# Discriminant and j-invariant certification

## Exact discriminant checks from a shared global-minimality Fact

## Verify the exact rational j-invariant of an indexed integral equation
-/

@[expose] public section

namespace VerifiedLmfdb

/-- Construct a discriminant Fact from shared minimality and a proved formula evaluation. -/
def DiscriminantFact.ofMinimality {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve)
    (value : ℕ) (formula : curve.Δ.natAbs = value) : DiscriminantFact curve :=
  ⟨some value, none, ⟨fun _ hd => ⟨minimality.correct, formula.trans (Option.mem_some_iff.mp hd)⟩,
    fun _ hs => nomatch hs⟩⟩

/-- Construct sign evidence for the indexed equation from the proved sign formula. -/
def DiscriminantFact.ofSign {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (value : ℤ) (formula : curve.Δ.sign = value) :
    DiscriminantFact curve :=
  ⟨none, some value, And.intro (fun _ hd => nomatch hd)
    (fun _ hs => formula.trans (Option.mem_some_iff.mp hs))⟩

/-- Add checked sign evidence to a discriminant Fact without changing its absolute component. -/
def DiscriminantFact.withSign {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (fact : DiscriminantFact curve)
    (value : ℤ) (formula : curve.Δ.sign = value) : DiscriminantFact curve :=
  ⟨fact.absolute, some value, ⟨fact.correct.1,
    fun _ hs => formula.trans (Option.mem_some_iff.mp hs)⟩⟩

/-- Check the absolute discriminant formula using previously established global minimality. -/
def verifyDiscriminant {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (minimality : GlobalMinimalityFact curve) (value : ℕ) :
    Except String (DiscriminantFact curve) :=
  if h : curve.Δ.natAbs = value then
    .ok (DiscriminantFact.ofMinimality minimality value h)
  else .error "Absolute discriminant does not match the globally minimal equation"

end VerifiedLmfdb

end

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

end
