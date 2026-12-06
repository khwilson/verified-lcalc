/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts

/-! # Exact discriminant checks from a shared global-minimality Fact -/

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
