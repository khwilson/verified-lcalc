/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.InputData
public import Mathlib.Basic.Complex.Basic

/-! Exact coordinate-rectangle semantics for complex numerical enclosures. -/

@[expose] public section

namespace VerifiedLmfdb

/-- A complex value lies in a box when both real coordinates lie in their
closed rational intervals. -/
def Box.Contains (b : Box) (z : ℂ) : Prop :=
  z.re ∈ Set.Icc (b.reLo : ℝ) (b.reHi : ℝ) ∧
    z.im ∈ Set.Icc (b.imLo : ℝ) (b.imHi : ℝ)

end VerifiedLmfdb
