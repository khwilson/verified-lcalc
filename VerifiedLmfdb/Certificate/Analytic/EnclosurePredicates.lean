/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.BoxPredicates
public import Mathlib.Basic.Complex.Basic

/-! Exact coordinate-rectangle semantics used by analytic witness structures. -/

@[expose] public section

namespace VerifiedLmfdb

/-- Every box in the list encloses the matching value of a sequence. -/
def Encloses : List Box → (ℕ → ℂ) → Prop
  | [], _ => True
  | b :: bs, a => b.Contains (a 0) ∧ Encloses bs (fun k => a (k + 1))

end VerifiedLmfdb
