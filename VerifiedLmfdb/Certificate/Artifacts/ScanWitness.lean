/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Numerical.Intervals

/-! Finite mathematical witness predicate for ordered derivative boxes. -/

@[expose] public section

namespace VerifiedLmfdb

/-- All boxes before the selected rank are singleton zero, and the selected
box is valid and excludes zero. -/
inductive Witness : List Box → Nat → Prop
  | here {b bs} : b.valid = true → b.excludesZero = true → Witness (b :: bs) 0
  | next {b bs n} : b.valid = true → b.isZero = true → Witness bs n →
      Witness (b :: bs) (n + 1)

end VerifiedLmfdb
