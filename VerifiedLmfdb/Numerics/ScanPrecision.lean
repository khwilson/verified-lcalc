/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Numerics.Intervals
public import VerifiedLmfdb.Numerics.Precision
public import VerifiedLmfdb.Numerics.Scan

/-! # Precision cutoffs for exact rational boxes -/

@[expose] public section

namespace VerifiedLmfdb

/-- The entire rectangle, not just its midpoint, lies inside the coordinatewise
cutoff. Invalid rectangles and negative cutoffs cannot pass. -/
def Box.withinCutoff (b : Box) (eps : Rat) : Bool :=
  decide (0 ≤ eps ∧ b.reLo ≤ b.reHi ∧ b.imLo ≤ b.imHi ∧
    -eps ≤ b.reLo ∧ b.reHi ≤ eps ∧ -eps ≤ b.imLo ∧ b.imHi ≤ eps)

/-- The cutoff test checks that the endpoints are ordered and lie between the two cutoff bounds.
-/
theorem Box.withinCutoff_correct (b : Box) (eps : Rat) :
    b.withinCutoff eps = true ↔
      0 ≤ eps ∧ b.reLo ≤ b.reHi ∧ b.imLo ≤ b.imHi ∧
        -eps ≤ b.reLo ∧ b.reHi ≤ eps ∧ -eps ≤ b.imLo ∧ b.imHi ≤ eps := by
  simp [withinCutoff]

end VerifiedLmfdb
