/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Artifacts.Contracts

/-! Proof companion for `VerifiedLmfdb.Certificate.Artifacts.Contracts` (#130 G3). -/

@[expose] public section

namespace VerifiedLmfdb.Artifacts

/-- The center implementation agrees with the documented case distinction. -/
theorem Subject.center_correct (s : Subject) :
    s.center = match s with
      | .monomial _ => 0
      | .ellipticCurve _ .arithmetic => 1
      | .ellipticCurve _ .unitary => 1 / 2 := by
  cases s with
  | monomial => rfl
  | ellipticCurve e n => cases n <;> rfl

end VerifiedLmfdb.Artifacts
