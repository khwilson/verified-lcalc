/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.Algebraic

/-! # Compatibility path for regulator facts -/

public section

export VerifiedLmfdb (
  instReprRegulatorClaim instDecidableEqRegulatorClaim
)
