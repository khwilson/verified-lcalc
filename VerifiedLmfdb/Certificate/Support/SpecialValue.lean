/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.Analytic

/-! # Compatibility path for special-value facts -/

public section

export VerifiedLmfdb (
  instReprSpecialLValueClaim instDecidableEqSpecialLValueClaim
)
