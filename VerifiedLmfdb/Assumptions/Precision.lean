/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.Assumptions

/-! Explicit curve-specific hypotheses for upgrading numerical smallness. -/

public section

export VerifiedLmfdb.Assumptions (
  instReprCurvePrecisionClaim instDecidableEqCurvePrecisionClaim
)
