/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.InputData

/-! # Compatibility path for finite reduction transcripts -/

public section

export VerifiedLmfdb.EllipticCurve (
  instReprMinimalityWitness instDecidableEqMinimalityWitness
  instReprTateWitness instDecidableEqTateWitness
  instReprWildData instDecidableEqWildData
)
