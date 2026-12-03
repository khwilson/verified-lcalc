/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Witnesses.InputData
public import VerifiedLmfdb.Certificate.Numerical.Intervals
public import VerifiedLmfdb.Certificate.Numerical.Precision
public import VerifiedLmfdb.Certificate.Support.WeierstrassInstances

/-! Compatibility imports for numerical output records. -/

public section

export VerifiedLmfdb.EllipticCurve (
  instReprCentralResult instDecidableEqCentralResult
  instReprDerivativeResult instDecidableEqDerivativeResult
)
