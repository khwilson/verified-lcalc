/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Rat.Defs

/-! # Integer quantities in rational elliptic-curve invariants -/

@[expose] public section

namespace VerifiedLmfdb.Certification

/-- The integer whose logarithm is the numerator of the modified Szpiro ratio. -/
abbrev modifiedSzpiroNumerator (curve : WeierstrassCurve ℤ) : ℕ :=
  max (curve.c₄.natAbs ^ 3) (curve.c₆.natAbs ^ 2)

end VerifiedLmfdb.Certification
