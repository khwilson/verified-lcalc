/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Verification.Support.EllipticWitness

/-! The moved witness helpers still expose the existing public witness names. -/

open VerifiedLmfdb

example {R : Type} [CommRing R] (curve : WeierstrassCurve R) : Type := EllipticProofs curve
example {R : Type} [CommRing R] : Type := EquationDiscriminantWitness R
example : Type := AbcQualityClaim

example (curve : WeierstrassCurve ℤ) [(curve.baseChange ℚ).IsElliptic] : Type :=
  IntegralCurveProofs curve
