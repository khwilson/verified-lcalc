/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.EllipticCurve.Correctness
public import VerifiedLmfdb.Verification.EllipticCurve.Euler
public import VerifiedLmfdbTests.Arithmetic.Examples

/-! # Point, trace and local-factor checks for the conductor-11 fixture -/

@[expose] public section
open VerifiedLmfdb

namespace VerifiedLmfdbTests.Fixtures.Curve11Arithmetic
open VerifiedLmfdb.EllipticCurve VerifiedLmfdb.EllipticCurve.Examples

/-- First real-curve arithmetic certificate: the actual mathlib point type has
five points over F₂. This is a point-count certificate, not an analytic rank. -/
theorem point_count_two :
    Nat.card (WeierstrassCurve.baseChange curve11 (ZMod 2)).toAffine.Point = 5 :=
  (analysePrime_sound curve11 2 ⟨2, 5, -2⟩ curve11_at_two).2.2.1.symm

/-- The corresponding good Euler factor is 1 + 2T + 2T². -/
theorem trace_two :
    (2 : Int) + 1 - Nat.card (WeierstrassCurve.baseChange curve11 (ZMod 2)).toAffine.Point = -2 :=
  (analysePrime_sound curve11 2 ⟨2, 5, -2⟩ curve11_at_two).2.2.2.symm

/-- The computed prime-power coefficients belong to Mathlib's inverse Euler polynomial. -/
theorem euler_factor_two (k : ℕ) :
    localCoefficient (-2) 2 k = PowerSeries.coeff k
      (PowerSeries.invOfUnit
        (1 - PowerSeries.C (-2 : Int) * PowerSeries.X +
          PowerSeries.C (2 : Int) * PowerSeries.X ^ 2) 1) :=
  localCoefficient_eq_coeff_invOfUnit (-2) 2 k

end VerifiedLmfdbTests.Fixtures.Curve11Arithmetic
