/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Upstream.TauCeti.PointCount
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum

/-! # Finite point counts using Euler's criterion in odd characteristic -/

@[expose] public section

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Euler's criterion counts square roots in an odd finite field using one power,
rather than an enumeration of every potential root. -/
def squareRootCountOdd (a : F) : Nat :=
  if a = 0 then 1 else if npowBinRec (Fintype.card F / 2) a = 1 then 2 else 0

omit [Fintype F] [DecidableEq F] in
private theorem binPow_eq_pow (n : Nat) (a : F) : npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem squareRootCountOdd_eq_quadraticChar (hF : ringChar F ≠ 2) (a : F) :
    (squareRootCountOdd a : ℤ) = quadraticChar F a + 1 := by
  classical
  by_cases ha : a = 0
  · simp [squareRootCountOdd, ha]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF ha]
    simp only [squareRootCountOdd, binPow_eq_pow, ha, ↓reduceIte]
    split <;> simp_all

theorem squareRootCountOdd_correct (hF : ringChar F ≠ 2) (a : F) :
    squareRootCountOdd a = Fintype.card {y : F // y ^ 2 = a} := by
  classical
  apply Int.ofNat_injective
  change (squareRootCountOdd a : ℤ) = (Fintype.card {y : F // y ^ 2 = a} : ℤ)
  rw [squareRootCountOdd_eq_quadraticChar hF, ← quadraticChar_card_sqrts hF]
  simp [Set.toFinset_ofPred, Fintype.card_subtype]

/-- Count the fibers of a Weierstrass equation by completing the square.
Only the x coordinate is enumerated; characteristic two uses the general API. -/
def pointCountOddFinite (W : WeierstrassCurve F) : Nat :=
  (∑ x : F, squareRootCountOdd
    ((W.a₁*x+W.a₃)^2 + 4*(x^3+W.a₂*x^2+W.a₄*x+W.a₆))) + 1

theorem pointCountOddFinite_correct (W : WeierstrassCurve F) (hF : ringChar F ≠ 2) :
    W.pointCountOddFinite = W.pointCountFinite := by
  classical
  have heval (x : F) :
      (W.a₁ * x + W.a₃) ^ 2 + 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
        W.Ψ₂Sq.eval x := by
    simp [Ψ₂Sq, b₂, b₄, b₆]
    ring
  apply Int.ofNat_injective
  change (W.pointCountOddFinite : ℤ) = (W.pointCountFinite : ℤ)
  rw [pointCountFinite_eq_pointCount, W.pointCount_eq_card_add_sum_quadraticChar hF]
  simp only [pointCountOddFinite, heval, Nat.cast_add, Nat.cast_sum, Nat.cast_one,
    squareRootCountOdd_eq_quadraticChar hF, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end WeierstrassCurve
