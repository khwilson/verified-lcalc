/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Upstream.TauCeti.TwoTorsionRoots
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Rat.Sqrt

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable

/-!
# Finite factorization checks for the two-division cubic

An irreducibility witness either supplies an odd prime at which the cubic has no root, or asks
for the exhaustive rational-root-theorem check.
-/

@[expose] public section

open Polynomial

namespace VerifiedLmfdb.ModTwoCubic

variable (W : WeierstrassCurve ℤ)

/-- Evaluate the two-division cubic after casting its integral coefficients. -/
def evaluate {R : Type*} [Ring R] (x : R) : R :=
  4 * x ^ 3 + (W.b₂ : R) * x ^ 2 + 2 * (W.b₄ : R) * x + (W.b₆ : R)

/-- The integral cubic, evaluated in the rationals, agrees with the division polynomial. -/
theorem eval_eq (x : ℚ) : (W.baseChange ℚ).Ψ₂Sq.eval x = evaluate W x := by
  rw [WeierstrassCurve.Ψ₂Sq_eq, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
  simp [evaluate, WeierstrassCurve.baseChange]

/-- Clear the denominator of `evaluate W (n / d)` by multiplying by `d³`. -/
def homogeneous {R : Type*} [Ring R] (n d : R) : R :=
  4 * n ^ 3 + (W.b₂ : R) * n ^ 2 * d + 2 * (W.b₄ : R) * n * d ^ 2 + (W.b₆ : R) * d ^ 3

private theorem rootDivisors {x : ℚ} (hx : (W.baseChange ℚ).Ψ₂Sq.IsRoot x) :
    x.num ∣ W.b₆ ∧ x.den ∣ 4 := by
  have h : aeval x W.Ψ₂Sq = 0 := by
    rw [aeval_def, ← eval_map, ← WeierstrassCurve.map_Ψ₂Sq]
    exact hx
  open IsFractionRing in
  have he : x = Rat.divInt (num ℤ x) (den ℤ x : ℤ) := by
    rw [Rat.divInt_eq_div]
    exact (mk'_num_den' ℤ x).symm
  have hc : W.Ψ₂Sq.coeff 0 = W.b₆ := by simp [WeierstrassCurve.Ψ₂Sq]
  have hl : W.Ψ₂Sq.leadingCoeff = 4 := by
    rw [WeierstrassCurve.Ψ₂Sq_eq, Cubic.leadingCoeff_of_a_ne_zero]
    · rfl
    · change (4 : ℤ) ≠ 0
      decide
  have hden := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den ℤ x).prop
  have hn : x.num ∣ IsFractionRing.num ℤ x := by
    nth_rw 1 [he]
    exact Rat.num_dvd _ hden
  have hd : (x.den : ℤ) ∣ (IsFractionRing.den ℤ x : ℤ) := by
    nth_rw 1 [he]
    exact Rat.den_dvd _ _
  have hn' := num_dvd_of_is_root h
  have hd' := den_dvd_of_is_root h
  rw [hc] at hn'
  rw [hl] at hd'
  exact ⟨hn.trans hn', Int.natCast_dvd_natCast.mp (hd.trans hd')⟩

private theorem homogeneous_of_root {x : ℚ} (hx : (W.baseChange ℚ).Ψ₂Sq.IsRoot x) :
    homogeneous W (R := ℤ) x.num x.den = 0 := by
  have he : evaluate W x = 0 := (eval_eq W x) ▸ hx
  have hq : homogeneous W (R := ℚ) x.num x.den = 0 := by
    calc
      _ = evaluate W x * (x.den : ℚ) ^ 3 := by
        unfold homogeneous evaluate
        rw [← Rat.mul_den_eq_num]
        ring
      _ = 0 := by rw [he, zero_mul]
  exact_mod_cast (by simpa [homogeneous] using hq :
    (↑(homogeneous W (R := ℤ) x.num x.den) : ℚ) = 0)

/-- Check all signed numerator divisors and positive denominator divisors. -/
def noRationalRoot : Bool :=
  decide (W.b₆ ≠ 0 ∧ ∀ n ∈ W.b₆.natAbs.divisors, ∀ d ∈ Nat.divisors 4,
    homogeneous W (R := ℤ) (n : ℤ) d ≠ 0 ∧ homogeneous W (R := ℤ) (-(n : ℤ)) d ≠ 0)

/-- The signed divisor test rules out every rational root. -/
theorem not_isRoot_of_noRationalRoot (h : noRationalRoot W = true) (x : ℚ) :
    ¬ (W.baseChange ℚ).Ψ₂Sq.IsRoot x := by
  intro hx
  have hc := of_decide_eq_true h
  obtain ⟨hn, hd⟩ := rootDivisors W hx
  have hd' : x.den ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hn' : x.num.natAbs ∈ W.b₆.natAbs.divisors := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr hn, by simpa using hc.left⟩
  obtain ⟨hp, hm⟩ := hc.right _ hn' _ hd'
  have hz := homogeneous_of_root W hx
  obtain h | h := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_natCast x.num.natAbs).symm
  · exact hp (h ▸ hz)
  · exact hm (h ▸ hz)

/-- Check that an odd prime reduction of the cubic has no root. -/
def noRootMod (p : ℕ) : Bool :=
  if hp : p.Prime ∧ p ≠ 2 then
    letI : Fact p.Prime := ⟨hp.left⟩
    decide (∀ x : ZMod p, evaluate W x ≠ 0)
  else false

/-- A root would reduce modulo the supplied odd prime, since its denominator divides four. -/
theorem not_isRoot_of_noRootMod {p : ℕ} (h : noRootMod W p = true) (x : ℚ) :
    ¬ (W.baseChange ℚ).Ψ₂Sq.IsRoot x := by
  by_cases hp : p.Prime ∧ p ≠ 2
  · let : Fact p.Prime := ⟨hp.left⟩
    have hall : ∀ a : ZMod p, evaluate W a ≠ 0 :=
      of_decide_eq_true (by simpa only [noRootMod, dite_eq_left hp] using h)
    intro hx
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = ((2 : ℕ) : ZMod p) ^ 2 by norm_num, ne_eq]
      exact pow_ne_zero 2 (fun h₂ => hp.right ((Nat.dvd_prime Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h₂) |>.resolve_left hp.left.ne_one))
    have hd : (x.den : ZMod p) ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := (rootDivisors W hx).right
      exact h4 (by simpa [hz] using congrArg (fun n : ℕ => (n : ZMod p)) hk)
    have hz : homogeneous W (R := ZMod p) x.num x.den = 0 := by
      simpa [homogeneous] using congrArg (fun z : ℤ => (z : ZMod p)) (homogeneous_of_root W hx)
    apply hall ((x.num : ZMod p) / (x.den : ZMod p))
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 3 hd)
    calc
      _ = homogeneous W (R := ZMod p) x.num x.den := by
        unfold evaluate homogeneous
        field_simp
      _ = 0 := hz
  · simp [noRootMod, hp] at h

/-- Produce an irreducibility proof from either finite no-root check. -/
theorem irreducible_of_noRoot [(W.baseChange ℚ).IsElliptic] (p : Option ℕ)
    (h : (p.elim (noRationalRoot W) (noRootMod W)) = true) :
    Irreducible (W.baseChange ℚ).Ψ₂Sq := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [(W.baseChange ℚ).natDegree_Ψ₂Sq (by norm_num)]
  · cases p with
    | none => exact not_isRoot_of_noRationalRoot W h
    | some p => exact not_isRoot_of_noRootMod W h

/-- The three proposed roots are distinct and reproduce all three remaining coefficients. -/
def splitChecks (r s t : ℚ) : Bool :=
  decide (r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
    (W.b₂ : ℚ) = -4 * (r + s + t) ∧
    2 * (W.b₄ : ℚ) = 4 * (r * s + r * t + s * t) ∧
    (W.b₆ : ℚ) = -4 * r * s * t)

private theorem psi_eq : (W.baseChange ℚ).Ψ₂Sq =
    C 4 * X ^ 3 + C (W.b₂ : ℚ) * X ^ 2 + C (2 * (W.b₄ : ℚ)) * X + C (W.b₆ : ℚ) := by
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.baseChange]

/-- The split witness proves the exact factorization into linear factors. -/
theorem splits_of_checks {r s t : ℚ} (h : splitChecks W r s t = true) :
    (W.baseChange ℚ).Ψ₂Sq.Splits := by
  obtain ⟨_, _, _, hb, hc, hd⟩ := of_decide_eq_true h
  have hp : (W.baseChange ℚ).Ψ₂Sq = C 4 * (X - C r) * (X - C s) * (X - C t) := by
    rw [psi_eq, hb, hc, hd]
    simp only [map_mul, map_add, map_neg]
    ring
  rw [hp]
  exact (((Splits.C _).mul (Splits.X_sub_C r)).mul (Splits.X_sub_C s)).mul (Splits.X_sub_C t)

/-- The quadratic coefficient after dividing by `X - r`. -/
def quotientB (r : ℚ) : ℚ := (W.b₂ : ℚ) + 4 * r

/-- The quadratic constant coefficient after dividing by `X - r`. -/
def quotientC (r : ℚ) : ℚ := 2 * (W.b₄ : ℚ) + quotientB W r * r

/-- Check the rational root and the nonsquare discriminant of the complementary factor. -/
def linearQuadraticChecks (r : ℚ) : Bool :=
  decide (evaluate W r = 0 ∧ ¬ IsSquare (discrim 4 (quotientB W r) (quotientC W r)))

private noncomputable def quotient (r : ℚ) : ℚ[X] :=
  C 4 * X ^ 2 + C (quotientB W r) * X + C (quotientC W r)

private theorem factorization {r : ℚ} (hr : evaluate W r = 0) :
    (W.baseChange ℚ).Ψ₂Sq = (X - C r) * quotient W r := by
  have h : (W.b₆ : ℚ) = -(quotientC W r * r) := by
    simp only [evaluate, quotientC, quotientB] at *
    linear_combination hr
  rw [psi_eq, h, quotient, quotientC, quotientB]
  simp only [map_add, map_mul, map_neg]
  ring

private theorem quotient_degree (r : ℚ) : (quotient W r).natDegree = 2 :=
  natDegree_quadratic (by norm_num)

private theorem quotient_irreducible {r : ℚ}
    (h : ¬ IsSquare (discrim 4 (quotientB W r) (quotientC W r))) :
    Irreducible (quotient W r) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [quotient_degree])
  intro x
  simp only [IsRoot.def, quotient, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  simpa only [pow_two] using
    quadratic_ne_zero_of_discrim_ne_sq (fun s hs => h ⟨s, by simpa [pow_two] using hs⟩) x

private theorem card_gal_quadratic (q : ℚ[X]) (hq : Irreducible q) (hd : q.natDegree = 2) :
    Nat.card q.Gal = 2 := by
  have hlo := Gal.prime_degree_dvd_card hq (by rw [hd]; exact Nat.prime_two)
  have hhi := Polynomial.natCard_gal_dvd_factorial_natDegree q
  rw [hd] at hlo hhi
  exact le_antisymm (Nat.le_of_dvd (by decide) hhi) (Nat.le_of_dvd Finite.card_pos hlo)

/-- A rational linear factor with irreducible quadratic complement fixes the rational root and
has a Galois group of order two. -/
theorem linearQuadratic_card [(W.baseChange ℚ).IsElliptic] {r : ℚ}
    (h : linearQuadraticChecks W r = true) :
    (W.baseChange ℚ).Ψ₂Sq.IsRoot r ∧ Nat.card (W.baseChange ℚ).Ψ₂Sq.Gal = 2 := by
  obtain ⟨hr, hsq⟩ := of_decide_eq_true h
  refine ⟨(eval_eq W r).trans hr, ?_⟩
  let q := quotient W r
  have hq : Irreducible q := quotient_irreducible W hsq
  let : IsSplittingField ℚ ℚ (X - C r) := ⟨by simp, Subsingleton.elim _ _⟩
  let : IsSplittingField ℚ q.SplittingField (q.map (algebraMap ℚ ℚ)) := by
    simpa using (inferInstance : IsSplittingField ℚ q.SplittingField q)
  let : IsSplittingField ℚ q.SplittingField (W.baseChange ℚ).Ψ₂Sq := by
    rw [factorization W hr]
    exact IsSplittingField.mul (K := ℚ) q.SplittingField (X - C r) q
      (X_sub_C_ne_zero _) hq.ne_zero
  let e := IsSplittingField.algEquiv q.SplittingField (W.baseChange ℚ).Ψ₂Sq
  rw [Gal.card_of_separable ((W.baseChange ℚ).separable_Ψ₂Sq (by norm_num)),
    ← e.toLinearEquiv.finrank_eq,
    ← Gal.card_of_separable hq.separable]
  exact card_gal_quadratic q hq (quotient_degree W r)

end VerifiedLmfdb.ModTwoCubic
