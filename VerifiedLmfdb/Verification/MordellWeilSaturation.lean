/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Certificate.Facts
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum

/-! # Certifying the saturation of a Mordell–Weil lattice

An integer annihilating the lattice quotient bounds the primes that can obstruct
spanning. Saturation at those primes suffices to remove the annihilator one
prime at a time.
-/

@[expose] public section

namespace VerifiedLmfdb

open scoped BigOperators Matrix

/-- A submodule spans the entire group if its quotient is killed by a nonzero integer
and the submodule is saturated at each prime dividing that integer. -/
theorem span_eq_top_of_prime_saturation {M : Type*} [AddCommGroup M] (S : Submodule ℤ M)
    (d : ℕ) (hd : d ≠ 0) (annihilates : ∀ x : M, d • x ∈ S)
    (saturated : ∀ p ∈ d.primeFactors, ∀ x : M, p • x ∈ S → x ∈ S) :
    S = ⊤ := by
  have cancel (m : ℕ) (hm : m ≠ 0) (hmd : m ∣ d) (x : M) (hx : m • x ∈ S) : x ∈ S := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases h₁ : m = 1
      · simpa [h₁] using hx
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h₁
      have hp' : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm.trans hmd, hd⟩
      obtain ⟨k, rfl⟩ := hpm
      have hk : 0 < k := Nat.pos_of_ne_zero fun hk => hm (by simp [hk])
      have hkd : k ∣ d := (dvd_mul_left k p).trans hmd
      have hkp : k < p * k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      apply ih k hkp hk.ne' hkd
      apply saturated p hp' (k • x)
      simpa only [mul_smul] using hx
  exact S.eq_top_iff'.mpr fun x => cancel d hd dvd_rfl x (annihilates x)

/-- A modular test proves prime saturation when every coefficient of a multiple of
the prime in the submitted span is divisible by that prime. -/
theorem prime_saturated_span_of_coefficients {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module.IsTorsionFree ℤ M] (v : ι → M) {p : ℕ} (hp : p ≠ 0)
    (detect : ∀ (c : ι → ℤ) (x : M), (∑ i, c i • v i) = p • x → ∀ i, (p : ℤ) ∣ c i)
    (x : M) (hx : p • x ∈ Submodule.span ℤ (Set.range v)) :
    x ∈ Submodule.span ℤ (Set.range v) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  choose q hq using detect c x hc
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨q, ?_⟩
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  apply smul_right_injective M hp'
  calc
    (p : ℤ) • (∑ i, q i • v i) = ∑ i, c i • v i := by
      simp only [Finset.smul_sum, ← mul_smul, ← hq]
    _ = (p : ℤ) • x := by simpa only [Nat.cast_smul_eq_nsmul] using hc

section MordellWeil

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {n : ℕ} {points : Fin n → W.toAffine.Point}

/-- A checked left inverse rules out all nonzero relations between the observed columns
modulo `p`, so the submitted span in the Mordell–Weil quotient is saturated at `p`. -/
theorem MordellWeilPrimeWitness.saturated {p : ℕ} (w : MordellWeilPrimeWitness points p)
    (hp : p ≠ 0) (valid : w.leftInverse * w.images = 1)
    (x : W.toAffine.PointModTorsion)
    (hx : p • x ∈ Submodule.span ℤ (Set.range
      (fun i : Fin n => (Submodule.Quotient.mk (points i) : W.toAffine.PointModTorsion)))) :
    x ∈ Submodule.span ℤ (Set.range
      (fun i : Fin n => (Submodule.Quotient.mk (points i) : W.toAffine.PointModTorsion))) := by
  refine prime_saturated_span_of_coefficients _ hp (fun c y relation => ?_) x hx
  let v : Fin n → ZMod p := fun j => c j
  have observed := congrArg w.observe relation
  have hzero : w.images *ᵥ v = 0 := by
    funext i
    have hi := congrFun observed i
    simp only [map_sum, AddMonoidHom.map_zsmul, AddMonoidHom.map_nsmul, Finset.sum_apply,
      Pi.smul_apply] at hi
    simp only [zsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hi
    simpa only [Matrix.mulVec, dotProduct, w.images_correct, v, mul_comm, Pi.zero_apply] using hi
  have hv : v = 0 := by
    rw [← Matrix.one_mulVec v, ← valid, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  exact fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).mp (congrFun hv i)

/-- Attach proposed matrices to the existing observation proofs and index prerequisites.
The inputs prove coverage of every obstruction prime and equality with the proved
observations. The proposed left inverses are still checked by the saturation verifier. -/
def MordellWeilSaturationWitness.withFiniteMatrices
    (source : MordellWeilSaturationWitness points)
    (proposals : (p : (source.indexMultiple : ℕ).primeFactors) →
      Option (Matrix (Fin (source.prime p).dimension) (Fin n) (ZMod p.val) ×
        Matrix (Fin n) (Fin (source.prime p).dimension) (ZMod p.val)))
    (covers : ∀ p, (proposals p).isSome)
    (matchesImages : ∀ p, ((proposals p).get (covers p)).1 = (source.prime p).images) :
    MordellWeilSaturationWitness points where
  indexMultiple := source.indexMultiple
  annihilates := source.annihilates
  independent := source.independent
  prime p :=
    let row := (proposals p).get (covers p)
    { source.prime p with
      images := row.1
      images_correct := fun i j => by
        rw [matchesImages p]
        exact (source.prime p).images_correct i j
      leftInverse := row.2 }

/-- Check the finite left inverses at all primes that can divide the index. -/
def MordellWeilSaturationWitness.valid (w : MordellWeilSaturationWitness points) : Bool :=
  w.indexMultiple.val.primeFactorsList.attach.all fun p =>
    let row := w.prime ⟨p, Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr p.property⟩
    decide (row.leftInverse * row.images = 1)

/-- Recover a basis of the full quotient from the checked finite observations and the
supplied independence and index-multiple proofs. -/
noncomputable def MordellWeilSaturationWitness.toFact
    (w : MordellWeilSaturationWitness points) (valid : w.valid = true) :
    MordellWeilBasisFact points := by
  let v : Fin n → W.toAffine.PointModTorsion := fun i => Submodule.Quotient.mk (points i)
  have spans : Submodule.span ℤ (Set.range v) = ⊤ := by
    refine span_eq_top_of_prime_saturation _ w.indexMultiple.val w.indexMultiple.ne_zero
      w.annihilates ?_
    intro p hp x hx
    let lp : {q // q ∈ w.indexMultiple.val.primeFactorsList} :=
      ⟨p, Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp⟩
    have h := List.all_eq_true.mp valid lp (List.mem_attach _ _)
    exact (w.prime ⟨p, hp⟩).saturated (Nat.prime_of_mem_primeFactors hp).ne_zero
      (of_decide_eq_true h) x hx
  let basis := Module.Basis.mk w.independent spans.ge
  refine ⟨basis, fun i => ?_⟩
  change v i = basis i
  simp only [basis, Module.Basis.mk_apply, v]

/-- Verify the submitted prime observations before exporting an exact basis. -/
noncomputable def verifyMordellWeilSaturation (w : MordellWeilSaturationWitness points) :
    Except String (MordellWeilBasisFact points) :=
  if valid : w.valid = true then .ok (w.toFact valid)
  else .error "A Mordell–Weil saturation matrix has no checked left inverse"

end MordellWeil

/-- The ordered affine coordinates determine the indexed point family. -/
theorem MwGeneratorsFact.family_eq_of_coordinates_eq {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (a b : MwGeneratorsFact curve)
    (same : List.ofFn a.coordinates = List.ofFn b.coordinates) : a.family = b.family := by
  obtain ⟨⟨m, a⟩, aCoords, ha, _⟩ := a
  obtain ⟨⟨n, b⟩, bCoords, hb, _⟩ := b
  have hmn : m = n := by simpa using congrArg List.length same
  subst n
  have coords : aCoords = bCoords := List.ofFn_injective same
  subst bCoords
  have points : a = b := by
    funext i
    obtain ⟨_, h₁⟩ := ha i
    obtain ⟨_, h₂⟩ := hb i
    exact h₁.trans h₂.symm
  exact congrArg (Sigma.mk m) points

/-- Reuse a checked basis after matching the ordered submitted coordinates. -/
def MwGeneratorsFact.withBasis {curve : WeierstrassCurve ℤ}
    [(curve.baseChange ℚ).IsElliptic] (a b : MwGeneratorsFact curve)
    (same : List.ofFn a.coordinates = List.ofFn b.coordinates)
    (basis : MordellWeilBasisFact b.family.2) : MwGeneratorsFact curve :=
  let transported : MordellWeilBasisFact a.family.2 :=
    (congrArg (fun f : Σ n : ℕ, Fin n → (curve.baseChange ℚ).toAffine.Point =>
      MordellWeilBasisFact f.2) (a.family_eq_of_coordinates_eq b same)).mpr basis
  { a with basis := some transported }

end VerifiedLmfdb
