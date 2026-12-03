/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
-- SPDX-License-Identifier: MIT
module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.Index
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Choose

/-! # Integral adelic matrix groups and finite reduction

The integral adelic group is the product of prime-adic GL₂ groups, with surjective
CRT reduction at positive moduli. Its integral SL₂ pullbacks have effective projective images.
Index and comap results require containment of the full reduction kernel.
-/

@[expose] public section

namespace VerifiedLmfdb

open scoped MatrixGroups
open Matrix

/-- Give the padic ring its prime instance from the type of rational primes. -/
abbrev AdelicLocalRing (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ℤ_[p.val]

/-- The integral adelic general linear group in local coordinates. -/
abbrev AdelicGL : Type := (p : Nat.Primes) → GeneralLinearGroup (Fin 2) (AdelicLocalRing p)

/-- The reduction to each prime-power factor of a positive modulus. -/
noncomputable def adelicPrimePowerReduction (N : ℕ+) : AdelicGL →*
    ((p : (N : ℕ).primeFactors) → GeneralLinearGroup (Fin 2)
      (ZMod (p.val ^ (N : ℕ).factorization p.val))) where
  toFun g p :=
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    GeneralLinearGroup.map (PadicInt.toZModPow ((N : ℕ).factorization p.val))
      (g ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩)
  map_one' := by
    funext p
    exact map_one _
  map_mul' g h := by
    funext p
    exact map_mul _ _ _

/-- The Chinese remainder equivalence on general linear groups. -/
noncomputable def adelicCRT (N : ℕ+) : GeneralLinearGroup (Fin 2) (ZMod (N : ℕ)) ≃*
    ((p : (N : ℕ).primeFactors) → GeneralLinearGroup (Fin 2)
      (ZMod (p.val ^ (N : ℕ).factorization p.val))) :=
  (GeneralLinearGroup.mapEquiv (Fin 2) (ZMod.equivPi (N : ℕ) N.ne_zero)).trans
    (GeneralLinearGroup.piEquiv
      (fun p : (N : ℕ).primeFactors => ZMod (p.val ^ (N : ℕ).factorization p.val)))

/-- The standard reduction of the integral adelic matrix group modulo a positive integer. -/
noncomputable def adelicReduction (N : ℕ+) :
    AdelicGL →* GeneralLinearGroup (Fin 2) (ZMod (N : ℕ)) :=
  (adelicCRT N).symm.toMonoidHom.comp (adelicPrimePowerReduction N)

/-- Diagonal embedding of the determinant-one integral group in the adelic group. -/
noncomputable def adelicSL2 : SL(2, ℤ) →* AdelicGL where
  toFun g p :=
    letI : Fact p.val.Prime := ⟨p.property⟩
    Matrix.SpecialLinearGroup.mapGL (AdelicLocalRing p) g
  map_one' := by
    funext p
    exact map_one _
  map_mul' g h := by
    funext p
    exact map_mul _ g h

/-- The congruence pullback consisting of determinant-one integral matrices in the adelic image. -/
noncomputable def adelicCongruenceSubgroup (H : Subgroup AdelicGL) : Subgroup SL(2, ℤ) :=
  H.comap adelicSL2

/-- The effective modular subgroup. The map to the projective group identifies the two signs,
as required for the coarse modular curve even when the adelic image omits `-I`. -/
noncomputable def adelicProjectiveSubgroup (H : Subgroup AdelicGL) : Subgroup PSL(2, ℝ) :=
  (adelicCongruenceSubgroup H).map sl2zToPSL2R

/-- The effective image of the integral modular subgroup is discrete. -/
instance (H : Subgroup AdelicGL) : DiscreteTopology (adelicProjectiveSubgroup H) := by
  unfold adelicProjectiveSubgroup
  infer_instance

/-- Integral-prime matrix reduction at the specified depth. -/
noncomputable def localImageReduction (p : Nat.Primes) (depth : ℕ) :
    Matrix.GeneralLinearGroup (Fin 2) (AdelicLocalRing p) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod (p.val ^ depth)) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Matrix.GeneralLinearGroup.map (PadicInt.toZModPow depth)

private theorem padicGL_map_surjective {p k : ℕ} [Fact p.Prime] [NeZero k] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (PadicInt.toZModPow (p := p) k)) := by
  intro A
  let f := PadicInt.toZModPow (p := p) k
  choose entries hentries using fun (i j : Fin 2) =>
    ZMod.ringHom_surjective f ((A : Matrix (Fin 2) (Fin 2) _) i j)
  let M := Matrix.of entries
  have hM : M.map f = A.val := Matrix.ext hentries
  have hdet : IsUnit M.det := (isUnit_map_iff f _).mp (by
    rw [f.map_det, RingHom.mapMatrix_apply, hM]
    exact A.det.isUnit)
  exact ⟨Matrix.GeneralLinearGroup.mk'' M hdet, Units.ext hM⟩

private theorem adelicPrimePowerReduction_apply (N : ℕ+) (g : AdelicGL)
    (p : (N : ℕ).primeFactors) :
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    adelicPrimePowerReduction N g p =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow ((N : ℕ).factorization p.val))
        (g ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩) := rfl

private theorem adelicPrimePowerReduction_surjective (N : ℕ+) :
    Function.Surjective (adelicPrimePowerReduction N) := by
  classical
  intro A
  have lifts (p : (N : ℕ).primeFactors) : ∃ g :
      Matrix.GeneralLinearGroup (Fin 2) (AdelicLocalRing
        ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩),
      let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow ((N : ℕ).factorization p.val)) g =
        A p := by
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    have hk := (Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd
      N.ne_zero (Nat.dvd_of_mem_primeFactors p.property)
    let _ : NeZero ((N : ℕ).factorization p.val) := ⟨hk.ne'⟩
    exact padicGL_map_surjective (A p)
  choose lift hlift using lifts
  let g : AdelicGL := fun p =>
    if hp : p.val ∈ (N : ℕ).primeFactors then lift ⟨p.val, hp⟩ else 1
  refine ⟨g, ?_⟩
  funext p
  let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hg : g ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ = lift p :=
    dite_eq_left p.property
  exact (adelicPrimePowerReduction_apply N g p).trans
    ((congrArg (Matrix.GeneralLinearGroup.map
      (PadicInt.toZModPow ((N : ℕ).factorization p.val))) hg).trans (hlift p))

/-- Integral adelic reduction surjects onto the general linear group at every modulus. -/
theorem adelicReduction_surjective (N : ℕ+) : Function.Surjective (adelicReduction N) :=
  (adelicCRT N).symm.surjective.comp (adelicPrimePowerReduction_surjective N)

/-- The finite reduction at a level with full kernel containment has the original index. -/
theorem adelicReduction_index_eq {H : Subgroup AdelicGL} {N : ℕ+}
    (h : (adelicReduction N).ker ≤ H) : (H.map (adelicReduction N)).index = H.index :=
  H.index_map_eq (adelicReduction_surjective N) h

/-- A subgroup containing the reduction kernel is the full inverse image of its reduction. -/
theorem adelic_comap_map_eq {H : Subgroup AdelicGL} {N : ℕ+}
    (h : (adelicReduction N).ker ≤ H) :
    (H.map (adelicReduction N)).comap (adelicReduction N) = H :=
  Subgroup.comap_map_eq_self h

/-- The integral pullback at a certified level is cut out by the finite reduction of the image. -/
theorem adelicCongruenceSubgroup_eq_comap {H : Subgroup AdelicGL} {N : ℕ+}
    (h : (adelicReduction N).ker ≤ H) :
    adelicCongruenceSubgroup H = (H.map (adelicReduction N)).comap
      ((adelicReduction N).comp adelicSL2) := by
  rw [← Subgroup.comap_comap, adelic_comap_map_eq h, adelicCongruenceSubgroup]

end VerifiedLmfdb
