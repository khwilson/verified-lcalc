/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Upstream.EllipticCurve.RationalPrimes
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import VerifiedLmfdb.Verification.Tate.Tamagawa
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion

/-! # Transport between the two finite-place presentations of the rational numbers -/

public section

namespace VerifiedLmfdb.EllipticCurve

open WeierstrassCurve NumberField IsDedekindDomain HeightOneSpectrum

private theorem integerPlace_valuation (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    (RationalPrimes.integerPlace v).valuation ℚ x = v.valuation ℚ x := by
  have he : (RationalPrimes.integerPlace v).valuation ℚ |>.IsEquiv (v.valuation ℚ) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    simp only [Rat.valuation_le_one_iff_den, RationalPrimes.integerPlace_asIdeal,
      RingEquiv.toRingHom_eq_coe]
    apply not_congr
    let f := Rat.ringOfIntegersEquiv
    rw [Ideal.mem_map_iff_of_surjective (f : (𝓞 ℚ) →+* ℤ) f.surjective]
    constructor
    · rintro ⟨a', ha', he⟩
      have hcast : f a' = f (a.den : 𝓞 ℚ) := he.trans (map_natCast f a.den).symm
      exact f.injective hcast ▸ ha'
    · intro ha
      exact ⟨a.den, ha, map_natCast f a.den⟩
  have equal := Valuation.eq_of_isEquiv_of_surjective
    ((RationalPrimes.integerPlace v).valuation_surjective ℚ) (v.valuation_surjective ℚ) he
  exact DFunLike.congr_fun equal x

/-- The completions at a rational place and its corresponding integer prime agree as
valued rational algebras. -/
noncomputable def integerPlaceCompletionEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.adicCompletion ℚ ≃ₐ[ℚ] (RationalPrimes.integerPlace v).adicCompletion ℚ :=
  let h (x : ℚ) :
      (RationalPrimes.integerPlace v).valuation ℚ ((RingEquiv.refl ℚ) x) = v.valuation ℚ x :=
    integerPlace_valuation v x
  AlgEquiv.ofRingEquiv (f := adicCompletionCongr v (RationalPrimes.integerPlace v) (.refl ℚ) h)
    (fun x => by
      change adicCompletionCongr v (RationalPrimes.integerPlace v) (.refl ℚ) h (x : _) = (x : _)
      exact map_ratCast _ x)

/-- The completion equivalence preserves the normalized adic valuation. -/
@[simp] theorem integerPlaceCompletionEquiv_valuation (v : HeightOneSpectrum (𝓞 ℚ))
    (x : v.adicCompletion ℚ) : Valued.v (integerPlaceCompletionEquiv v x) = Valued.v x :=
  valued_adicCompletionCongr (fun x => integerPlace_valuation v x) x

section Completion

variable (v : HeightOneSpectrum (𝓞 ℚ))

local notation "w" => RationalPrimes.integerPlace v
local notation "F" => v.adicCompletion ℚ
local notation "L" => (HeightOneSpectrum.adicCompletion ℚ w)
local notation "VF" => (Valued.v : Valuation F (WithZero (Multiplicative ℤ)))
local notation "VL" => (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))

local notation "OF" => (Valuation.valuationSubring VF)
local notation "OL" => (Valuation.valuationSubring VL)

private noncomputable def integerRingEquiv : OF ≃+* OL where
  toFun x := ⟨integerPlaceCompletionEquiv v x.val, by
    simpa only [Valuation.mem_valuationSubring_iff, integerPlaceCompletionEquiv_valuation]
      using x.property⟩
  invFun y := ⟨(integerPlaceCompletionEquiv v).symm y.val, by
    rw [Valuation.mem_valuationSubring_iff, ← integerPlaceCompletionEquiv_valuation v]
    simpa using (Valuation.mem_valuationSubring_iff VL y.val).mp y.property⟩
  left_inv x := Subtype.ext ((integerPlaceCompletionEquiv v).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((integerPlaceCompletionEquiv v).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (integerPlaceCompletionEquiv v) x.val y.val)
  map_add' x y := Subtype.ext (map_add (integerPlaceCompletionEquiv v) x.val y.val)

private theorem map_integerCurve (W : WeierstrassCurve OF) :
    (W.baseChange F).map (integerPlaceCompletionEquiv v).toRingEquiv.toRingHom =
      (W.map (integerRingEquiv v).toRingHom).baseChange L := by
  ext <;> rfl

private theorem integral_of_integerPlace_map {W : WeierstrassCurve F}
    (h : IsIntegral OL
      (W.map (integerPlaceCompletionEquiv v).toRingEquiv.toRingHom)) :
    IsIntegral OF W := by
  obtain ⟨M, hM⟩ := h.integral
  use M.map (integerRingEquiv v).symm.toRingHom
  apply WeierstrassCurve.map_injective
    (f := (integerPlaceCompletionEquiv v).toRingEquiv.toRingHom)
    (integerPlaceCompletionEquiv v).injective
  dsimp only
  rw [hM, map_integerCurve, WeierstrassCurve.map_map]
  simp

private theorem minimal_integerPlace_map (W : WeierstrassCurve F)
    [IsMinimal OF W] :
    IsMinimal OL
      (W.map (integerPlaceCompletionEquiv v).toRingEquiv.toRingHom) := by
  let f := (integerPlaceCompletionEquiv v).toRingEquiv
  have integral : IsIntegral OL (W.map f.toRingHom) := by
    obtain ⟨M, hM⟩ := (inferInstance : IsIntegral OF W).integral
    exact ⟨M.map (integerRingEquiv v).toRingHom, hM ▸ map_integerCurve v M⟩
  refine ⟨⟨by simpa only [one_smul], ?_⟩⟩
  intro C hC
  have hc : C = (C.map f.symm.toRingHom).map f.toRingHom := by
    rw [VariableChange.map_map]
    simp
  have he : C • W.map f.toRingHom = ((C.map f.symm.toRingHom) • W).map f.toRingHom := by
    conv_lhs => rw [hc]
    exact map_variableChange _ _ _
  have hI := integral_of_integerPlace_map v (he ▸ hC)
  have hle := (IsMinimal.val_Δ_maximal (R := OF) (W := W)).2 hI
  simp only [one_smul] at hle ⊢
  have value (A : WeierstrassCurve F) [IsIntegral OF A]
      [IsIntegral OL (A.map f.toRingHom)] :
      valuation_Δ_aux OL (A.map f.toRingHom) =
        valuation_Δ_aux OF A := by
    apply Subtype.ext
    simp only [valuation_Δ_aux_eq_of_isIntegral, map_Δ]
    exact ((w).valuation_maximalIdeal_adicCompletionIntegers _).trans
      ((integerPlaceCompletionEquiv_valuation v _).trans
        (v.valuation_maximalIdeal_adicCompletionIntegers _).symm)
  let : IsIntegral OL ((C.map f.symm.toRingHom • W).map f.toRingHom) :=
    he ▸ hC
  rw [he, value, value]
  exact hle

set_option backward.isDefEq.respectTransparency.types false in
open scoped Classical in
private theorem index_nonsingularReduction_integerPlace (W : WeierstrassCurve ℚ)
    [IsIntegral OF (W.baseChange F)]
    [IsIntegral OL (W.baseChange L)] :
    ((W.baseChange L).toAffine.nonsingularReduction VL).index =
      ((W.baseChange F).toAffine.nonsingularReduction VF).index := by
  classical
  let f := integerPlaceCompletionEquiv v
  let g := integerRingEquiv v
  let q := IsLocalRing.ResidueField.mapEquiv g
  let A := integralModel OF (W.baseChange F)
  let B := integralModel OL (W.baseChange L)
  have hB : A.map g.toRingHom = B := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective _ L)
    change (A.map g.toRingHom).baseChange L = B.baseChange L
    dsimp only [A, B, g]
    rw [← map_integerCurve, baseChange_integralModel_eq, baseChange_integralModel_eq]
    exact W.map_baseChange f.toAlgHom
  have hr : (A.map (IsLocalRing.residue _)).map q.toRingHom = B.map (IsLocalRing.residue _) := by
    rw [← hB, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    rfl
  let e := Affine.Point.mapEquiv W.toAffine f
  have hSub : (W.baseChange F).toAffine.nonsingularReduction VF =
      ((W.baseChange L).toAffine.nonsingularReduction VL).comap e.toAddMonoidHom := by
    ext P
    rw [AddSubgroup.mem_comap]
    change P ∈ _ ↔ e P ∈ _
    cases P with
    | zero =>
      change (0 : (W.baseChange F).toAffine.Point) ∈ _ ↔ e 0 ∈ _
      rw [map_zero]
      exact iff_of_true (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)
    | some x y h =>
      simp only [e, Affine.Point.mapEquiv_apply, Affine.Point.map_some]
      by_cases hx : VF x ≤ 1
      · have hfx : VL (f.toAlgHom x) ≤ 1 := by
          change VL (f x) ≤ 1
          simpa only [f, integerPlaceCompletionEquiv_valuation] using hx
        rw [Affine.some_mem_nonsingularReduction_iff VF h hx,
          Affine.some_mem_nonsingularReduction_iff VL _ hfx, ← hr]
        exact ((A.map (IsLocalRing.residue _)).toAffine.map_nonsingular q.injective _ _).symm
      · have hfx : 1 < VL (f.toAlgHom x) := by
          change 1 < VL (f x)
          simpa only [f, integerPlaceCompletionEquiv_valuation] using lt_of_not_ge hx
        apply iff_of_true
        · apply Affine.mem_nonsingularReduction_of_one_lt VF
          simpa only [Affine.Point.xCoord_some] using lt_of_not_ge hx
        · apply Affine.mem_nonsingularReduction_of_one_lt VL
          simpa only [Affine.Point.xCoord_some] using hfx
  rw [hSub, AddSubgroup.index_comap_of_surjective _ e.surjective]

/-- On a globally minimal rational equation the Tamagawa factor agrees in the two
presentations of its finite places. -/
theorem tamagawaNumberAt_integerPlace_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (minimal : IsGlobalMinimal (𝓞 ℚ) W) :
    W.tamagawaNumberAt w = W.tamagawaNumberAt v := by
  classical
  let : Finite ((𝓞 ℚ) ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : IsMinimal OF (W.baseChange F) := by
    change IsMinimal (v.adicCompletionIntegers ℚ) (W.baseChange F)
    convert minimal.isMinimal_adicCompletionIntegers v using 1
    dsimp only [WeierstrassCurve.baseChange]
    exact congrArg W.map (Subsingleton.elim _ _)
  let : IsMinimal OL (W.baseChange L) := by
    rw [← W.map_baseChange (integerPlaceCompletionEquiv v).toAlgHom]
    exact minimal_integerPlace_map v _
  rw [tamagawaNumberAt_adicValued, tamagawaNumberAt_adicValued]
  rw [tamagawaNumber_eq_index, tamagawaNumber_eq_index]
  exact index_nonsingularReduction_integerPlace v W

end Completion

end VerifiedLmfdb.EllipticCurve
