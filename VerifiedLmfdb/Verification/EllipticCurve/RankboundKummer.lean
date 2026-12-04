/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent
public import VerifiedLmfdb.Verification.EllipticCurve.RankboundQuartic
import Mathlib.Tactic.FieldSimp

/-! # Comparing rankbound's quartic with the Kummer image

For the normalized model, the rational two-torsion point used by rankbound is
`(0,0)`. TauCeti computes the component of the multiplication-by-two Kummer
map cut out by that point. The quartic supplies exactly the classes in this
component, including the classes of the point at infinity and of `(0,0)`.
-/

public section

namespace VerifiedLmfdb.EllipticCurve

open WeierstrassCurve TauCeti TauCeti.ContCohomology

variable {K : Type*} [Field K] (a b : K)

private theorem rankboundOriginPolynomialY :
    (rankboundIsogenyCurve a b).toAffine.polynomialY.evalEval 0 0 = 0 :=
  Affine.evalEval_polynomialY_zero.trans rfl

variable [(rankboundIsogenyCurve a b).IsElliptic]

private theorem rankboundOriginNonsingular :
    (rankboundIsogenyCurve a b).toAffine.Nonsingular 0 0 :=
  Affine.equation_iff_nonsingular.mp (Affine.equation_zero.mpr rfl)

variable [DecidableEq K]

/-- TauCeti's descent unit for the specified point `(0,0)` on the normalized model. -/
noncomputable def rankboundDescentUnit :
    (rankboundIsogenyCurve a b).toAffine.Point → Kˣ :=
  (rankboundIsogenyCurve a b).twoDescentUnit (rankboundOriginNonsingular a b)
    (rankboundOriginPolynomialY a b)

private theorem rankboundDescentUnit_at_zero {x y : K}
    (h : (rankboundIsogenyCurve a b).toAffine.Nonsingular x y) (hx : x = 0) :
    (rankboundDescentUnit a b (.some x y h) : K) = b := by
  simp only [rankboundDescentUnit, coe_twoDescentUnit_some_of_eq _ _ _ h hx,
    Affine.evalEval_polynomialX_zero, neg_neg]

private theorem rankboundDescentUnit_at_ne_zero {x y : K}
    (h : (rankboundIsogenyCurve a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    (rankboundDescentUnit a b (.some x y h) : K) = x := by
  rw [rankboundDescentUnit, coe_twoDescentUnit_some_of_ne _ _ _ h hx, sub_zero]

/-- The soluble quartics are precisely the square classes represented by the
descent units on rational points over the chosen field. -/
theorem rankboundQuarticSoluble_iff_descentUnit (d : K) (hd : d ≠ 0) :
    RankboundQuarticSoluble a b d ↔
      ∃ P, IsSquare ((rankboundDescentUnit a b P : K) / d) := by
  rw [rankboundQuarticSoluble_iff_coordinates a b d hd]
  constructor
  · rintro (h | h | ⟨x, y, z, hx, hxy, rfl⟩)
    · exact ⟨0, by simpa [rankboundDescentUnit, one_div] using h⟩
    · refine ⟨.some 0 0 (rankboundOriginNonsingular a b), ?_⟩
      rwa [rankboundDescentUnit_at_zero a b _ rfl]
    · have hp := Affine.equation_iff_nonsingular.mp hxy
      refine ⟨.some _ _ hp, (isSquare_iff_exists_sq _).mpr ⟨z, ?_⟩⟩
      rw [rankboundDescentUnit_at_ne_zero a b hp hx]
      field_simp
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact Or.inl (by
        change IsSquare ((rankboundDescentUnit a b 0 : K) / d) at hP
        simpa [rankboundDescentUnit, one_div] using hP)
    · by_cases hx : x = 0
      · rw [rankboundDescentUnit_at_zero a b h hx] at hP
        exact Or.inr (Or.inl hP)
      · rw [rankboundDescentUnit_at_ne_zero a b h hx] at hP
        obtain ⟨z, hz⟩ := hP.exists_sq
        exact Or.inr (Or.inr ⟨x, y, z, hx, h.1, by
          simpa only [mul_comm] using (div_eq_iff hd).mp hz⟩)

/-- The component of the multiplication-by-two Kummer map obtained from the
character attached to `(0,0)`. -/
noncomputable def rankboundProjectedKummer (h2 : IsUnit ((2 : ℕ) : K))
    (P : (rankboundIsogenyCurve a b).toAffine.Point) :
    Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)) :=
  Multiplicative.ofAdd
    (explicitCoeff1 _ _
      ((rankboundIsogenyCurve a b).twoTorsionCharacter (rankboundOriginNonsingular a b)
        (rankboundOriginPolynomialY a b) h2)
      continuous_of_discreteTopology ((rankboundIsogenyCurve a b).kummerMap 2 h2 P))

private theorem rankboundProjectedKummer_eq (h2 : IsUnit ((2 : ℕ) : K))
    (P : (rankboundIsogenyCurve a b).toAffine.Point) :
    rankboundProjectedKummer a b h2 P = TauCeti.kummerMap K 2 h2 (rankboundDescentUnit a b P) :=
  congrArg Multiplicative.ofAdd
    ((rankboundIsogenyCurve a b).explicitCoeff1_twoTorsionCharacter_kummerMap
      (rankboundOriginNonsingular a b) (rankboundOriginPolynomialY a b) h2 P)

omit [DecidableEq K] in
private theorem rankboundKummerMap_eq_iff (h2 : IsUnit ((2 : ℕ) : K)) (u d : Kˣ) :
    TauCeti.kummerMap K 2 h2 u = TauCeti.kummerMap K 2 h2 d ↔
      IsSquare ((u : K) / (d : K)) := by
  rw [← div_eq_one, ← map_div, kummerMap_eq_one_iff, ← Units.val_div_eq_div_val,
    Units.isSquare_coe_iff, isSquare_iff_exists_sq]
  exact exists_congr fun _ ↦ eq_comm

/-- Over any field in which two is invertible, the quartic's soluble classes
are exactly the projected Kummer image. This applies in particular over each
rational completion. -/
theorem rankboundQuarticSoluble_iff_projectedKummer (h2 : IsUnit ((2 : ℕ) : K)) (d : Kˣ) :
    RankboundQuarticSoluble a b (d : K) ↔
      ∃ P, rankboundProjectedKummer a b h2 P = TauCeti.kummerMap K 2 h2 d := by
  rw [rankboundQuarticSoluble_iff_descentUnit a b (d : K) d.ne_zero]
  exact exists_congr fun P ↦ by
    rw [rankboundProjectedKummer_eq, rankboundKummerMap_eq_iff]

end VerifiedLmfdb.EllipticCurve
