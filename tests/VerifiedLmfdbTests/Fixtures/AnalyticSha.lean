/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Analytic BSD quotient of 17.a4

The equation and compact decimal factor enclosures use pinned LMFDB curve data. The decimal Sha
report is displaced by 0.001 to exercise recentering. The rank and exact BSD equality enter as local
proof inputs so this fixture also checks with ordinary verifier imports.
-/

@[expose] public section

namespace Curve17a4Sha

open VerifiedLmfdb Modularity

certify_ec Inputs from_json "../../fixtures/lmfdb/17.a4-analytic-sha.json"

/-- The algebraic rank premise for the rank-zero regulator. -/
class GivenRankZero (r : outParam ℕ) : Prop where
  /-- The input rank is zero. -/
  rank_zero : r = 0
  /-- The rational Mordell–Weil group has the input rank. -/
  correct : Module.finrank ℤ (Inputs.curve.baseChange ℚ).toAffine.Point = r

section
variable {r : ℕ} [rank : GivenRankZero r]

/-- The rank-zero bracket supplies the regulator independently of the numerical report. -/
def rankProof : IntegralCurveProofs Inputs.curve where
  algebraicRank := some ⟨0, 0, Nat.zero_le _, (rank.correct.trans rank.rank_zero).le⟩

certify_ec ComposedSha from Inputs.witness with_proofs rankProof

/-- The exact rank-conditioned enclosure read out of the composed certificate. -/
def enclosed : AnalyticShaFact Inputs.curve :=
  ComposedSha.analytic_sha_fact

/-- A caller can independently supply the exact equality of the analytic and algebraic values. -/
class GivenShaEquality (r : outParam ℕ) [GivenRankZero r] : Prop where
  /-- The equality required by the attached Sha Fact for every explicit realization. -/
  exact_quotient : ∀ m : ArithmeticModularRealization Inputs.curve,
    let E := Inputs.curve.baseChange ℚ
    (iteratedDeriv enclosed.order m.formL 1).re / (enclosed.order.factorial : ℝ) *
      (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2 /
      (E.minimalRealPeriod * E.toAffine.regulator * E.tamagawaProduct (R := ℤ)) =
        (Nat.card E.sha : ℝ)

variable [equality : GivenShaEquality r]

/-- Attach the exact equality to a previously checked enclosure. -/
def withEquality : IntegralCurveProofs Inputs.curve where
  analyticSha := some { enclosed with exact_eq := some ⟨equality.exact_quotient⟩ }

certify_ec ExactSha from
  { equation := Inputs.curve, analyticSha := some ⟨1001 / 1000, some (102 / 1000)⟩,
    sha := some 1, shaPrimes := some [] }
  with_proofs withEquality

/-- The same evidence with an interval wide enough to contain more than one integer. -/
def wideAttachment : IntegralCurveProofs Inputs.curve where
  analyticSha := some
    { enclosed with
      exact_eq := some ⟨equality.exact_quotient⟩
      error := ⟨2, by decide +kernel⟩
      correct := fun m => (enclosed.correct m).trans (by
        have hr : (101 / 1000 : ℚ) ≤ 2 := by decide +kernel
        have he : enclosed.error.val = 101 / 1000 := by
          change (1 / 10 : ℚ) + |1001 / 1000 - 1| = 101 / 1000
          decide +kernel
        rw [he]
        exact_mod_cast hr) }

certify_ec WideSha from { equation := Inputs.curve, sha := some 1, shaPrimes := some [] }
  with_proofs wideAttachment

end

end Curve17a4Sha
