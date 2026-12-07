"""Check rank-one regulator proposals and replay them with indexed Lean evidence."""

import json
import os
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from verified_lmfdb.produce.canonical_height import (
    CanonicalHeightWitness,
    generate_canonical_height,
)
from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.knowl import Report, Status
from verified_lmfdb.produce.mordell_weil_saturation import MwGeneratorsFact
from verified_lmfdb.produce.regulator import (
    CanonicalHeightFact,
    MordellWeilSaturationWitness,
    RankOneRegulatorReplay,
    generate_regulator_rank_one,
    select_rank_one_regulator,
)

CURVE = Equation(0, 1, 1, 0, 0)
POINT = Fraction(0), Fraction(0)
BASIS = MordellWeilSaturationWitness(
    MwGeneratorsFact(CURVE, (POINT,), "points43"), "saturation43"
)
HEIGHT = CanonicalHeightFact(
    CURVE, POINT, Fraction("0.062816507087487649265708791467"), Fraction(1, 40), "trace"
)


def test_regulator_proposes_an_outward_enclosure_for_the_same_point() -> None:
    result = generate_regulator_rank_one(BASIS, HEIGHT)
    assert result is not None
    (lower, upper), center, radius = result
    assert lower == HEIGHT.reported - HEIGHT.error
    assert upper == HEIGHT.reported + HEIGHT.error
    assert center - radius <= lower <= upper <= center + radius
    assert generate_regulator_rank_one(BASIS, replace(HEIGHT, point=(1, 0))) is None
    assert (
        generate_regulator_rank_one(
            replace(BASIS, family=replace(BASIS.family, points=())), HEIGHT
        )
        is None
    )
    assert (
        generate_regulator_rank_one(BASIS, replace(HEIGHT, reported=Fraction(10**500)))
        is None
    )
    assert (
        generate_regulator_rank_one(BASIS, replace(HEIGHT, error=Fraction(1, 10**8193)))
        is None
    )


def test_regulator_reuses_matching_prerequisites_before_generating() -> None:
    def unexpected(*_args: object) -> None:
        pytest.fail("Saved matching evidence should avoid its producer")

    replay = select_rank_one_regulator(
        CURVE, saved_basis=BASIS, saved_height=HEIGHT, generate_height=unexpected
    )
    assert isinstance(replay, RankOneRegulatorReplay)
    assert replay.basis is BASIS and replay.height is HEIGHT
    assert Fraction(replay.json_fields()["regulator"]) == replay.reported
    assert Fraction(replay.json_fields()["regulator_evidence"]["error"]) == replay.error

    unrelated_height = replace(HEIGHT, point=(Fraction(0), Fraction(-1)))
    missing = select_rank_one_regulator(CURVE, saved_height=HEIGHT)
    assert missing == Report(Status.NOT_ATTEMPTED, "no matching rank-one basis witness")
    missing_height = select_rank_one_regulator(
        CURVE, saved_basis=BASIS, saved_height=unrelated_height
    )
    assert missing_height == Report(
        Status.NOT_ATTEMPTED, "no matching canonical-height witness"
    )

    def generate_height(basis: MordellWeilSaturationWitness) -> CanonicalHeightFact:
        assert basis is BASIS
        return HEIGHT

    replay = select_rank_one_regulator(
        CURVE,
        saved_height=unrelated_height,
        generate_basis=lambda: BASIS,
        generate_height=generate_height,
    )
    assert isinstance(replay, RankOneRegulatorReplay)
    assert replay.height is HEIGHT


def lean_trace(witness: CanonicalHeightWitness) -> str:
    """Render a generated doubling trace as exact Lean data for the proof attachment."""

    def point(coords: tuple[str, str]) -> str:
        return f"({coords[0]}, {coords[1]})"

    gap = witness["gap"]
    identities = [gap["x_identity"], gap["z_identity"]]
    encoded_gap = ", ".join(
        f"⟨{row['numerator_multiplier']}, {row['denominator_multiplier']}, {row['constant']}⟩"
        for row in identities
    )
    traces = []
    for row in witness["points"]:
        doubles = ", ".join(
            f"some {point(entry)}" if entry is not None else "none"
            for entry in row["doubles"]
        )
        traces.append(
            f"⟨{point(row['start'])}, {row['doublings']}, [{doubles}], "
            f"{row['precision_bits']}, {row['terms']}⟩"
        )
    return f"⟨⟨{encoded_gap}⟩, [{', '.join(traces)}]⟩"


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_generated_regulator_replays_with_lean_basis_and_height(tmp_path: Path) -> None:
    trace = generate_canonical_height(CURVE, [POINT], [4], precision_bits=16)
    assert trace is not None
    swapped: CanonicalHeightWitness = {
        **trace,
        "points": [{**trace["points"][0], "start": ("0/1", "-1/1")}],
    }
    replay = select_rank_one_regulator(CURVE, saved_basis=BASIS, saved_height=HEIGHT)
    assert isinstance(replay, RankOneRegulatorReplay)
    request = json.dumps({"ainvs": [0, 1, 1, 0, 0], **replay.json_fields()})
    path = tmp_path / "ReplayRegulator.lean"
    path.write_text(
        f"""import VerifiedLmfdbTests.Fixtures.Regulator
import VerifiedLmfdbTests.Fixtures.CanonicalHeight

open Lean Elab Command VerifiedLmfdb VerifiedLmfdbTests.HeightDoubling
open WeierstrassCurve.Affine

set_option Elab.async false
set_option maxRecDepth 8000

noncomputable section

open VerifiedLmfdbTests.MordellWeilSaturation in
open VerifiedLmfdbTests.Regulator in
private def pinnedHeight : CanonicalHeightFact family.family.2 :=
  CanonicalHeightFact.ofEvidence {{
    reported := fun _ => 5
    error := fun _ => 5
    error_nonneg := fun _ => by norm_num
    within_error := fun i => by
      have bounds := (gram i i).property
      change 0 ≤ E.toAffine.neronTatePairing (point 1) (point 1) ∧
        E.toAffine.neronTatePairing (point 1) (point 1) ≤ 10 at bounds
      rw [neronTatePairing_self] at bounds
      obtain ⟨hlo, hhi⟩ := bounds
      change |(point 1).canonicalHeight - ((5 : ℚ) : ℝ)| ≤ ((5 : ℚ) : ℝ)
      norm_num
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩ }}

open VerifiedLmfdbTests.MordellWeilSaturation in
open VerifiedLmfdbTests.Regulator in
private noncomputable def pinnedAttachment : IntegralCurveProofs curve :=
  {{ regulator := some ((Certification.verifyRankOneRegulator basis pinnedHeight 5 5).toOption.get
      (by decide +kernel)) }}

certify_ec Pinned from_json_string
  r#"{{"ainvs":[0,0,0,-1,1],"regulator":"5.000","regulator_evidence":{{"error":"5/1"}}}}"#
  with_proofs pinnedAttachment

example : (Pinned.certificate.regulator.get (by rfl)).reported = 5 := by decide +kernel
example : (Pinned.certificate.regulator.get (by rfl)).error = 5 := by decide +kernel

example : (Certification.verifyRankOneRegulator VerifiedLmfdbTests.Regulator.basis
    pinnedHeight 5 4).toOption.isNone = true := by decide +kernel

abbrev points43 (i : Fin 1) := Curve43.generators.point i

private def trace : CanonicalHeightDoublingWitness := {lean_trace(trace)}

private def swapped : CanonicalHeightDoublingWitness := {lean_trace(swapped)}

example : (verifyCanonicalHeightDoubling points43 swapped
    (fun _ => {HEIGHT.reported.numerator} / {HEIGHT.reported.denominator})
    (fun _ => {HEIGHT.error.numerator} / {HEIGHT.error.denominator})).toOption.isNone = true := by
  decide +kernel

-- The 43.a1 route is conditional on explicit span and independence evidence.
-- The pinned equation above supplies the unconditional rank-one replay.
private abbrev quotient43 := (Curve43.curve.baseChange ℚ).toAffine.PointModTorsion
private abbrev classOf43 (i : Fin 1) : quotient43 := Submodule.Quotient.mk (points43 i)

class GivenBasis43 where
  spans : ∀ x : quotient43, x ∈ Submodule.span ℤ (Set.range classOf43)
  independent : LinearIndependent ℤ classOf43

section
variable [basis43 : GivenBasis43]

private def saturation43 : MordellWeilSaturationWitness points43 where
  indexMultiple := 1
  annihilates x := by simpa using basis43.spans x
  independent := basis43.independent
  prime p := by
    have h := p.property
    change (p : ℕ) ∈ (1 : ℕ).primeFactors at h
    exact False.elim (by simpa using h)

private def basisProof : Except String (RegulatorFact (Curve43.curve.baseChange ℚ)) :=
  Certification.verifyRankOneRegulatorFromWitnesses {replay.basis.reference} {replay.height.reference}
    ({HEIGHT.reported.numerator} / {HEIGHT.reported.denominator})
    ({HEIGHT.error.numerator} / {HEIGHT.error.denominator})
    ({replay.reported.numerator} / {replay.reported.denominator})
    ({replay.error.numerator} / {replay.error.denominator})

private def attachment43 : IntegralCurveProofs Curve43.curve :=
  {{ regulator := some (basisProof.toOption.get (by with_unfolding_all rfl)) }}

certify_ec Generated from_json_string r#"{request}"# with_proofs attachment43

example : (Generated.certificate.regulator.get (by rfl)).reported =
    ({replay.reported.numerator} / {replay.reported.denominator} : ℚ) := by
  with_unfolding_all rfl

end
end

run_cmd do
  for name in [``Pinned.certificate, ``Generated.certificate,
      ``Certification.verifyRankOneRegulatorFromWitnesses] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected rank-one regulator axiom: {{ax}}"
""",
        encoding="utf-8",
    )
    invoke([str(path)])
