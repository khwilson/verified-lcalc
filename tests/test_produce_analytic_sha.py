"""Replay proposals from the five BSD factors through the analytic Sha command."""

import json
import os
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from verified_lmfdb.produce.analytic_sha import (
    AnalyticShaFact,
    LeanProofAttachment,
    RealPeriodFact,
    RegulatorFact,
    SpecialLValueFacts,
    TamagawaProductFact,
    TorsionOrderFact,
    generate_analytic_sha_from_attachment,
    generate_analytic_sha_from_factors,
)
from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.equation import Equation

FIXTURE = Path(__file__).parent / "fixtures/lmfdb/17.a4-analytic-sha.json"
CURVE = Equation(1, -1, 1, -1, 0)
LEADING = SpecialLValueFacts(CURVE, Fraction("0.387"), Fraction(37, 1000), 0)
TORSION = TorsionOrderFact(CURVE, 4)
PERIOD = RealPeriodFact(CURVE, Fraction("6.188"), Fraction(1, 1000))
REGULATOR = RegulatorFact(CURVE, Fraction(1), Fraction(0))
TAMAGAWA = TamagawaProductFact(CURVE, 1)


def test_analytic_sha_proposes_outward_radius_from_checked_factors() -> None:
    witness = generate_analytic_sha_from_factors(
        LEADING, TORSION, PERIOD, REGULATOR, TAMAGAWA
    )
    assert witness is not None
    center = Fraction(witness.sha_an)
    assert witness.sha == 1
    assert center - witness.error <= Fraction(350 * 16, 6189)
    assert center + witness.error >= Fraction(424 * 16, 6187)
    assert witness.error + abs(center - witness.sha) < 1
    assert (
        generate_analytic_sha_from_factors(
            LEADING,
            TORSION,
            replace(PERIOD, error=PERIOD.reported),
            REGULATOR,
            TAMAGAWA,
        )
        is None
    )
    assert (
        generate_analytic_sha_from_factors(
            LEADING,
            TORSION,
            PERIOD,
            REGULATOR,
            replace(TAMAGAWA, equation=Equation(0, 0, 1, -1, 0)),
        )
        is None
    )


@pytest.mark.parametrize("digits", [505, 5000])
def test_analytic_sha_omits_oversized_report_for_positive_denominator(
    digits: int,
) -> None:
    period = replace(PERIOD, error=PERIOD.reported - Fraction(1, 10**digits))
    assert period.bounds()[0] > 0
    assert (
        generate_analytic_sha_from_factors(
            LEADING, TORSION, period, REGULATOR, TAMAGAWA
        )
        is None
    )


def test_analytic_sha_omits_oversized_exact_radius() -> None:
    # The two independent denominators fit separately. Their quotient does not.
    leading = replace(LEADING, error=Fraction(1, 10**4200))
    period = replace(PERIOD, error=Fraction(1, 10**4200 + 1))
    assert (
        generate_analytic_sha_from_factors(
            leading, TORSION, period, REGULATOR, TAMAGAWA
        )
        is None
    )


def test_exact_replay_matches_the_attachment_and_uses_recentered_radius() -> None:
    witness = generate_analytic_sha_from_factors(
        replace(LEADING, reported=9 * PERIOD.reported / TORSION.value**2),
        TORSION,
        PERIOD,
        REGULATOR,
        TAMAGAWA,
    )
    assert witness is not None
    assert witness.sha == 9
    fact = AnalyticShaFact(
        witness, witness.error + abs(Fraction(witness.sha_an) - witness.sha)
    )
    attachment = LeanProofAttachment(CURVE, 0, 9, "ns.exactSha")
    replay = generate_analytic_sha_from_attachment(fact, attachment)
    assert replay is not None
    assert replay.json_fields()["sha_primes"] == [3]
    assert replay.attachment is attachment
    assert (
        generate_analytic_sha_from_attachment(
            replace(fact, recentered_error=Fraction(1)), attachment
        )
        is None
    )
    assert (
        generate_analytic_sha_from_attachment(fact, replace(attachment, order=1))
        is None
    )
    assert (
        generate_analytic_sha_from_attachment(fact, replace(attachment, value=8))
        is None
    )


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_generated_reports_replay_the_pinned_rank_zero_curve(tmp_path: Path) -> None:
    witness = generate_analytic_sha_from_factors(
        LEADING, TORSION, PERIOD, REGULATOR, TAMAGAWA
    )
    assert witness is not None
    center = Fraction(witness.sha_an)
    radius = witness.error + abs(center - witness.sha)
    fixture = json.loads(FIXTURE.read_text(encoding="utf-8"))
    saved_witness = replace(
        witness,
        sha_an=fixture["sha_an"],
        error=Fraction(fixture["sha_an_evidence"]["error"]),
    )
    saved_radius = saved_witness.error + abs(
        Fraction(saved_witness.sha_an) - saved_witness.sha
    )
    replay = generate_analytic_sha_from_attachment(
        AnalyticShaFact(saved_witness, saved_radius),
        LeanProofAttachment(CURVE, 0, 1, "withEquality"),
    )
    assert replay is not None

    factor_request = json.dumps({**fixture, **witness.json_fields()})
    wrong_radius = json.dumps(
        {**fixture, **witness.json_fields(), "sha_an_evidence": {"error": "0"}}
    )
    nonpositive_denominator = json.dumps(
        {**fixture, **witness.json_fields(), "real_period_evidence": {"error": "8"}}
    )
    exact_request = json.dumps({"ainvs": fixture["ainvs"], **replay.json_fields()})
    wrong_primes = json.dumps(
        {"ainvs": fixture["ainvs"], **replay.json_fields(), "sha_primes": [2]}
    )
    wide_request = json.dumps(
        {
            "ainvs": fixture["ainvs"],
            **replace(witness, sha_an="1.000", error=Fraction(2)).json_fields(),
            "sha_primes": [],
        }
    )
    source = tmp_path / "ReplayAnalyticSha.lean"
    source.write_text(
        f"""import VerifiedLmfdbTests.Fixtures.AnalyticSha

open Lean Elab Command VerifiedLmfdb Curve17a4Sha

set_option maxRecDepth 8000

section
variable {{r : ℕ}} [rank : GivenRankZero r]

certify_ec Generated from_json_string r#"{factor_request}"# with_proofs rankProof

def generatedFact : AnalyticShaFact Inputs.curve :=
  Generated.certificate.analyticSha.get (by rfl)

example : generatedFact.order = 0 ∧ generatedFact.value = 1 := ⟨rfl, rfl⟩

example : generatedFact.error.val = ({radius.numerator} / {radius.denominator} : ℚ) := by
  change ({witness.error.numerator} / {witness.error.denominator} : ℚ) +
    |({center.numerator} / {center.denominator} : ℚ) - {witness.sha}| = _
  decide +kernel

example : generatedFact.exact_eq.isNone = true := rfl

private meta def expectRejected (name : Name) (check : String) (cmd : Syntax) :
    CommandElabM Unit := do
  let state ← get
  let diagnostics ← try
    elabCommand cmd
    let errors := (← get).messages.toList.filter (·.severity == .error)
    errors.mapM fun error => error.data.toString
  catch error =>
    pure [← error.toMessageData.toString]
  let env ← getEnv
  set state
  unless diagnostics.any (fun d => (d.splitOn check).length > 1) do
    throwError "Expected {{check}} to reject {{name}}, received {{diagnostics}}"
  if env.contains (name ++ `certificate) then
    throwError "Rejected {{name}} leaked a certificate"

run_cmd do
  expectRejected `WrongRadius "WrongRadius.sha_an_report_matches"
    (← `(certify_ec WrongRadius from_json_string r#"{wrong_radius}"# with_proofs rankProof))
  expectRejected `NonpositiveDenominator "NonpositiveDenominator.sha_an_report_matches"
    (← `(certify_ec NonpositiveDenominator from_json_string
      r#"{nonpositive_denominator}"# with_proofs rankProof))

variable [equality : GivenShaEquality r]

certify_ec Exact from_json_string r#"{exact_request}"# with_proofs {replay.attachment.reference}
certify_ec Wide from_json_string r#"{wide_request}"# with_proofs wideAttachment

example : (Wide.certificate.analyticSha.get (by rfl)).error.val = 2 := rfl
example : (Wide.certificate.analyticSha.get (by rfl)).primes.isNone = true := rfl

run_cmd do
  unless (← getEnv).contains `Exact.sha_exact && (← getEnv).contains `Exact.sha_primes_exact do
    throwError "Exact replay omitted a checked Sha conclusion"
  for name in [`Generated.sha_exact, `Wide.sha_exact, `Wide.sha_primes_exact] do
    if (← getEnv).contains name then throwError "Unexpected exact Sha conclusion: {{name}}"
  expectRejected `WrongPrimes "WrongPrimes.sha_prime_report_matches"
    (← `(certify_ec WrongPrimes from_json_string r#"{wrong_primes}"#
      with_proofs {replay.attachment.reference}))
  for name in [``Generated.certificate, ``Exact.sha_exact, ``Exact.sha_primes_exact] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected analytic Sha axiom: {{ax}}"

end
""",
        encoding="utf-8",
    )
    invoke([str(source)])
