"""Replay generated higher Mellin schedules through the Lean certificate command."""

import json
import os
from dataclasses import asdict, replace
from fractions import Fraction
from pathlib import Path

import pytest

from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.mellin_derivative import (
    ConductorFact,
    DirichletCoefficientsFact,
    MellinMomentPayload,
    RootNumberFact,
    generate_mellin_moment,
)

FIXTURES = Path(__file__).parent / "fixtures/lmfdb"


def inputs(
    label: str,
) -> tuple[dict, ConductorFact, RootNumberFact, DirichletCoefficientsFact]:
    source = json.loads((FIXTURES / f"{label}-mellin.json").read_text(encoding="utf-8"))
    equation = Equation(*source["ainvs"])
    return (
        source,
        ConductorFact(equation, source["conductor"]),
        RootNumberFact(equation, source["global_root_number"]),
        DirichletCoefficientsFact(equation, tuple(source["anlist"][1:])),
    )


def test_mellin_budget_and_curve_identity() -> None:
    _, conductor, sign, prefix = inputs("389.a1")
    candidate = generate_mellin_moment(
        2,
        conductor,
        sign,
        prefix,
        max_cutoff=40,
        max_steps_per_unit=1,
        max_precision_bits=24,
    )
    assert candidate is not None
    assert candidate.order == 2
    assert 2 <= candidate.cutoff <= 40
    assert candidate.steps_per_unit == 1
    assert 1 <= candidate.precision_bits <= 24
    assert 0 < Fraction(candidate.tail_upper) < 1
    assert (
        generate_mellin_moment(
            2,
            conductor,
            sign,
            prefix,
            max_cutoff=2,
            max_steps_per_unit=1,
            max_precision_bits=24,
        )
        is None
    )
    assert (
        generate_mellin_moment(
            2,
            conductor,
            sign,
            replace(prefix, values=(1,)),
            max_cutoff=40,
            max_steps_per_unit=1,
            max_precision_bits=24,
        )
        is None
    )
    assert (
        generate_mellin_moment(
            2,
            conductor,
            replace(sign, equation=Equation(0, 0, 1, -1, 0)),
            prefix,
            max_cutoff=40,
            max_steps_per_unit=1,
            max_precision_bits=24,
        )
        is None
    )


def test_mellin_omits_an_oversized_tail() -> None:
    _, conductor, sign, prefix = inputs("389.a1")
    assert (
        generate_mellin_moment(
            2300,
            conductor,
            sign,
            prefix,
            max_cutoff=16000,
            max_steps_per_unit=1,
            max_precision_bits=24,
        )
        is None
    )


def test_mellin_parity_uses_the_minimum_valid_schedule() -> None:
    _, conductor, sign, prefix = inputs("37.a1")
    assert generate_mellin_moment(
        2,
        conductor,
        sign,
        prefix,
        max_cutoff=2,
        max_steps_per_unit=1,
        max_precision_bits=1,
    ) == MellinMomentPayload(2, 1, 2, 1, "0/1")
    assert (
        generate_mellin_moment(
            1,
            conductor,
            sign,
            prefix,
            max_cutoff=2,
            max_steps_per_unit=1,
            max_precision_bits=1,
        )
        is None
    )


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_generated_mellin_payloads_replay_in_lean(tmp_path: Path) -> None:
    source, conductor, sign, prefix = inputs("389.a1")
    candidate = generate_mellin_moment(
        2,
        conductor,
        sign,
        prefix,
        max_cutoff=40,
        max_steps_per_unit=1,
        max_precision_bits=24,
    )
    assert candidate is not None
    parity_source, parity_conductor, parity_sign, parity_prefix = inputs("37.a1")
    parity = generate_mellin_moment(
        2,
        parity_conductor,
        parity_sign,
        parity_prefix,
        max_cutoff=2,
        max_steps_per_unit=1,
        max_precision_bits=1,
    )
    assert parity is not None

    accepted = json.dumps({**source, "mellin_moment": asdict(candidate)})
    cutoff = json.dumps(
        {**source, "mellin_moment": asdict(replace(candidate, cutoff=2))}
    )
    tail = json.dumps(
        {**source, "mellin_moment": asdict(replace(candidate, tail_upper="0/1"))}
    )
    vanishing = json.dumps({**parity_source, "mellin_moment": asdict(parity)})
    damaged = json.dumps(
        {
            **source,
            "anlist": [0, 1, 2, *source["anlist"][3:]],
            "mellin_moment": asdict(candidate),
        }
    )
    replay = tmp_path / "ReplayMellinDerivative.lean"
    replay.write_text(
        f"""import VerifiedLmfdb.Tactic.CertifyEC

open Lean Elab Command VerifiedLmfdb

certify_ec Generated from_json_string r#"{accepted}"#
certify_ec Vanishing from_json_string r#"{vanishing}"#

def second := Generated.certificate.mellinMoment.get (by rfl)
def parity := Vanishing.certificate.mellinMoment.get (by rfl)

example : second.fst = 2 ∧ 0 < second.snd.lo ∧ second.snd.lo < second.snd.hi := by
  decide +kernel
example : parity.fst = 2 ∧ parity.snd.lo = 0 ∧ parity.snd.hi = 0 := by decide +kernel

#eval IO.println s!"Checked Mellin interval: [{{second.snd.lo}}, {{second.snd.hi}}]"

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
  expectRejected `ShortCutoff "ShortCutoff.mellin_moment_valid"
    (← `(certify_ec ShortCutoff from_json_string r#"{cutoff}"#))
  expectRejected `ShortTail "ShortTail.mellin_moment_valid"
    (← `(certify_ec ShortTail from_json_string r#"{tail}"#))
  expectRejected `DamagedPrefix "DamagedPrefix.dirichlet_coefficients_value_valid"
    (← `(certify_ec DamagedPrefix from_json_string r#"{damaged}"#))
  for name in [``Generated.certificate, ``Vanishing.certificate] do
    for ax in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected Mellin certificate axiom: {{ax}}"
""",
        encoding="utf-8",
    )
    output = invoke([str(replay)])
    assert "Checked Mellin interval: [" in output
    print(output)
