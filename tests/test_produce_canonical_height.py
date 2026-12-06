"""Replay exact canonical-height proposals through the public Lean command."""

import json
import os
from fractions import Fraction
from pathlib import Path

import pytest

from verified_lmfdb.produce import canonical_height
from verified_lmfdb.produce.canonical_height import generate_canonical_height
from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.equation import Equation

POINT = (Fraction(0), Fraction(0))
HEIGHT_43 = "0.062816507087487649265708791467"


def test_height_proposal_handles_affine_doubles_and_infinity() -> None:
    positive_rank = generate_canonical_height(
        Equation(0, 1, 1, 0, 0), [POINT], [3], precision_bits=16
    )
    assert positive_rank is not None
    assert positive_rank["points"][0]["doubles"] == [
        ("-1/1", "-1/1"),
        ("2/1", "3/1"),
        ("11/49", "20/343"),
    ]
    torsion = generate_canonical_height(
        Equation(0, 0, 0, -1, 0), [POINT], [2], precision_bits=16
    )
    assert torsion is not None
    assert torsion["points"][0]["doubles"] == [None, None]


def test_height_omits_trace_exceeding_rational_size_limits() -> None:
    curve = Equation(0, 1, 1, 0, 0)
    assert generate_canonical_height(curve, [POINT], [8], precision_bits=16) is not None
    assert generate_canonical_height(curve, [POINT], [9], precision_bits=16) is None


def test_height_omits_witness_exceeding_array_limits() -> None:
    curve = Equation(0, 0, 0, -1, 0)
    assert (
        generate_canonical_height(curve, [POINT], [256], precision_bits=16) is not None
    )
    assert generate_canonical_height(curve, [POINT], [257], precision_bits=16) is None
    assert (
        generate_canonical_height(curve, [POINT] * 257, [0] * 257, precision_bits=16)
        is None
    )


def test_height_omits_proposal_exceeding_json_size(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    curve = Equation(0, 0, 0, -1, 0)
    one_row = generate_canonical_height(curve, [POINT], [1], precision_bits=16)
    assert one_row is not None
    monkeypatch.setattr(canonical_height, "MAX_JSON_BYTES", len(json.dumps(one_row)))
    assert generate_canonical_height(curve, [POINT], [1], precision_bits=16) == one_row
    assert (
        generate_canonical_height(curve, [POINT, POINT], [1, 1], precision_bits=16)
        is None
    )


def replay(tmp_path: Path, witness: dict[str, object]) -> None:
    (tmp_path / "witness.json").write_text(json.dumps(witness), encoding="utf-8")
    source = tmp_path / "Check.lean"
    source.write_text(
        "import VerifiedLmfdb.Tactic.CertifyEC\n\n"
        'certify_ec Checked from_json "witness.json"\n'
        "example : Checked.certificate.canonicalHeight.isSome = true := rfl\n",
        encoding="utf-8",
    )
    invoke([str(source)])


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_replay_and_reject_corrupted_height_proposals(tmp_path: Path) -> None:
    ainvs = [0, 1, 1, 0, 0]
    generator = [POINT, (Fraction(0), Fraction(-1))]
    proposed = generate_canonical_height(
        Equation(*ainvs), generator, [4, 4], precision_bits=16
    )
    assert proposed is not None
    request: dict[str, object] = {
        "ainvs": ainvs,
        "gens": [[0, 0, 1], [0, -1, 1]],
        "heights": [HEIGHT_43, HEIGHT_43],
        "heights_evidence": {"errors": ["1/40", "1/40"]},
        "canonical_height_doubling": proposed,
    }
    replay(tmp_path, request)

    def must_reject() -> None:
        with pytest.raises(ValueError, match="canonical_height_doubling_valid"):
            replay(tmp_path, request)

    request["ainvs"] = [0, 2, 1, 0, 0]
    must_reject()
    request["ainvs"] = ainvs

    rows = proposed["points"]
    rows.reverse()
    must_reject()
    rows.reverse()

    original = rows[0]["doubles"][0]
    rows[0]["doubles"][0] = None
    must_reject()
    rows[0]["doubles"][0] = original

    proposed["gap"]["x_identity"]["constant"] += 1
    must_reject()
    proposed["gap"]["x_identity"]["constant"] -= 1

    request["heights_evidence"] = {"errors": [0, "1/40"]}
    must_reject()


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_replay_height_at_infinity(tmp_path: Path) -> None:
    ainvs = [0, 0, 0, -1, 0]
    proposed = generate_canonical_height(
        Equation(*ainvs), [POINT], [4], precision_bits=16
    )
    assert proposed is not None
    replay(
        tmp_path,
        {
            "ainvs": ainvs,
            "gens": [[0, 0, 1]],
            "heights": [0],
            "heights_evidence": {"errors": ["1/40"]},
            "canonical_height_doubling": proposed,
        },
    )
