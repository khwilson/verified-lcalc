"""Check equation-derived discriminant proposals and their typed Lean output."""

import json
import os
from dataclasses import replace
from pathlib import Path

import pytest

from verified_lmfdb.produce.discriminant import Discriminant, prime_factors
from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.knowl import GENERATORS, Status, certificate_check, generate

KNOWL = "ec.discriminant"
LEAN_REQUIRED = pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
ROOT = Path(__file__).resolve().parent
MATRIX = ROOT / "VerifiedLmfdbTests" / "Fixtures" / "LmfdbCI.lean"


@pytest.mark.parametrize(
    ("n", "factors"), [(1, []), (37, [37]), (7168, [2] * 10 + [7])]
)
def test_repeated_prime_factors(n: int, factors: list[int]) -> None:
    assert prime_factors(n) == factors


@pytest.mark.parametrize("route", ["trace_hash", "ec.q.cremona_label"])
def test_proof_attachment_route_is_not_attempted(route: str, tmp_path: Path) -> None:
    output = tmp_path / "output.json"
    result = generate(route, tmp_path / "absent.json", output)
    assert (result.status, result.reason.split(":")[0]) == (
        Status.NOT_ATTEMPTED,
        "needs_lean_proof_attachment",
    )
    assert not output.exists()


def test_scaled_equation_is_not_reported_as_minimal(tmp_path: Path) -> None:
    source = tmp_path / "input.json"
    output = tmp_path / "output.json"
    source.write_text(json.dumps({"ainvs": [0, 0, 8, -16, 0], "absD": 37}))
    result = generate(KNOWL, source, output)
    assert result.status == Status.NOT_ATTEMPTED
    assert "at 2" in result.reason
    assert not output.exists()


@LEAN_REQUIRED
def test_discriminant_group_checks_all_ten_ci_curves_in_lean(tmp_path: Path) -> None:
    check = tmp_path / "Check.lean"
    fragments = ["import VerifiedLmfdb.Tactic.CertifyEC\n"]
    inputs = MATRIX.read_text().split(' from_json "../../fixtures/lmfdb/')[1:11]
    assert len(inputs) == 10
    for index, entry in enumerate(inputs):
        fixture = ROOT / "fixtures" / "lmfdb" / entry.split('"', 1)[0]
        reference = json.loads(fixture.read_text())
        subject = reference["ainvs"]
        candidate = Discriminant.propose(subject).witness()
        assert candidate["absD"] == int(reference["absD"])
        assert candidate["signD"] == reference["signD"]
        witness = f"witness-{index}.json"
        (tmp_path / witness).write_text(json.dumps({"ainvs": subject, **candidate}))
        fragments.append(certificate_check(GENERATORS[KNOWL], f"Curve{index}", witness))
    check.write_text("\n".join(fragments))
    invoke([str(check)])


@LEAN_REQUIRED
def test_reference_does_not_change_output_and_lean_rejects_incomplete_factors(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = tmp_path / "input.json"
    output = tmp_path / "output.json"
    equation = [0, 1, 0, 0, 4]
    source.write_text(json.dumps({"ainvs": equation, "absD": 7168, "signD": -1}))
    exact = generate(KNOWL, source, output)
    assert exact.status == Status.VERIFIED, exact.reason
    assert exact.reference and exact.reference["absD"] == {
        "status": "match",
        "claimed": [7168, 1],
        "verified": [7168, 1],
    }
    checked = output.read_bytes()

    source.write_text(json.dumps({"ainvs": equation, "absD": 1, "signD": 1}))
    changed = generate(KNOWL, source, output)
    assert changed.status == Status.VERIFIED, changed.reason
    assert changed.reference and changed.reference["absD"] == {
        "status": "mismatch",
        "claimed": [1, 1],
        "verified": [7168, 1],
    }
    assert output.read_bytes() == checked

    def incomplete(ainvs: list[int]) -> dict[str, int | list[int]]:
        proposal = Discriminant.propose(ainvs).witness()
        proposal["minimality"] = [7]
        return proposal

    monkeypatch.setitem(
        GENERATORS, KNOWL, replace(GENERATORS[KNOWL], propose=incomplete)
    )
    rejected = generate(KNOWL, source, output)
    assert rejected.status == Status.REJECTED_BY_CHECKER
    assert output.read_bytes() == checked


@LEAN_REQUIRED
def test_pratt_generation_and_forged_root(tmp_path: Path) -> None:
    prime = 18_446_744_073_709_551_557
    source, output = tmp_path / "curve.json", tmp_path / "witness.json"
    source.write_text(json.dumps({"ainvs": [0, 0, 1, 0, (prime - 1) // 4]}))
    result = generate(KNOWL, source, output, pratt=True)
    assert result.status == Status.VERIFIED, result.reason
    candidate = json.loads(output.read_text())
    assert candidate["minimality"]["primes"] == [3, 3, 3, prime, prime]
    nodes = candidate["minimality"]["pratt"]
    assert nodes[-1]["prime"] == prime

    nodes[-1]["root"] = 1
    output.write_text(json.dumps(candidate))
    check = tmp_path / "Check.lean"
    check.write_text(
        "import VerifiedLmfdb.Tactic.CertifyEC\n"
        'certify_ec Forged from_json "witness.json"\n'
    )
    with pytest.raises(ValueError, match="decide"):
        invoke([str(check)])
