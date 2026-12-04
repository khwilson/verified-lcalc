"""Exercise equation-only class 1 generation and exact Lean replay."""

import json
import os
from copy import deepcopy
from pathlib import Path
from typing import Any

import pytest

from verified_lmfdb.produce import class_one
from verified_lmfdb.produce.class_one import (
    AN,
    AP,
    BOUND,
    CONDUCTOR,
    MINIMAL,
    POINTS,
    TRANSCRIPTS,
    CurveRun,
    Proposal,
    generate_batch,
    payload,
    propose,
    reconcile_curve,
    summarize,
)
from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.knowl import Status
from verified_lmfdb.produce.pari import session

ROOT = Path(__file__).resolve().parent
MATRIX = ROOT / "VerifiedLmfdbTests" / "Fixtures" / "LmfdbCI.lean"
LEAN_REQUIRED = pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)


def ci_curves() -> list[Path]:
    entries = MATRIX.read_text().split(' from_json "../../fixtures/lmfdb/')[1:11]
    return [ROOT / "fixtures" / "lmfdb" / entry.split('"', 1)[0] for entry in entries]


def test_isolates_checker_rejection_with_its_dependents(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    equation = [0, 1, 0, 0, 4]
    good = Proposal("good", "true", {"absD": 7168})
    bad = Proposal("bad", "false", {"bad_primes": [17]})
    dependent = Proposal("dependent", "true", {"anlist": [0, 1]}, requires=("bad",))
    run = CurveRun(equation, proposals=[good, bad, dependent])

    def verify(candidates: list[tuple[list[int], list[Proposal]]]) -> None:
        if any(bad in proposals for _, proposals in candidates):
            raise ValueError("Lean rejected the bad-prime list")

    monkeypatch.setattr(class_one, "verify", verify)
    accepted = reconcile_curve(run)
    assert payload(equation, accepted) == {"ainvs": equation, "absD": 7168}
    assert run.results["bad"]["status"] == Status.REJECTED_BY_CHECKER
    assert run.results["dependent"]["status"] == Status.NOT_ATTEMPTED
    summary = summarize([{"knowls": run.results}])
    assert summary["bad"]["checker_rejection_rate"] == 1
    assert summary["dependent"]["checker_rejection_rate"] is None


@LEAN_REQUIRED
def test_ten_curves_generate_and_changed_reference_keeps_the_same_witness(
    tmp_path: Path,
) -> None:
    sources = ci_curves()
    assert len(sources) == 10
    primary = json.loads(sources[0].read_text())
    changed: dict[str, Any] = {
        **primary,
        "absD": 1,
        "signD": 1,
        "conductor": 17,
        "global_root_number": 1,
        "bad_primes": [17],
        "torsion": 1,
        "torsion_structure": [],
        "torsion_generators": [[0, 0, 1]],
        "local_data": {"at_two": None, "at_three": None},
        "anlist": [0, 1, 666],
        "aplist": [666],
    }
    changed["local_invariants"][0]["discriminant_valuation"] = 1
    modified = tmp_path / "changed.json"
    modified.write_text(json.dumps(changed))
    out = tmp_path / "checked"
    two_factor = ROOT / "fixtures" / "torsion" / "120.b4.json"
    report = generate_batch([*sources, modified, two_factor], out, 25, 20)
    assert len(report["curves"]) == 12
    for curve in report["curves"]:
        assert "error" not in curve, curve
        assert not {
            knowl: status["reason"]
            for knowl, status in curve["knowls"].items()
            if status["status"] == Status.REJECTED_BY_CHECKER
        }
        for knowl in (
            MINIMAL,
            TRANSCRIPTS,
            CONDUCTOR,
            AP,
            AN,
            BOUND,
            POINTS,
            "ec.discriminant",
            "ec.local_root_number",
            "ec.discriminant_valuation",
        ):
            assert curve["knowls"][knowl]["status"] == Status.VERIFIED, curve
        assert curve["knowls"]["trace_hash"]["reason"].startswith(
            "needs_lean_proof_attachment"
        )
    assert (out / sources[0].name).read_bytes() == (out / modified.name).read_bytes()
    assert json.loads((out / two_factor.name).read_text())["torsion_structure"] == [
        2,
        4,
    ]
    assert report["knowls"][AP]["checker_rejection_rate"] == 0
    changed_report = next(
        curve for curve in report["curves"] if curve["input"] == str(modified)
    )
    for name in (
        "absD",
        "signD",
        "conductor",
        "global_root_number",
        "bad_primes",
        "torsion",
        "torsion_structure",
        AN,
        AP,
        "ec_localdata.2.discriminant_valuation",
    ):
        assert changed_report["reference"][name]["status"] == "mismatch", name


@LEAN_REQUIRED
def test_checker_rejects_corrupted_finite_proposals(tmp_path: Path) -> None:
    source = json.loads(ci_curves()[0].read_text())
    _, pari = session()
    run = propose(source["ainvs"], 3, 3, pari)
    exact = payload(run.ainvs, run.proposals)
    corruptions = {
        "BadFactors": ("minimality", ["2"]),
        "BadTate": ("local_data", {**exact["local_data"], "at_two": None}),
        "BadAp": ("ap", [[2, 99]]),
        "BadAn": ("anlist", [0, 1, 99]),
        "BadBound": ("torsion_bound", {**exact["torsion_bound"], "bound": 99}),
        "BadOrder": ("torsion_generator_orders", [3]),
    }
    bad_local = deepcopy(exact["local_invariants"])
    bad_local[0]["discriminant_valuation"] = 99
    corruptions["BadLocal"] = ("local_invariants", bad_local)
    check = tmp_path / "Check.lean"
    fragments = ["import VerifiedLmfdb.Tactic.CertifyEC", "set_option Elab.async false"]
    for name, (field, value) in corruptions.items():
        filename = f"{name}.json"
        (tmp_path / filename).write_text(json.dumps({**exact, field: value}))
        fragments.append(f'certify_ec {name} from_json "{filename}"')
    check.write_text("\n".join(fragments) + "\n")
    with pytest.raises(ValueError) as failure:
        invoke([str(check)])
    for name in corruptions:
        assert name in str(failure.value), str(failure.value)
