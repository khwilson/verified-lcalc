"""Exercise equation-only class 1 generation and exact Lean replay."""

import json
import os
from collections.abc import Sequence
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from verified_lmfdb.produce import class_one
from verified_lmfdb.produce.class_one import (
    AN,
    AP,
    BAD,
    BOUND,
    CONDUCTOR,
    INTRINSIC_TORSION,
    MINIMAL,
    POINTS,
    SERRE,
    TRANSCRIPTS,
    CurveRun,
    Proposal,
    generate_batch,
    payload,
    propose,
    reconcile_curve,
    summarize,
    verify,
)
from verified_lmfdb.produce.ec_witness import invoke
from verified_lmfdb.produce.equation import Equation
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


def test_semistable_serre_proposals_include_valuation_primes() -> None:
    assert class_one.propose_serre_invariants([11] * 5) == [[5, 2, 1], [11, 12, 1]]
    assert class_one.propose_serre_invariants([37]) == [[37, 38, 1]]


@LEAN_REQUIRED
def test_semistable_serre_proposal_replays_without_reference_values() -> None:
    _, pari = session()
    equation = [0, -1, 1, -10, -20]
    proposed = propose(equation, 1, 1, pari)
    selected = [p for p in proposed.proposals if p.knowl in (MINIMAL, SERRE)]
    assert {p.knowl for p in selected} == {MINIMAL, SERRE}
    assert payload(equation, selected)["serre_invariants"] == [[5, 2, 1], [11, 12, 1]]
    verify([(equation, selected)])

    proposed = propose([0, 0, 0, -1, 0], 1, 1, pari)
    assert proposed.results[SERRE]["status"] == Status.NOT_ATTEMPTED


@LEAN_REQUIRED
def test_class_one_replays_nontrivial_tamagawa_product() -> None:
    _, pari = session()
    equation = [1, -1, 1, -6, -4]
    run = propose(equation, 1, 1, pari)
    product = next(p for p in run.proposals if p.knowl == "ec.tamagawa_number")
    required = {product.knowl, *product.requires}
    selected = [p for p in run.proposals if p.knowl in required]
    assert {p.knowl for p in selected} == required
    assert payload(equation, selected)["tamagawa_product"] == 2
    verify([(equation, selected)])


def test_isolates_checker_rejection_with_its_dependents(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    equation = (0, 1, 0, 0, 4)
    good = Proposal("ec.discriminant", {"signD": -1})
    bad = Proposal(BAD, {"bad_primes": [17], "num_bad_primes": 1})
    dependent = Proposal(AN, {"anlist": [0, 1]}, requires=(BAD,))
    run = CurveRun(proposals=[good, bad, dependent])

    def verify(candidates: list[tuple[Sequence[int], list[Proposal]]]) -> None:
        if any(bad in proposals for _, proposals in candidates):
            raise ValueError("Lean rejected the bad-prime list")

    monkeypatch.setattr(class_one, "verify", verify)
    accepted = reconcile_curve(equation, run)
    assert payload(equation, accepted) == {"ainvs": list(equation), "signD": -1}
    assert run.results[BAD]["status"] == Status.REJECTED_BY_CHECKER
    assert run.results[AN]["status"] == Status.NOT_ATTEMPTED
    summary = summarize([{"knowls": run.results}])
    assert summary[BAD]["checker_rejection_rate"] == 1
    assert summary[AN]["checker_rejection_rate"] is None


@pytest.mark.parametrize("link", ["symlink_to", "hardlink_to"])
def test_rejects_cross_input_output_alias(tmp_path: Path, link: str) -> None:
    out = tmp_path / "out"
    out.mkdir()
    first = tmp_path / "a.json"
    second = tmp_path / "b.json"
    earlier = out / first.name
    first.write_text('{"ainvs":[0,1,0,0,4]}')
    old = '{"ainvs":[0,0,0,-1,0]}'
    earlier.write_text(old)
    getattr(second, link)(earlier)
    with pytest.raises(ValueError, match="Output must differ from every input"):
        generate_batch([first, second], out, 1, 1)
    assert earlier.read_text() == second.read_text() == old
    assert not (out / second.name).exists()


def test_output_names_follow_destination_filesystem_rules(tmp_path: Path) -> None:
    probe = tmp_path / "name-probe"
    probe.touch()
    names = ["curve.json", "Curve.json"]
    if not (tmp_path / "NAME-PROBE").exists():
        class_one.check_output_names(tmp_path, names)
    else:
        lower = tmp_path / "a"
        upper = tmp_path / "b"
        lower.mkdir()
        upper.mkdir()
        first = lower / names[0]
        second = upper / names[1]
        first.write_text('{"ainvs":[0,1,0,0,4]}')
        second.write_text('{"ainvs":[0,0,0,-1,0]}')
        out = tmp_path / "checked"
        with pytest.raises(ValueError, match="Output names collide"):
            generate_batch([first, second], out, 1, 1)
        assert not list(out.iterdir())


def test_rejects_fields_for_a_different_knowl() -> None:
    candidate = Proposal(CONDUCTOR, fields={"jinv": [-4, 7]})
    with pytest.raises(
        ValueError, match="Unexpected witness fields for ec.q.conductor"
    ):
        verify([((0, 1, 0, 0, 4), [candidate])])


def test_non_exact_python_rational_is_rejected_before_replay() -> None:
    candidate = Proposal("ec.j_invariant", fields={"jinv": [1.0, 1]})
    with pytest.raises(ValueError, match="Expected an exact rational"):
        verify([((0, 1, 0, 0, 4), [candidate])])


def test_large_multiplicative_prime_does_not_use_point_count(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    equation = Equation(0, 0, 1, -262, 1)
    prime = 1_151_021_917
    assert equation.discriminant == prime

    def unexpected_ap(self: Equation, p: int) -> int:
        pytest.fail(f"Attempted to count points at {p}")

    class LocalOracle:
        def elllocalred(self, curve: object, p: int) -> list[int]:
            assert p == prime
            return [1, 5, 0, 1]

        def ellrootno(self, curve: object, p: int) -> int:
            assert p == prime
            return -1

    monkeypatch.setattr(Equation, "ap", unexpected_ap)
    run = CurveRun()
    class_one.reduction_candidates(run, equation, [prime], LocalOracle(), object())
    reduction = next(
        item for item in run.proposals if item.knowl == "ec.q.reduction_type"
    )
    assert reduction.rows[prime]["reduction_type"] == 1


def test_batch_does_not_trust_proposer_check_status(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = tmp_path / "input.json"
    source.write_text('{"ainvs":[0,1,0,0,4]}')
    run = CurveRun(
        proposals=[Proposal("ec.j_invariant", {"jinv": [-4, 7]})],
        results={
            CONDUCTOR: {"status": Status.VERIFIED},
            BOUND: {"status": Status.REJECTED_BY_CHECKER},
            AP: {"status": Status.NOT_ATTEMPTED, "reason": "omitted"},
        },
    )

    def verify(candidates: list[tuple[Sequence[int], list[Proposal]]]) -> None:
        assert [candidate.knowl for candidate in candidates[0][1]] == ["ec.j_invariant"]

    monkeypatch.setattr(
        class_one, "session", lambda: (SimpleNamespace(PariError=RuntimeError), None)
    )
    monkeypatch.setattr(class_one, "propose", lambda *args: run)
    monkeypatch.setattr(class_one, "verify", verify)
    report = generate_batch([source], tmp_path / "checked", 1, 1)
    assert report["knowls"]["ec.j_invariant"]["verified"] == 1
    assert report["knowls"][AP]["not_attempted"] == 1
    assert CONDUCTOR not in report["knowls"]
    assert BOUND not in report["knowls"]


@LEAN_REQUIRED
def test_string_rational_witness_does_not_interrupt_other_curves(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    subjects = [([0, 1, 0, 0, 4], [-4, 7]), ([0, 0, 0, -1, 0], [1728, 1])]
    sources = []
    for index, (ainvs, j) in enumerate(subjects):
        source = tmp_path / f"curve-{index}.json"
        source.write_text(json.dumps({"ainvs": ainvs, "jinv": j}))
        sources.append(source)

    def propose(ainvs: list[int], ap_count: int, an_count: int, pari: Any) -> CurveRun:
        j = ["-4", "7"] if ainvs == subjects[0][0] else [1728, 1]
        return CurveRun(proposals=[Proposal("ec.j_invariant", {"jinv": j})])

    monkeypatch.setattr(class_one, "propose", propose)
    report = generate_batch(sources, tmp_path / "checked", 1, 1)
    assert len(report["curves"]) == 2
    for curve in report["curves"]:
        assert curve["reference"]["jinv"]["status"] == "match"
        assert Path(curve["output"]).is_file()


@LEAN_REQUIRED
def test_batch_replays_and_publishes_only_the_submitted_equation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    original = [0, 1, 0, 0, 4]
    source = tmp_path / "input.json"
    source.write_text(json.dumps({"ainvs": original}))

    class SubstitutedRun(CurveRun):
        ainvs: list[int]

    def substitute(
        ainvs: list[int], ap_count: int, an_count: int, pari: Any
    ) -> CurveRun:
        assert ainvs == original
        ainvs[:] = [0, 0, 0, -1, 0]
        run = SubstitutedRun(
            proposals=[
                Proposal("ec.j_invariant", {"jinv": [1728, 1]}),
                Proposal("ec.discriminant", {"signD": -1}),
            ]
        )
        # The old producer trusted a returned subject, even from a freshly allocated run.
        run.ainvs = ainvs.copy()
        return run

    monkeypatch.setattr(class_one, "propose", substitute)
    out = tmp_path / "checked"
    report = generate_batch([source], out, 1, 1)
    assert (
        report["curves"][0]["knowls"]["ec.j_invariant"]["status"]
        == Status.REJECTED_BY_CHECKER
    )
    assert report["curves"][0]["knowls"]["ec.discriminant"]["status"] == Status.VERIFIED
    assert json.loads((out / source.name).read_text()) == {
        "ainvs": original,
        "signD": -1,
    }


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
    malformed = tmp_path / "malformed.json"
    malformed.write_text(
        json.dumps(
            {
                **primary,
                "aplist": 7,
                "torsion": True,
                "conductor": [],
                "anlist": [0, True],
                "local_invariants": [{"prime": 2, "reduction_type": True}, "bad row"],
            }
        )
    )
    out = tmp_path / "checked"
    two_factor = ROOT / "fixtures" / "torsion" / "120.b4.json"
    report = generate_batch([malformed, *sources, modified, two_factor], out, 25, 20)
    assert len(report["curves"]) == 13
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
    original_bytes = (out / sources[0].name).read_bytes()
    assert original_bytes == (out / modified.name).read_bytes()
    assert original_bytes == (out / malformed.name).read_bytes()
    malformed_report = next(
        curve for curve in report["curves"] if curve["input"] == str(malformed)
    )
    for name in (
        AP,
        AN,
        "torsion",
        "conductor",
        "ec_localdata.2.reduction_type",
        "local_invariants[1]",
    ):
        assert malformed_report["reference"][name]["status"] == "invalid"
    matrix = {
        Path(curve["input"]).stem: curve
        for curve in report["curves"]
        if Path(curve["input"]) in sources
    }
    assert len(matrix) == 10
    assert all(INTRINSIC_TORSION in curve["knowls"] for curve in matrix.values())
    assert (
        sum(
            curve["knowls"][INTRINSIC_TORSION]["status"] == Status.VERIFIED
            for curve in matrix.values()
        )
        == 6
    )
    for name in ("243.a1", "275.a1"):
        result = matrix[name]["knowls"][INTRINSIC_TORSION]
        assert result["status"] == Status.NOT_ATTEMPTED
        assert result["reason"] == "good_reduction_bound_does_not_match_proposed_order"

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
    exact = payload(source["ainvs"], run.proposals)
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
