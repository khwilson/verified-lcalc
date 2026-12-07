"""Generate terminal Tate models and replay their exact Tamagawa facts."""

import json
import os
from dataclasses import dataclass
from pathlib import Path

import pytest

from verified_lmfdb.lean import lock
from verified_lmfdb.paths import ROOT
from verified_lmfdb.produce.ec_witness import LAKE
from verified_lmfdb.produce.equation import Equation
from verified_lmfdb.produce.tate import _residue
from verified_lmfdb.produce.tate.tamagawa import (
    BadReductionFact,
    LocalTamagawaWitness,
    generate_tamagawa_numbers,
)
from verified_lmfdb.produce.tate.tamagawa_product import (
    complete_tamagawa_replay,
    generate_tamagawa_product,
)


@dataclass(frozen=True)
class Fixture:
    ainvs: tuple[int, int, int, int, int]
    factors: tuple[int, ...]

    @property
    def roster(self) -> BadReductionFact:
        return BadReductionFact(Equation(*self.ainvs), tuple(sorted(set(self.factors))))

    @property
    def saved_witness(self) -> dict[str, object]:
        return {
            "ainvs": self.ainvs,
            "minimality": self.factors,
            "bad_primes": self.roster.primes,
        }

    def rows(self) -> list[LocalTamagawaWitness]:
        roster = self.roster
        return generate_tamagawa_numbers(roster.equation, roster)

    def complete(self) -> dict[str, object]:
        payload = complete_tamagawa_replay(self.saved_witness, self.roster, self.rows())
        assert payload is not None
        return payload


C24 = Fixture((0, -1, 0, -4, 4), (2,) * 8 + (3, 3))
C32 = Fixture((0, 0, 0, -11, -14), (2,) * 9)
CUBIC = Fixture((0, 0, 0, -25, 0), (2,) * 6 + (5,) * 6)
SPLIT = Fixture((0, -1, 1, -10, -20), (11,) * 5)
TAME = Fixture((1, 0, 1, -1, -2), (2, 5, 5, 5, 5))


def test_generates_starred_multiplicative_and_tame_rows() -> None:
    assert [
        (row["prime"], row["kodaira_symbol"], row["tamagawa_number"])
        for row in C24.rows()
    ] == [(2, -5, 4), (3, 6, 2)]
    assert [
        (row["prime"], row["kodaira_symbol"], row["tamagawa_number"])
        for row in SPLIT.rows()
    ] == [(11, 9, 5)]
    tame = next(row for row in TAME.rows() if row["prime"] == 5)
    assert (tame["kodaira_symbol"], tame["tamagawa_number"]) == (4, 3)
    assert C32.rows()[0]["residue"].get("roots") == []
    assert C24.complete()["tamagawa_product"] == 8
    assert C32.complete()["tamagawa_product"] == 1


def test_requires_the_full_roster_and_keeps_rows_after_a_search_omission(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    roster = C24.roster
    saved = C24.rows()
    assert generate_tamagawa_numbers(C32.roster.equation, roster) == []
    count_only = BadReductionFact(roster.equation, None)
    assert generate_tamagawa_numbers(roster.equation, count_only) == []
    assert generate_tamagawa_product(count_only, saved) is None
    assert generate_tamagawa_product(roster, [saved[0], saved[0]]) is None
    assert generate_tamagawa_product(roster, [*saved, *C32.rows()]) is None
    monkeypatch.setattr(_residue, "_ROOT_SEARCH_LIMIT", 0)
    partial = C24.rows()
    assert partial == [saved[1]]
    assert complete_tamagawa_replay(C24.saved_witness, roster, partial) is None
    replay = complete_tamagawa_replay(C24.saved_witness, roster, saved)
    assert replay is not None and replay["tamagawa_product"] == 8


def test_complete_replay_binds_the_exact_equation_and_bad_primes() -> None:
    original = C24.saved_witness
    rows = C24.rows()
    translated = {
        **original,
        "ainvs": [0, 143, 0, 6812, 108100],  # The same curve after translating by r=48.
    }
    assert complete_tamagawa_replay(translated, C24.roster, rows) is None
    for bad_primes in (None, [2], [2, 2, 3], [2, 5], [2.0, 3]):
        assert (
            complete_tamagawa_replay(
                {**original, "bad_primes": bad_primes}, C24.roster, rows
            )
            is None
        )
    canonical_strings = {
        **original,
        "ainvs": list(map(str, C24.ainvs)),
        "bad_primes": ["3", "2"],
    }
    replay = complete_tamagawa_replay(canonical_strings, C24.roster, rows)
    assert replay is not None and replay["tamagawa_product"] == 8


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_generated_evidence_replays_in_lean(tmp_path: Path) -> None:
    lines = [
        "import VerifiedLmfdb.Tactic.CertifyEC",
        "open Lean Elab Command VerifiedLmfdb",
        "set_option Elab.async false",
        "set_option maxHeartbeats 1200000",
    ]
    rejects: dict[int, str] = {}

    def certificate(
        name: str, payload: dict[str, object], *, rejects_at: str | None = None
    ) -> None:
        witness = tmp_path / f"{name}.json"
        witness.write_text(json.dumps(payload), encoding="utf-8")
        lines.append(f'certify_ec {name} from_json "{witness.name}"')
        if rejects_at is not None:
            rejects[len(lines)] = rejects_at

    certificate("Curve24", C24.complete())
    certificate("Curve32", C32.complete())
    certificate("Split", SPLIT.complete())
    tame = next(row for row in TAME.rows() if row["prime"] == 5)
    certificate("Tame", {"ainvs": TAME.ainvs, "terminal_tamagawa": [tame]})
    cubic_row = next(row for row in CUBIC.rows() if row["prime"] == 5)
    certificate("Cubic", {"ainvs": CUBIC.ainvs, "terminal_tamagawa": [cubic_row]})
    lines += [
        "def rows24 := (Curve24.certificate.tamagawaNumbers.get (by rfl)).rows",
        "theorem checked24 : (rows24.map fun row => (row.prime.val, row.value, row.symbol)) =",
        "    [(2, 4, .IStar 1), (3, 2, .I 2)] := by decide +kernel",
        "example : (Curve24.certificate.tamagawaProduct.get (by rfl)).value = 8 := by",
        "  decide +kernel",
        "def rows32 := (Curve32.certificate.tamagawaNumbers.get (by rfl)).rows",
        "theorem checked32 : (rows32.map fun row => (row.prime.val, row.value, row.symbol)) =",
        "    [(2, 1, .IStar 0)] := by decide +kernel",
        "example : (Curve32.certificate.tamagawaProduct.get (by rfl)).value = 1 := by",
        "  decide +kernel",
        "example : (Split.certificate.checkedTamagawaRows.map (·.value)) = [5] := by",
        "  decide +kernel",
        "example : (Tame.certificate.checkedTamagawaRows.map (·.value)) = [3] := by",
        "  decide +kernel",
        "example : (Cubic.certificate.checkedTamagawaRows.map (·.value)) = [4] := by",
        "  decide +kernel",
        "run_cmd do",
        "  CertifyEC.auditAxioms ``checked24",
        "  CertifyEC.auditAxioms ``checked32",
    ]
    primary = C24.complete()
    first, second = C24.rows()
    certificate(
        "CountOnly",
        {
            "ainvs": C24.ainvs,
            "minimality": C24.factors,
            "num_bad_primes": 2,
            "terminal_tamagawa": [first],
        },
    )
    lines += [
        "example : CountOnly.certificate.badReduction.any",
        "    (fun fact => fact.primes.isNone && fact.count == some 2) = true := by decide +kernel",
        "example : CountOnly.certificate.tamagawaNumbers.isNone = true := by decide +kernel",
        "example : CountOnly.certificate.tamagawaProduct.isNone = true := by decide +kernel",
        "example : (CountOnly.certificate.checkedTamagawaRows.map (·.value)) = [4] := by",
        "  decide +kernel",
    ]
    certificate(
        "WrongChange",
        {**primary, "terminal_tamagawa": [{**first, "t": first["t"] + 1}, second]},
        rejects_at="terminal_tamagawa_valid",
    )
    certificate(
        "MissingPrime",
        {**primary, "terminal_tamagawa": [first]},
        rejects_at="terminal_tamagawa_complete",
    )
    certificate(
        "FalseRoots",
        {
            "ainvs": CUBIC.ainvs,
            "terminal_tamagawa": [
                {
                    **cubic_row,
                    "residue": {
                        "roots": [0, 1],
                        "bezout_left": [1],
                        "bezout_right": [],
                    },
                }
            ],
        },
        rejects_at="terminal_tamagawa_valid",
    )
    certificate(
        "WrongProduct",
        {**primary, "tamagawa_product": 9},
        rejects_at="tamagawa_product_report_matches",
    )
    source = tmp_path / "GeneratedTamagawa.lean"
    source.write_text("\n".join(lines) + "\n", encoding="utf-8")
    result = lock.run(
        [*LAKE, "--json", str(source)],
        root=ROOT,
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=300,
    )
    errors: dict[int, str] = {}
    for message in map(json.loads, result.stdout.splitlines()):
        if message["severity"] == "error":
            line = message["pos"]["line"]
            errors[line] = errors.get(line, "") + message["data"]
    assert result.returncode == 1 and errors.keys() == rejects.keys(), (
        result.stdout + result.stderr
    )
    for line, check in rejects.items():
        assert check in errors[line], errors[line]
