"""Check sample stability and the attribution of Lean replay diagnostics."""

import hashlib
import json
import subprocess
from pathlib import Path

import pytest

from verified_lmfdb.bench.witness_pipeline import (
    SKIPPED_PROJECTION,
    Candidate,
    allocate_batch_wall,
    producer_provenance,
    read_replay,
    replay_source,
    sample_curves,
)
from verified_lmfdb.bench.witness_profile import read_profile
from verified_lmfdb.paths import MARKERS
from verified_lmfdb.produce.class_one import merge_fields
from verified_lmfdb.produce.knowl import Status


def test_combined_proposals_share_overlapping_prime_rows() -> None:
    candidate = {"ap": [[2, 1], [3, 0]]}
    merge_fields(candidate, {"ap": [[2, 1], [3, 0], [5, -2]]})
    assert candidate == {"ap": [[2, 1], [3, 0], [5, -2]]}
    with pytest.raises(ValueError, match="Conflicting prime coefficient at 3"):
        merge_fields(candidate, {"ap": [[3, 1]]})


def test_sample_is_stable_and_discards_references() -> None:
    data = [
        {"label": label, "ainvs": [0, -1, 1, -10, -20], "analytic_rank": rank}
        for rank, label in enumerate(("11.a1", "37.a1", "112.a2"))
    ]
    original = sample_curves(json.dumps({"inputs": data}).encode(), 2)
    data.reverse()
    for row in data:
        row["analytic_rank"] = 10
    assert sample_curves(json.dumps({"inputs": data}).encode(), 2) == original
    assert len(original) == 2


def test_producer_provenance_uses_imported_checkout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source, verifier = tmp_path / "producer", tmp_path / "verifier"
    package = source / "src" / "verified_lmfdb"
    package.mkdir(parents=True)
    verifier.mkdir()
    for marker in MARKERS:
        (source / marker).touch()
    changed = package / "class_one.py"
    removed = package / "old.py"
    changed.write_text("original\n")
    removed.write_text("old\n")
    subprocess.run(["git", "init", "-q", str(source)], check=True)
    subprocess.run(["git", "add", "."], cwd=source, check=True)
    subprocess.run(
        [
            "git",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "-qm",
            "producer",
        ],
        cwd=source,
        check=True,
    )
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=source, text=True
    ).strip()
    changed.write_text("working producer\n")
    removed.unlink()
    added = package / "helper.py"
    added.write_text("untracked helper\n")
    monkeypatch.chdir(verifier)

    assert producer_provenance(package) == {
        "producer_checkout": str(source.resolve()),
        "producer_revision": revision,
        "producer_source_changes": {
            "src/verified_lmfdb/class_one.py": hashlib.sha256(
                changed.read_bytes()
            ).hexdigest(),
            "src/verified_lmfdb/helper.py": hashlib.sha256(
                added.read_bytes()
            ).hexdigest(),
            "src/verified_lmfdb/old.py": None,
        },
    }


def message(line: int, data: str, severity: str = "information") -> str:
    return json.dumps({"pos": {"line": line}, "data": data, "severity": severity})


def test_replay_reports_each_projection_and_curve_failure(tmp_path: Path) -> None:
    first = Candidate(
        "11.a1",
        tmp_path / "curve-0.json",
        0.1,
        {"rank": "c.analyticRank.isSome", "abc": "c.abcQuality.isSome"},
        {},
        {},
    )
    second = Candidate(
        "37.a1",
        tmp_path / "curve-1.json",
        0.2,
        {"abc": "c.abcQuality.isSome"},
        {},
        {},
    )
    source, commands = replay_source([first, second])
    assert 'from_json "curve-0.json"' in source
    messages = [message(number, "time: 10ms") for number in commands]
    first_abc = next(n for n, item in commands.items() if item == (first, "abc"))
    second_curve = next(n for n, item in commands.items() if item == (second, None))
    second_abc = next(n for n, item in commands.items() if item == (second, "abc"))
    messages.extend(
        [
            message(first_abc, "missing abc", "error"),
            message(second_curve, "bad JSON", "error"),
            message(second_abc, SKIPPED_PROJECTION),
        ]
    )
    read_replay("\n".join(messages), 1, commands)
    assert first.outcomes["rank"]["status"] == Status.VERIFIED
    assert first.outcomes["abc"]["status"] == Status.REJECTED_BY_CHECKER
    assert first.validation_seconds == pytest.approx(0.03)
    assert second.command_error == "bad JSON"
    assert second.outcomes["abc"]["reason"] == "Curve check failed"


@pytest.mark.parametrize("skipped", [True, False])
def test_replay_rejects_skip_inconsistent_with_certificate_error(
    tmp_path: Path, skipped: bool
) -> None:
    candidate = Candidate("11.a1", tmp_path / "curve-0.json", 0, {"j": "true"}, {}, {})
    _, commands = replay_source([candidate])
    curve, projection = commands
    messages = [message(number, "time: 1ms") for number in commands]
    if skipped:
        messages.append(message(projection, SKIPPED_PROJECTION))
    else:
        messages.append(message(curve, "bad JSON", "error"))
    with pytest.raises(ValueError, match="Unexpected projection outcome"):
        read_replay("\n".join(messages), int(not skipped), commands)


def test_replay_does_not_count_missing_timings_as_verified(tmp_path: Path) -> None:
    candidate = Candidate("11.a1", tmp_path / "curve-0.json", 0.1, {}, {}, {})
    _, commands = replay_source([candidate])
    with pytest.raises(ValueError, match="complete command timings"):
        read_replay("", 0, commands)


def test_validation_wall_splits_overhead_for_each_batch(tmp_path: Path) -> None:
    candidates = [
        Candidate(str(i), tmp_path / f"curve-{i}.json", 0, {}, {}, {}, t)
        for i, t in enumerate((1.0, 3.0, 2.0))
    ]
    assert allocate_batch_wall(candidates[:2], 7.0) == 3.0
    assert allocate_batch_wall(candidates[2:], 3.0) == 1.0
    assert [c.validation_wall_seconds for c in candidates] == [2.5, 4.5, 3.0]
    assert sum(c.validation_wall_seconds for c in candidates) == 10.0


def test_profile_keeps_inclusive_proof_and_kernel_timings_separate(
    tmp_path: Path,
) -> None:
    log = tmp_path / "profile.log"
    trace = """[Elab.command] [8.512000] ✅️ #time certify_ec Profiled from_json "witness.json"
  [Elab.command] [7.500000] ✅️ theorem _root_.Profiled.payload_correct : True := by trivial
    [Kernel] [7.300000] ✅️ typechecking declarations [Profiled.payload_correct._proof_1]
    [Kernel] [0.052000] ✅️ typechecking declarations [unrelated]
  [Elab.command] [0.825000] ✅️ theorem Profiled.l_function_coefficients : True := by trivial
"""
    log.write_text(
        "\n".join([message(5, "time: 8512ms"), message(5, trace), "Lake warning"]),
        encoding="utf-8",
    )
    command, elaboration, kernel = read_profile(log)
    assert command == 8.512
    assert elaboration == [
        {"name": "Profiled.payload_correct", "seconds": 7.5},
        {"name": "Profiled.l_function_coefficients", "seconds": 0.825},
    ]
    assert kernel == [{"name": "Profiled.payload_correct._proof_1", "seconds": 7.3}]
