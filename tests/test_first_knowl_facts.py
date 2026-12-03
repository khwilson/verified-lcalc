"""The bulk type migration must be rerunnable and refuse edits before writes."""

from pathlib import Path

import pytest

from verified_lmfdb.lean.first_knowl_facts import NEW_FILES, PATCHES, migrate


@pytest.fixture
def migrated(tmp_path: Path) -> Path:
    # Freeze this migration's own stage; later Fact groups may legitimately change
    # the live source. Unit cases exercise edited regions in this canonical stage.
    for relative, source in NEW_FILES.items():
        path = tmp_path / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
    grouped: dict[str, list[str]] = {}
    for relative, _, after in PATCHES:
        grouped.setdefault(relative, []).append(after)
    for relative, regions in grouped.items():
        path = tmp_path / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            "\n-- Unchanged source between migration regions.\n".join(regions)
        )
    return tmp_path


def sources(root: Path) -> dict[Path, bytes]:
    return {path.relative_to(root): path.read_bytes() for path in root.rglob("*.lean")}


def test_already_migrated_is_unchanged(migrated: Path) -> None:
    before = sources(migrated)
    migrate(migrated)
    assert sources(migrated) == before


@pytest.mark.parametrize(
    "relative,old,new",
    [
        (
            "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
            "semistable : Option (SemistableFact curve)",
            "semistable : Option Bool",
        ),
        (
            "VerifiedLmfdb/Certificate/Facts.lean",
            "value : ℕ",
            "value : ℤ",
        ),
    ],
)
def test_edited_region_is_refused_without_writes(
    migrated: Path, relative: str, old: str, new: str
) -> None:
    path = migrated / relative
    text = path.read_text()
    assert old in text
    path.write_text(text.replace(old, new, 1))
    before = sources(migrated)
    with pytest.raises(SystemExit, match="reconcile before migrating"):
        migrate(migrated)
    assert sources(migrated) == before


@pytest.mark.parametrize(
    "relative,old,new",
    [
        (
            "VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean",
            "discriminant : Option (DiscriminantFact curve)",
            "discriminant : Option Bool",
        ),
        (
            "VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean",
            "public import VerifiedLmfdb.Certificate.Facts",
            "public import VerifiedLmfdb.Certificate.OtherFacts",
        ),
        (
            "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
            "public import VerifiedLmfdb.Verification.KnowlFacts",
            "public import VerifiedLmfdb.Verification.OtherFacts",
        ),
        (
            "VerifiedLmfdb/Tactic/CertifyECArithmeticFacts.lean",
            "let minimality := rootIdent (base ++ `global_minimality_fact)",
            "let editedMinimality := rootIdent (base ++ `global_minimality_fact)",
        ),
        (
            "VerifiedLmfdb/Tactic/CertifyECRecord.lean",
            "let arithmeticName :=",
            "let editedArithmeticName :=",
        ),
        (
            "VerifiedLmfdb/Tactic/CertifyEC.lean",
            "GlobalMinimalityFact.ofTranscript",
            "GlobalMinimalityFact.editedConstructor",
        ),
    ],
)
def test_edited_insertion_is_refused_without_writes(
    migrated: Path, relative: str, old: str, new: str
) -> None:
    path = migrated / relative
    text = path.read_text()
    assert old in text
    path.write_text(text.replace(old, new, 1))
    before = sources(migrated)
    with pytest.raises(SystemExit, match="reconcile before migrating"):
        migrate(migrated)
    assert sources(migrated) == before
