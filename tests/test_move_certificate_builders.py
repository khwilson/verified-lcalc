"""Module migration must preserve the identically named mathematical data type."""

import pytest

from verified_lmfdb.lean.move_certificate_builders import rewrite_references


def test_the_loose_module_moves_without_renaming_the_certificate_type() -> None:
    source = """\
public import VerifiedLmfdb.Certificate
import VerifiedLmfdb.Certificate -- artifact checker
import VerifiedLmfdb.Certificate.Witnesses

#check VerifiedLmfdb.Certificate
example (bs : List VerifiedLmfdb.Box) : Type := VerifiedLmfdb.Certificate bs
"""
    migrated = rewrite_references(source)
    assert (
        migrated
        == """\
public import VerifiedLmfdb.Verification.ArtifactCheck
import VerifiedLmfdb.Verification.ArtifactCheck -- artifact checker
import VerifiedLmfdb.Certificate.Witnesses

#check VerifiedLmfdb.Certificate
example (bs : List VerifiedLmfdb.Box) : Type := VerifiedLmfdb.Certificate bs
"""
    )
    assert rewrite_references(migrated) == migrated


@pytest.mark.parametrize(
    "prefix",
    [
        "import ",
        "import all ",
        "meta import ",
        "meta import all ",
        "public import ",
        "public import all ",
        "public meta import ",
        "public meta import all ",
        "import\n  ",
        "import all\n  ",
        "public meta import\n  all\n  ",
        "  public\nmeta\nimport\nall\n",
    ],
)
def test_import_modifiers_and_multiline_headers(prefix: str) -> None:
    source = prefix + "VerifiedLmfdb.Certificate\n#check VerifiedLmfdb.Certificate\n"
    expected = (
        prefix
        + "VerifiedLmfdb.Verification.ArtifactCheck\n#check VerifiedLmfdb.Certificate\n"
    )
    assert rewrite_references(source) == expected
    assert rewrite_references(expected) == expected


@pytest.mark.parametrize("suffix", [".Witnesses", "'", "Other"])
def test_other_module_names_are_preserved(suffix: str) -> None:
    source = f"import VerifiedLmfdb.Certificate{suffix}\n"
    assert rewrite_references(source) == source
