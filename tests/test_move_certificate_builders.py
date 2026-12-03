"""Module migration must preserve the identically named mathematical data type."""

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
