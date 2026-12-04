"""The six-folder replay distinguishes imports from declaration namespaces."""

from pathlib import Path

import pytest

from verified_lmfdb.lean.organize_modules import replace_references


@pytest.mark.parametrize(
    "prefix",
    [
        "import ",
        "import all ",
        "public meta import all ",
        "import /- keep /- nested -/ comment -/ all\n  ",
    ],
)
def test_rewrites_import_target_and_preserves_declaration_lookup(prefix: str) -> None:
    body = """\
import Lean

run_cmd do
  let name := `VerifiedLmfdb.Lmfdb ++ `cases
  unless (← Lean.getEnv).contains name do
    throwError "Missing VerifiedLmfdb.Lmfdb.cases"
"""
    header = f"module\n{prefix}VerifiedLmfdb.Scan -- keep the modifier\n"
    source = header + "import VerifiedLmfdb.Lmfdb\n" + body
    expected = (
        header.replace("VerifiedLmfdb.Scan", "VerifiedLmfdb.Numerics.Scan")
        + "import VerifiedLmfdbTests.Arithmetic.Lmfdb\n"
        + body
    )
    path = Path("tests/consumers/Stacked.lean")
    assert replace_references(path, source) == expected
    assert replace_references(path, expected) == expected


@pytest.mark.parametrize(
    ("file", "variable", "old", "new"),
    [
        (
            "CertificateContracts",
            "backend",
            "VerifiedLmfdb.Scan",
            "VerifiedLmfdb.Numerics.Scan",
        ),
        (
            "RawCertificateData",
            "implementation",
            "VerifiedLmfdb.EllipticCurve.CoefficientCore",
            "VerifiedLmfdb.Numerics.EllipticCurve.CoefficientCore",
        ),
        (
            "TorsionFacts",
            "backend",
            "VerifiedLmfdb.EllipticCurve.TorsionBound",
            "VerifiedLmfdb.Verification.EllipticCurve.TorsionBound",
        ),
        (
            "WitnessLayout",
            "companion",
            "VerifiedLmfdb.NumericalRankSeparation",
            "VerifiedLmfdb.Verification.NumericalRankSeparation",
        ),
    ],
)
def test_rewrites_only_the_known_audit_list(
    file: str, variable: str, old: str, new: str
) -> None:
    path = Path(f"tests/consumers/{file}.lean")
    source = f"""\
import Lean

run_cmd do
  let namespaceName := `{old}
  for {variable} in [`{old}] do
    pure ()
"""
    expected = source.replace(
        f"for {variable} in [`{old}]", f"for {variable} in [`{new}]"
    )
    assert replace_references(path, source) == expected


def test_links_the_ordinary_precision_policy_after_replay() -> None:
    path = Path("VerifiedLmfdb/Assumptions/README.md")
    source = "The ordinary policy is in [Precision.lean](../Precision.lean).\n"
    expected = source.replace("../Precision.lean", "../Numerics/Precision.lean")
    assert replace_references(path, source) == expected
