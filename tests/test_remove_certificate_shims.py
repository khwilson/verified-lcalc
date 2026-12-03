"""The G6 rebaser must handle valid commented/multiline Lean imports."""

import pytest

from verified_lmfdb.lean.remove_certificate_shims import SHIMS, dependencies, rewrite


@pytest.mark.parametrize("module", SHIMS)
@pytest.mark.parametrize(
    "prefix",
    [
        "import ",
        "import\n  ",
        "public\timport\t",
        "meta\nimport\nall\n  ",
        "public /- prefix marker /- nested -/ -/ meta import ",
        "import all ",
        "import -- prefix marker\n  ",
    ],
)
def test_all_shims_expand_valid_headers(module: str, prefix: str) -> None:
    body = f'\ndef retained := "import {module}"\n'
    source = f"/- Header notice. -/\nmodule\n{prefix}{module} -- tail marker\n" + body
    result = rewrite(source)
    header = result[: -len(body)]
    assert module not in header
    assert all(name in header for name in dependencies(module))
    assert result.endswith(body)
    assert result.count("-- tail marker") == 1
    assert result.count("prefix marker") == prefix.count("prefix marker")
    assert result.count("/- nested -/") == prefix.count("/- nested -/")
    assert rewrite(result) == result


def test_import_looking_text_outside_header_is_unchanged() -> None:
    source = (
        "import Lean\n\n/-! Body documentation. -/\n"
        'def text := "import VerifiedLmfdb.Certificate.Support.Transcripts"\n'
        "/-\nimport Lean\nimport VerifiedLmfdb.Certificate.Numerical.Outputs\n-/\n"
    )
    assert rewrite(source) == source
