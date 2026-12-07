"""Check that Mathlib fix plans can only change tracked project sources."""

import subprocess
from pathlib import Path

import pytest

from verified_lmfdb.lean import repository_lint
from verified_lmfdb.lean.repository_lint import Diagnostic


def test_preview_filters_warnings_and_does_not_edit_sources(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    root = tmp_path.resolve()
    source = root / "Tracked.lean"
    source.write_text("def before := 1\n")
    path = Diagnostic("Tracked.lean", 1, 4, "warning", "test", "test warning")
    outside = Diagnostic(
        "../Dependency.lean", 1, 4, "warning", "test", "external warning"
    )

    def fake_fixer(_root: Path, staged: Path, diagnostics: list[Diagnostic]) -> None:
        assert diagnostics == [path]
        (staged / "Tracked.lean").write_text("def after := 1\n")

    monkeypatch.setattr(repository_lint, "upstream_fixes", fake_fixer)
    monkeypatch.setattr(
        repository_lint.lock,
        "run",
        lambda *args, **kwargs: subprocess.CompletedProcess([], 0),
    )
    assert repository_lint.staged_fixes(
        root, ["Tracked.lean"], [path, outside], fix=True, apply=False
    )
    assert "+def after := 1" in capsys.readouterr().out
    assert source.read_text() == "def before := 1\n"


@pytest.mark.parametrize(
    "license_notice",
    ["SPDX-License-Identifier: GPL-2.0-or-later", "Released under Apache 2.0 license"],
)
def test_apply_rejects_an_edit_to_an_attribution_header(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, license_notice: str
) -> None:
    root = tmp_path.resolve()
    source = root / "Wild.lean"
    original = f"/-\nCopyright original\n{license_notice}\n-/\n"
    source.write_text(original)

    def fake_fixer(_root: Path, staged: Path, _diagnostics: list[Diagnostic]) -> None:
        (staged / "Wild.lean").write_text(original.replace("original", "changed"))

    monkeypatch.setattr(repository_lint, "upstream_fixes", fake_fixer)
    monkeypatch.setattr(
        repository_lint.lock,
        "run",
        lambda *args, **kwargs: subprocess.CompletedProcess([], 0),
    )
    with pytest.raises(ValueError, match="changed the attribution header"):
        repository_lint.staged_fixes(root, ["Wild.lean"], [], fix=True, apply=True)
    assert source.read_text() == original
