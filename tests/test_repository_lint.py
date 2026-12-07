"""Check that Mathlib fix plans can only change tracked project sources."""

import os
import subprocess
from contextlib import nullcontext
from dataclasses import replace
from pathlib import Path

import pytest
from typer.testing import CliRunner

from verified_lmfdb.cli import app
from verified_lmfdb.lean import repository_lint
from verified_lmfdb.lean.repository_lint import Diagnostic
from verified_lmfdb.paths import ROOT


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
        root, {source.name: source.read_bytes()}, [path, outside], fix=True, apply=False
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
    other = root / "Other.lean"
    other.write_text("def before := 1\n")

    def fake_fixer(_root: Path, staged: Path, _diagnostics: list[Diagnostic]) -> None:
        (staged / "Other.lean").write_text("def after := 1\n")
        (staged / "Wild.lean").write_text(original.replace("original", "changed"))

    monkeypatch.setattr(repository_lint, "upstream_fixes", fake_fixer)
    monkeypatch.setattr(
        repository_lint.lock,
        "run",
        lambda *args, **kwargs: subprocess.CompletedProcess([], 0),
    )
    with pytest.raises(ValueError, match="changed the attribution header"):
        repository_lint.staged_fixes(
            root,
            {file.name: file.read_bytes() for file in (other, source)},
            [],
            fix=True,
            apply=True,
        )
    assert source.read_text() == original
    assert other.read_text() == "def before := 1\n"


@pytest.mark.parametrize("flags", [[], ["--plan"], ["--apply"]])
def test_text_driver_failure_is_fatal_in_every_mode(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, flags: list[str]
) -> None:
    monkeypatch.setattr(repository_lint, "checkout", lambda: tmp_path)
    monkeypatch.setattr(
        repository_lint.lock, "held_or_exit", lambda *a, **kw: nullcontext()
    )
    monkeypatch.setattr(repository_lint, "tracked_sources", lambda _root: [])
    monkeypatch.setattr(repository_lint, "build_diagnostics", lambda _root, _files: [])
    monkeypatch.setattr(repository_lint, "scan", lambda _root, _files: [])
    monkeypatch.setattr(
        repository_lint.style, "check_documentation", lambda *a, **kw: True
    )
    monkeypatch.setattr(repository_lint, "staged_fixes", lambda *a, **kw: False)
    result = CliRunner().invoke(app, ["lean", "lint-repository", *flags])
    assert result.exit_code == 1
    assert "Review the diff" not in result.stdout


@pytest.mark.parametrize("flag", ["--plan", "--apply"])
@pytest.mark.parametrize("edit_phase", ["scan", "staging"])
def test_declines_fixes_when_source_changes_during_linting(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, flag: str, edit_phase: str
) -> None:
    root = tmp_path.resolve()
    source = root / "Tracked.lean"
    source.write_text("def exampleValue (argument : Nat) : Nat := 0\n")
    edited = "def exampleValue (argument : Nat) : Nat := argument\n"

    def scan(_root: Path, _files: list[str]) -> list[Diagnostic]:
        if edit_phase == "scan":
            source.write_text(edited)
        return [
            Diagnostic(
                source.name,
                1,
                18,
                "warning",
                "linter.unusedVariables",
                "Variable name `argument` is not explicitly referenced.",
            )
        ]

    def fix(_root: Path, staging: Path, _diagnostics: list[Diagnostic]) -> None:
        assert edit_phase == "staging"
        source.write_text(edited)
        (staging / source.name).write_text("def exampleValue (_ : Nat) : Nat := 0\n")

    monkeypatch.setattr(repository_lint, "checkout", lambda: root)
    monkeypatch.setattr(
        repository_lint.lock, "held_or_exit", lambda *a, **kw: nullcontext()
    )
    monkeypatch.setattr(repository_lint, "tracked_sources", lambda _root: [source.name])
    monkeypatch.setattr(repository_lint, "build_diagnostics", lambda _root, _files: [])
    monkeypatch.setattr(repository_lint, "scan", scan)
    monkeypatch.setattr(
        repository_lint.style, "check_documentation", lambda *a, **kw: True
    )
    monkeypatch.setattr(repository_lint, "upstream_fixes", fix)
    monkeypatch.setattr(
        repository_lint.lock,
        "run",
        lambda *a, **kw: subprocess.CompletedProcess([], 0),
    )
    result = CliRunner().invoke(app, ["lean", "lint-repository", flag])
    assert result.exit_code == 1
    assert f"Source changed during linting: {source.name}" in result.stderr
    assert result.stdout == ""
    assert source.read_text() == edited


@pytest.mark.skipif(
    os.environ.get("VERIFIED_LMFDB_PRODUCER_LEAN") != "1", reason="Lean CI only"
)
def test_pinned_unused_variable_fixer_handles_two_binders_on_one_line(
    tmp_path: Path,
) -> None:
    source = tmp_path / "UnusedBinders.lean"
    declaration = "theorem keep (first : Nat) (second : Nat) : True := trivial\n"
    source.write_text(declaration)
    warnings = [
        replace(entry, path=source.name)
        for entry in repository_lint.compiler_diagnostics(ROOT, str(source), 1)
        if entry.kind == "linter.unusedVariables"
    ]
    assert len(warnings) == 2
    repository_lint.upstream_fixes(ROOT, tmp_path, warnings)
    assert source.read_text() == "theorem keep (_ : Nat) (_ : Nat) : True := trivial\n"
