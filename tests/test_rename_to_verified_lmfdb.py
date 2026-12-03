"""Regression tests for the replayable verified-lmfdb rename script (#126)."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.rename_to_verified_lmfdb import (  # noqa: E402
    SKIP_FILES,
    renamed_path,
    rewrite,
)


def test_author_attribution_is_preserved() -> None:
    header = "/-\nPart of verified-lcalc.\nAuthors: verified-lcalc contributors\n-/\n"
    assert rewrite(header, "VerifiedLmfdb/X.lean") == (
        "/-\nPart of verified-lmfdb.\nAuthors: verified-lcalc contributors\n-/\n"
    )
    gpl = "Lean translation and proof interfaces: verified-lcalc contributors, 2026.\n"
    assert rewrite(gpl, "VerifiedLmfdb/X.lean") == gpl


def test_tracked_author_lines_keep_the_old_name() -> None:
    for path, line in (
        (
            "VerifiedLmfdb/Certificate/Support/Points.lean",
            "Authors: verified-lcalc contributors",
        ),
        (
            "VerifiedLmfdb/EllipticCurve/Tate/WildRootCore.lean",
            "Lean translation and proof interfaces: verified-lcalc contributors, 2026.",
        ),
    ):
        assert line in (ROOT / path).read_text(encoding="utf-8").splitlines()


def test_modules_and_variables_are_renamed_but_repository_links_are_not() -> None:
    text = (
        "import VerifiedLcalc.Certificate\n"
        "VERIFIED_LCALC_JOBS=2\n"
        "https://github.com/khwilson/verified-lcalc/tree/abc/VerifiedLcalc\n"
        '"format": "verified-lcalc-lmfdb-native-v1"\n'
    )
    assert rewrite(text, "docs/X.md") == (
        "import VerifiedLmfdb.Certificate\n"
        "VERIFIED_LMFDB_JOBS=2\n"
        "https://github.com/khwilson/verified-lcalc/tree/abc/VerifiedLcalc\n"
        '"format": "verified-lcalc-lmfdb-native-v1"\n'
    )


def test_rewrite_is_idempotent() -> None:
    text = "namespace VerifiedLcalc\n-- verified-lcalc contributors\n"
    once = rewrite(text, "VerifiedLmfdb/X.lean")
    assert rewrite(once, "VerifiedLmfdb/X.lean") == once


def test_release_instructions_keep_the_published_names() -> None:
    path = "docs/CERTIFIED_ARTIFACTS.md"
    text = (
        "build `VerifiedLcalc.Tactic.CertifyEC` under `VerifiedLcalc.Assumptions.x`\n"
    )
    assert rewrite(text, path) == text
    published = (ROOT / path).read_text(encoding="utf-8")
    assert "`VerifiedLcalc.Tactic.CertifyEC`" in published
    assert "`VerifiedLcalc.Assumptions.ellipticModularity`" in published


def test_replay_on_the_renamed_tree_is_a_no_op() -> None:
    """Rerunning the script on this tree moves and rewrites nothing.

    This checks the files on disk without changing them, so it is equivalent to
    running the script and finding a clean `git status`.
    """
    listed = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    moved, rewritten = [], []
    for path in filter(None, listed.split("\0")):
        file = ROOT / path
        if renamed_path(path) != path and file.exists():
            moved.append(path)
        if path in SKIP_FILES or not file.is_file() or file.is_symlink():
            continue
        raw = file.read_bytes()
        if b"\0" in raw:
            continue
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            continue
        if rewrite(text, path) != text:
            rewritten.append(path)
    assert (moved, rewritten) == ([], [])
