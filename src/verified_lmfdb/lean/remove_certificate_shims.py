"""Reapply the approved #130 G6 compatibility-shim deletion after rebasing."""

import re
import subprocess
from pathlib import Path

from verified_lmfdb.lean.move_certificate_builders import HEADER, module_path
from verified_lmfdb.paths import checkout

PREFIX = "VerifiedLmfdb.Certificate."
SHIMS = {
    PREFIX + "Artifacts.Data": (
        [
            PREFIX + "Artifacts.Primitives",
            PREFIX + "Witnesses.ArtifactData",
            PREFIX + "Artifacts.Contracts",
            PREFIX + "Witnesses.Analytic",
            "VerifiedLmfdb.Upstream.WeierstrassInstances",
        ],
        "export VerifiedLmfdb.Artifacts ( "
        + " ".join(
            f"instRepr{name} instDecidableEq{name}"
            for name in (
                "Settings",
                "Normalization",
                "Subject",
                "BuildIdentity",
                "Request",
                "Artifact",
            )
        )
        + " )",
    ),
    PREFIX + "Numerical.Outputs": (
        [
            PREFIX + "Witnesses.InputData",
            "VerifiedLmfdb.Numerics.Intervals",
            "VerifiedLmfdb.Numerics.Precision",
            "VerifiedLmfdb.Upstream.WeierstrassInstances",
        ],
        "export VerifiedLmfdb.EllipticCurve ( "
        + " ".join(
            f"instRepr{name} instDecidableEq{name}"
            for name in ("CentralResult", "DerivativeResult")
        )
        + " )",
    ),
    PREFIX + "Numerical.RankData": (
        [
            PREFIX + "Witnesses.ArtifactData",
            PREFIX + "Artifacts.Data",
            PREFIX + "Numerical.RankContracts",
            PREFIX + "Witnesses.Analytic",
        ],
        " ".join(
            f"abbrev {name}_1 := VerifiedLmfdb.NumericalRanks.{name}"
            for name in (
                "instReprRequest",
                "instDecidableEqRequest",
                "instReprArtifact",
                "instDecidableEqArtifact",
            )
        ),
    ),
    PREFIX + "Support.Regulator": (
        [PREFIX + "Witnesses.Algebraic"],
        "export VerifiedLmfdb ( instReprRegulatorClaim instDecidableEqRegulatorClaim )",
    ),
    PREFIX + "Support.SpecialValue": (
        [PREFIX + "Witnesses.Analytic"],
        "export VerifiedLmfdb ( instReprSpecialLValueClaim instDecidableEqSpecialLValueClaim )",
    ),
    PREFIX + "Support.Transcripts": (
        [PREFIX + "Witnesses.InputData"],
        "export VerifiedLmfdb.EllipticCurve ( "
        + " ".join(
            f"instRepr{name} instDecidableEq{name}"
            for name in ("MinimalityWitness", "TateWitness", "WildData")
        )
        + " )",
    ),
}
IMPORT = re.compile(r"(?m)^((?:public )?(?:meta )?import (?:all )?)([\w.]+)[ \t]*$")
MODULE_TOKEN = re.compile(r"(?:[\w']+|«[^»]*»)(?:\.(?:[\w']+|«[^»]*»))*")
GPL_HEADER = """\
/-
Copyright (c) 2026 verified-lcalc contributors. All rights reserved.
SPDX-License-Identifier: GPL-2.0-or-later
Authors: verified-lcalc contributors
-/
"""


def normalized(text: str) -> str:
    """Ignore comments and whitespace when checking the known shim-only commands."""
    return " ".join(re.sub(r"/-[\s\S]*?-/", "", text).split())


def dependencies(module: str) -> list[str]:
    """Expand a removed umbrella to its canonical data/specification imports."""
    if module not in SHIMS:
        return [module]
    return [item for child in SHIMS[module][0] for item in dependencies(child)]


def skip_trivia(text: str, position: int) -> int:
    """Skip Lean header whitespace, line comments and nested block comments."""
    while position < len(text):
        if text[position].isspace():
            position += 1
        elif text.startswith("--", position):
            end = text.find("\n", position)
            position = len(text) if end < 0 else end + 1
        elif text.startswith("/-", position):
            depth = 1
            position += 2
            while position < len(text) and depth:
                if text.startswith("/-", position):
                    depth += 1
                    position += 2
                elif text.startswith("-/", position):
                    depth -= 1
                    position += 2
                else:
                    position += 1
            if depth:
                raise SystemExit(
                    "Unterminated Lean header comment; reconcile before migrating"
                )
        else:
            break
    return position


def header_imports(text: str) -> list[tuple[int, int, int, list[str], str]]:
    """Locate actual header imports, retaining prefix positions and modifier tokens."""

    def token(position: int) -> tuple[str, int, int]:
        start = skip_trivia(text, position)
        match = MODULE_TOKEN.match(text, start)
        return (match[0], start, match.end()) if match else ("", start, start)

    result = []
    position = 0
    while True:
        word, start, end = token(position)
        if word in ("module", "prelude"):
            position = end
            continue
        words = []
        if word == "public":
            words.append(word)
            word, _, end = token(end)
        if word == "meta":
            words.append(word)
            word, _, end = token(end)
        if word != "import":
            return result
        words.append(word)
        module, module_start, module_end = token(end)
        if module == "all":
            words.append(module)
            module, module_start, module_end = token(module_end)
        if not module:
            raise SystemExit("Missing Lean import module; reconcile before migrating")
        result.append((start, module_start, module_end, words, module))
        position = module_end


def rewrite(text: str) -> str:
    """Expand shim imports and deduplicate identical import commands."""
    expanded = text
    for start, module_start, end, words, module in reversed(header_imports(text)):
        if module not in SHIMS:
            continue
        canonical = dependencies(module)
        # Keep comments/spacing in the original prefix once, and leave trailing
        # comments untouched after the final expanded import.
        replacement = text[start:module_start] + canonical[0]
        prefix = " ".join(words) + " "
        replacement += "".join("\n" + prefix + name for name in canonical[1:])
        expanded = expanded[:start] + replacement + expanded[end:]
    seen: set[str] = set()
    removals = []
    for start, _, end, _, _ in header_imports(expanded):
        command = expanded[start:end]
        newline = expanded.find("\n", end)
        line_end = len(expanded) if newline < 0 else newline
        # Drop only plain, uncommented duplicate header commands. A body comment
        # containing the same words is not a header import and stays untouched.
        if IMPORT.fullmatch(command) and not expanded[end:line_end].strip():
            if command in seen:
                removals.append((start, line_end + (newline >= 0)))
            seen.add(command)
    for start, end in reversed(removals):
        expanded = expanded[:start] + expanded[end:]
    return expanded


def migrate(root: Path) -> None:
    """Remove only the six known shims, refusing edited declarations before writes."""
    paths = {module_path(root, module) for module in SHIMS}
    for module, (imports, tail) in SHIMS.items():
        path = module_path(root, module)
        if not path.exists():
            continue
        expected = "module " + " ".join("public import " + name for name in imports)
        expected += " public section " + tail
        actual = path.read_text().replace("@[expose] ", "")
        if normalized(actual) != normalized(expected):
            raise SystemExit(
                f"Edited compatibility shim {path}; reconcile before deleting"
            )
    for module in SHIMS:
        for dependency in dependencies(module):
            if not module_path(root, dependency).exists():
                raise SystemExit(f"Missing canonical dependency {dependency}")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
    for name in tracked.split("\0"):
        path = root / name
        if not name.endswith(".lean") or path in paths or not path.is_file():
            continue
        before = path.read_text()
        after = rewrite(before)
        if name == "tests/consumers/CertificateCompatibility.lean":
            after = after.replace(
                ":= instDecidableEqRequest", ":= Artifacts.instDecidableEqRequest"
            )
            after = after.replace(
                ":= instReprArtifact_1", ":= NumericalRanks.instReprArtifact"
            )
            after = after.replace(
                ":= instDecidableEqCentralResult",
                ":= EllipticCurve.instDecidableEqCentralResult",
            )
        if after != before:
            if after.startswith("/-\nSPDX-License-Identifier: GPL-2.0-or-later\n"):
                after = GPL_HEADER + after
            elif not after.startswith("/-"):
                after = HEADER + after
            after = after.replace("module\npublic import", "module\n\npublic import", 1)
            after = after.replace(
                "public section\nnamespace", "public section\n\nnamespace", 1
            )
            path.write_text(after)
    for path in paths:
        path.unlink(missing_ok=True)


def main() -> None:
    """Delete the six Certificate compatibility shims (#130 G6)."""
    migrate(checkout())
    print("Removed six compatibility shims and expanded their canonical imports.")
