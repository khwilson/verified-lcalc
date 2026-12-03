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


def rewrite(text: str) -> str:
    """Expand shim imports and deduplicate identical import commands."""
    expanded = IMPORT.sub(
        lambda m: "\n".join(m[1] + module for module in dependencies(m[2])), text
    )
    seen: set[str] = set()
    lines = []
    for line in expanded.splitlines(keepends=True):
        if IMPORT.fullmatch(line.rstrip("\n")):
            if line in seen:
                continue
            seen.add(line)
        lines.append(line)
    return "".join(lines)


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
