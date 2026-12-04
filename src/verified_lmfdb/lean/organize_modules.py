"""Reapply the six-folder migration to a branch based on the knowl catalogue."""

import errno
import re
import subprocess
from pathlib import Path

from verified_lmfdb.lean.move_certificate_builders import HEADER
from verified_lmfdb.lean.remove_certificate_shims import header_imports
from verified_lmfdb.paths import checkout

# Keep exact module names here so a later addition to an old directory gets
# classified deliberately. These moves preserve Lean declaration namespaces.
ELLIPTIC_GROUPS = {
    "Certificate.Modularity": ("Modularity.ArithmeticRealizationData",),
    "Certificate.Tate": ("Tate.PotentialGoodReductionSpec",),
    "Numerics.EllipticCurve": (
        "Arithmetic",
        "BadPrimeCore",
        "Bounds",
        "CentralCore",
        "CentralDefinitions",
        "CentralFinite",
        "CentralTail",
        "CoefficientCore",
        "DerivativeCore",
        "DerivativeDefinitions",
        "LmfdbTraceHash",
        "PrefixCore",
        "ReductionCore",
    ),
    "Numerics.Tate": (
        "Tate.TamagawaSpecs",
        "Tate.TameCore",
        "Tate.WildRootCore",
        "Tate.WildTateCore",
    ),
    "Upstream.EllipticCurve": (
        "EulerProduct",
        "LmfdbLabel",
        "OrdinaryPadicSigma",
        "PadicRegulator",
        "RationalPlace",
        "RationalPrimes",
        "TorsionStructure",
    ),
    "Upstream.Modularity": (
        "Modularity.IwasawaSpecs",
        "Modularity.ParametrizationSpecs",
        "Modularity.RealizationData",
    ),
    "Upstream.Tate": (
        "Tate.ArithmeticSpecs",
        "Tate.KodairaSpecs",
        "Tate.RationalLocalRing",
    ),
    "Verification.EllipticCurve": (
        "AlgebraicRank",
        "BadPrime",
        "Central",
        "Coefficients",
        "Correctness",
        "Derivative",
        "Euler",
        "GlobalBounds",
        "GlobalCoefficients",
        "GlobalMinimality",
        "InfiniteOrder",
        "MinimalArithmetic",
        "PointIndependence",
        "ReductionArithmetic",
        "Residue",
        "SemistableArithmetic",
        "SparsePointCount",
        "TauCeti",
        "TorsionBound",
        "TwoFactorTorsion",
    ),
    "Verification.Modularity": (
        "Modularity.ArithmeticRealization",
        "Modularity.Canonical",
        "Modularity.CentralIntegral",
        "Modularity.CentralSeries",
        "Modularity.FastSign",
        "Modularity.FirstDerivative",
        "Modularity.Fourier",
        "Modularity.Prefix",
        "Modularity.Realization",
        "Modularity.RealizationIndependence",
        "Modularity.SecondDerivative",
    ),
    "Verification.Tate": (
        "Tate.AdditiveArithmetic",
        "Tate.InvariantMinimality",
        "Tate.Kodaira",
        "Tate.LocalReduction",
        "Tate.PotentialGoodReduction",
        "Tate.Tamagawa",
        "Tate.TameArithmetic",
        "Tate.TwoAdicMinimality",
        "Tate.WildArithmetic",
    ),
}

MODULES = {
    f"VerifiedLmfdb.EllipticCurve.{old}": f"VerifiedLmfdb.{group}.{old.rsplit('.', 1)[-1]}"
    for group, members in ELLIPTIC_GROUPS.items()
    for old in members
}
MODULES.update(
    {
        "VerifiedLmfdb.Certificates": "VerifiedLmfdb.Certificate.Contracts",
        "VerifiedLmfdb.Precision": "VerifiedLmfdb.Numerics.ScanPrecision",
        "VerifiedLmfdb.Scan": "VerifiedLmfdb.Numerics.Scan",
    }
)
MODULES.update(
    {
        f"VerifiedLmfdb.{name}": f"VerifiedLmfdb.Verification.{name}"
        for name in (
            "Analytic",
            "CertificateSoundness",
            "NumericalRank",
            "NumericalRankSoundness",
            "NumericalRankSeparation",
        )
    }
)
MODULES.update(
    {
        f"VerifiedLmfdb.{name}": f"VerifiedLmfdbTests.Arithmetic.{name}"
        for name in (
            "Demo",
            "CertificateDemo",
            "Lmfdb",
            "LmfdbSupplement",
            "Regression",
        )
    }
)
MODULES.update(
    {
        f"VerifiedLmfdb.UpstreamCandidates.TauCeti.{name}": f"VerifiedLmfdb.Upstream.TauCeti.{name}"
        for name in (
            "ConductorDenominator",
            "LocalModel",
            "Minimality",
            "PointCount",
            "PointCountOdd",
            "TwoAdicMinimality",
        )
    }
)


def module_file(module: str) -> Path:
    """Map a local module to its source path in either Lake library."""
    path = Path(module.replace(".", "/") + ".lean")
    return Path("tests") / path if module.startswith("VerifiedLmfdbTests.") else path


MOVES = {module_file(old): module_file(new) for old, new in MODULES.items()}
MOVES.update(
    {
        Path("VerifiedLmfdb/EllipticCurve/Tate/README.md"): Path(
            "VerifiedLmfdb/Verification/Tate/README.md"
        ),
        Path("VerifiedLmfdb/UpstreamCandidates/TauCeti/README.md"): Path(
            "VerifiedLmfdb/Upstream/TauCeti/CANDIDATES.md"
        ),
    }
)
NAMES = "|".join(re.escape(name) for name in MODULES)
# These loops compare quoted module names against imported-module inventories.
# Elsewhere the same spelling may name a declaration namespace.
AUDIT_LISTS = {
    Path("tests/consumers/CertificateContracts.lean"): "backend",
    Path("tests/consumers/RawCertificateData.lean"): "implementation",
    Path("tests/consumers/TorsionFacts.lean"): "backend",
    Path("tests/consumers/WitnessLayout.lean"): "companion",
}
QUOTED_MODULES = re.compile(r"(?<!`)`(" + NAMES + r")(?![\w.'])")
ASSUMPTIONS_GUIDE = Path("VerifiedLmfdb/Assumptions/README.md")
TOKENS = re.compile(r"(?<![\w.'])(" + NAMES + r")(?![\w.'])")
PATHS = re.compile("|".join(re.escape(path.as_posix()) for path in MOVES))


def replace_references(path: Path, source: str) -> str:
    """Rewrite imports and module references while preserving Lean namespaces."""
    source = PATHS.sub(lambda match: MOVES[Path(match[0])].as_posix(), source)
    if path.suffix == ".lean":
        for _, start, end, _, module in reversed(header_imports(source)):
            if module in MODULES:
                source = source[:start] + MODULES[module] + source[end:]
        if variable := AUDIT_LISTS.get(path):
            audit_list = rf"(?m)^  for {variable} in \[[^\]]*\]"
            source = re.sub(
                audit_list,
                lambda match: QUOTED_MODULES.sub(
                    lambda name: "`" + MODULES[name[1]], match[0]
                ),
                source,
            )
        return source
    if path == ASSUMPTIONS_GUIDE:
        source = source.replace("](../Precision.lean)", "](../Numerics/Precision.lean)")
    return TOKENS.sub(lambda match: MODULES[match[0]], source)


def migrate(root: Path) -> None:
    """Move every recorded source and update current imports and build targets."""
    from_git = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
    tracked = {Path(name) for name in from_git.split("\0") if name}
    old_sources = {p.relative_to(root) for p in (root / "VerifiedLmfdb").glob("*.lean")}
    for folder in ("EllipticCurve", "UpstreamCandidates"):
        old_sources.update(
            p.relative_to(root)
            for p in (root / "VerifiedLmfdb" / folder).rglob("*.lean")
        )
    unknown = sorted(old_sources - MOVES.keys())
    if unknown:
        raise SystemExit(f"Classify these remaining modules before moving: {unknown}")
    pending = {}
    for previous, destination in MOVES.items():
        old, new = root / previous, root / destination
        if old.exists() and new.exists():
            raise SystemExit(
                f"Both {previous} and {destination} exist; reconcile them first"
            )
        if old.exists():
            pending[previous] = destination
        elif not new.is_file():
            raise SystemExit(f"Both {previous} and {destination} are missing")
    edits = {}
    sources = {path: path for path in tracked - MOVES.keys()}
    sources.update({new: old if old in pending else new for old, new in MOVES.items()})
    for destination, previous in sorted(sources.items()):
        source_path = root / previous
        if not source_path.is_file():
            continue
        if destination.suffix not in {
            ".lean",
            ".py",
            ".md",
            ".toml",
            ".yaml",
            ".yml",
        } and (destination.name != "Makefile"):
            continue
        if destination.name in {
            "organize_modules.py",
            "test_organize_modules.py",
        } or destination.name.startswith(
            (
                "move_",
                "remove_certificate_shims",
                "first_knowl_facts",
                "test_move_",
                "test_remove_certificate_shims",
                "test_first_knowl_facts",
            )
        ):
            continue
        original = source_path.read_text()
        modified = replace_references(destination, original)
        if destination.suffix == ".lean" and (
            destination != previous or modified != original
        ):
            if not re.match(
                r"/-\s*Copyright", modified
            ) and not destination.name.startswith("lakefile."):
                modified = HEADER + modified
        if modified != original:
            edits[destination] = modified
    for old, new in pending.items():
        target = root / new
        target.parent.mkdir(parents=True, exist_ok=True)
        (root / old).rename(target)
    for path, content in edits.items():
        (root / path).write_text(content)
    obsolete = {
        parent for path in MOVES for parent in path.parents if len(parent.parts) > 1
    }
    for directory in sorted(obsolete, key=lambda path: -len(path.parts)):
        try:
            (root / directory).rmdir()
        except OSError as error:
            if error.errno not in (errno.ENOENT, errno.ENOTEMPTY):
                raise
    print(f"Moved {len(pending)} sources and updated {len(edits)} files.")


def main() -> None:
    """Apply the recorded six-folder source and import migration."""
    migrate(checkout())
