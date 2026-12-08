"""Replay the consolidation of the six canonical Lean imports."""

import re
import subprocess
from pathlib import Path

from verified_lmfdb.lean.remove_certificate_shims import header_imports
from verified_lmfdb.paths import checkout

ROOT = "VerifiedLmfdb."
GROUPS = {
    "Verification.RealPeriod": (
        "Real-period certification for integral Weierstrass equations",
        ("Verification.RealPeriodThreeRoots", "Verification.RealPeriodOneRoot"),
    ),
    "Verification.WeierstrassInvariants": (
        "Discriminant and j-invariant certification",
        ("Verification.Discriminant", "Verification.JInvariant"),
    ),
    "Verification.Tate.TamagawaIndex": (
        "Residue evidence and local Tamagawa indices",
        ("Verification.Tate.TamagawaResidue", "Verification.Tate.TamagawaIndex"),
    ),
    "Verification.Modularity.MellinMoments": (
        "Mellin moments and derivatives of the scaled transform",
        (
            "Verification.Modularity.MellinMoments",
            "Verification.Modularity.SecondDerivative",
        ),
    ),
    "Numerics.EllipticCurve.CoefficientCore": (
        "Arithmetic coefficient tables and finite prefix eligibility",
        ("Numerics.EllipticCurve.CoefficientCore", "Numerics.EllipticCurve.PrefixCore"),
    ),
    "Numerics.Scan": (
        "Exact numerical rank scanning and precision cutoffs",
        ("Numerics.Scan", "Numerics.ScanPrecision"),
    ),
}
FORWARDS = {
    ROOT + old: ROOT + target
    for target, (_, sources) in GROUPS.items()
    for old in sources
    if old != target
}
CONTRACTS = Path("tests/consumers/CertificateContracts.lean")


def source_path(module: str) -> Path:
    """Locate a production Lean module."""
    return Path((ROOT + module).replace(".", "/") + ".lean")


def source_parts(text: str) -> tuple[str, str, str]:
    """Read the attribution, module documentation, and declaration section."""
    header, module, rest = text.partition("\nmodule\n")
    _, doc, body = rest.partition("/-!")
    documentation, end_doc, section = body.partition("-/")
    section = section.strip()
    if not (module and doc and end_doc and header.startswith("/-\nCopyright")):
        raise ValueError("Expected a module with attribution and a module docstring")
    if not section.startswith(("public section\n", "@[expose] public section\n")):
        raise ValueError("Expected an exported declaration section")
    return header, documentation.strip(), section


def forwarding_module(header: str, target: str) -> str:
    """Keep the former public import available to downstream users."""
    return (
        f"{header}\nmodule\n\npublic import {ROOT}{target}\n\n"
        f"/-! Compatibility import for `{ROOT}{target}`. -/\n"
    )


def rewrite_imports(text: str) -> str:
    """Redirect actual imports while leaving declaration namespaces untouched."""
    imports = header_imports(text)
    canonical = {
        (" ".join(words), FORWARDS.get(module, module))
        for _, _, _, words, module in imports
    }
    existing = {(tuple(words), module) for _, _, _, words, module in imports}
    for start, module_start, end, words, module in reversed(imports):
        target = FORWARDS.get(module)
        if target is None:
            continue
        prefix = " ".join(words)
        key = (prefix, target)
        if (tuple(words), target) in existing or key not in canonical:
            newline = text.find("\n", end)
            line_end = len(text) if newline < 0 else newline
            if not text[end:line_end].strip():
                text = text[:start] + text[line_end + 1 :]
                continue
        text = text[:module_start] + target + text[end:]
        canonical.discard(key)
    return text


def migrate(root: Path) -> None:
    """Plan the six merges, then write only their sources and in-tree import edits."""
    edits: dict[Path, str] = {}
    stubs: set[Path] = set()
    for target, (title, sources) in GROUPS.items():
        originals = {name: (root / source_path(name)).read_text() for name in sources}
        headers = {
            name: source_parts(text)[0]
            for name, text in originals.items()
            if "/-! Compatibility import" not in text
        }
        if all(
            f"public import {ROOT}{target}\n" in text
            and "/-! Compatibility import" in text
            for name, text in originals.items()
            if name != target
        ):
            if not (root / source_path(target)).is_file():
                raise ValueError(f"Missing canonical module {target}")
            stubs.update(source_path(name) for name in sources if name != target)
            continue
        if len(headers) != len(sources) or len(set(headers.values())) != 1:
            raise ValueError(
                f"Reconcile the attribution or partial migration for {target}"
            )
        if target not in sources and (root / source_path(target)).exists():
            raise ValueError(f"Canonical module {target} already exists")
        imports: dict[str, list[str]] = {}
        sections = []
        documentation = []
        header = next(iter(headers.values()))
        for text in originals.values():
            _, doc, section = source_parts(text)
            documentation.append(re.sub(r"^# ", "## ", doc))
            # Each original section keeps its visibility and scoped options.
            sections.append(f"{section}\n\nend")
            for _, _, _, words, module in header_imports(text):
                if module == ROOT + target or module in {
                    ROOT + name for name in sources
                }:
                    continue
                if module not in imports or "public" in words:
                    imports[module] = words
        commands = [" ".join([*words, name]) for name, words in imports.items()]
        commands.sort(key=lambda line: not line.startswith("public "))
        merged = [
            f"{header}\nmodule",
            "\n".join(commands),
            f"/-!\n# {title}\n\n" + "\n\n".join(documentation) + "\n-/",
            "\n\n".join(sections),
        ]
        edits[source_path(target)] = "\n\n".join(merged) + "\n"
        for name in sources:
            if name != target:
                path = source_path(name)
                stubs.add(path)
                edits[path] = forwarding_module(header, target)

    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=root
    )
    paths = {Path(path) for path in tracked.decode().split("\0") if path} | edits.keys()
    for path in sorted(paths - stubs):
        original = edits[path] if path in edits else (root / path).read_text()
        updated = rewrite_imports(original)
        if path == CONTRACTS:
            old = "    `VerifiedLmfdb.Numerics.ScanPrecision,\n"
            scan = "    `VerifiedLmfdb.Numerics.Scan,\n"
            updated = updated.replace(old, "" if scan in updated else scan)
        if updated != original:
            edits[path] = updated
    for path, content in edits.items():
        (root / path).write_text(content)
    print(f"Consolidated canonical imports in {len(edits)} files.")


def main() -> None:
    """Apply or replay the source and import consolidation from issue 260."""
    migrate(checkout())
