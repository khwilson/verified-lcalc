"""Replay stored candidate JSON and audit the selected proof in Lean."""

import json
import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from verified_lmfdb.lean import lock
from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.ec_witness import invoke, unique_object

MARKER = "STORED_WITNESS_AUDIT "
KERNEL_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
MODULARITY = "VerifiedLmfdb.Assumptions.ellipticModularity"
CHECKER_BUILD = (
    "lake",
    "-f",
    "lakefile.certificates.lean",
    "build",
    "+VerifiedLmfdb.Tactic.CertifyEC:olean",
)
CHECKER_SOURCES = (
    "VerifiedLmfdb",
    "lean-toolchain",
    "lakefile.certificates.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "src/verified_lmfdb/produce/store_replay.py",
    "src/verified_lmfdb/produce/ec_witness.py",
    "src/verified_lmfdb/lean/lock.py",
)


@dataclass(frozen=True)
class Component:
    """One independently checked member of a grouped typed Fact."""

    field: str
    projection: str
    vector: bool = False


@dataclass(frozen=True)
class ReplayRoute:
    """The typed conclusion and dependency-audit scope for a JSON route."""

    projection: str
    domain: str = "finite"
    legacy: str | None = None
    components: tuple[Component, ...] = ()
    legacy_assumptions: frozenset[str] = frozenset()


ROUTES = {
    "ec.j_invariant": ReplayRoute("jInvariant"),
    "ec.discriminant": ReplayRoute(
        "discriminant",
        components=(Component("absD", "absolute"), Component("signD", "sign")),
    ),
    "ec.q.minimal_weierstrass_equation": ReplayRoute("minimalWeierstrassEquation"),
    "ec.bad_reduction": ReplayRoute(
        "badReduction",
        components=(
            Component("bad_primes", "primes", vector=True),
            Component("num_bad_primes", "count"),
        ),
    ),
    "ec.semistable": ReplayRoute("semistable"),
    "ec.q.conductor": ReplayRoute(
        "conductor", legacy="conductor", legacy_assumptions=frozenset({MODULARITY})
    ),
    "ec.root_number": ReplayRoute(
        "rootNumber", legacy="root_number", legacy_assumptions=frozenset({MODULARITY})
    ),
    "aplist": ReplayRoute("primeCoefficients"),
    "anlist": ReplayRoute("dirichletCoefficients"),
    "ec.torsion_order": ReplayRoute("torsionOrder"),
    "ec.intrinsic_torsion": ReplayRoute("intrinsicTorsion"),
    "ec.q.analytic_rank": ReplayRoute(
        "analyticRank",
        "analytic",
        "analytic_rank",
        legacy_assumptions=frozenset({MODULARITY}),
    ),
    "ec.special_value": ReplayRoute("specialValue", "analytic"),
}


def revision(root: Path) -> str:
    """Identify the committed checker sources, rejecting a dirty verifier tree."""
    try:
        dirty = subprocess.check_output(
            [
                "git",
                "status",
                "--porcelain",
                "--untracked-files=all",
                "--",
                *CHECKER_SOURCES,
            ],
            cwd=root,
            text=True,
        )
        if dirty:
            raise ValueError(
                "Commit verifier source changes before replaying stored witnesses"
            )
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True
        ).strip()
    except subprocess.CalledProcessError as error:
        raise ValueError("Unable to identify the verifier Git revision") from error


def dependency_pins(manifest: dict[str, Any]) -> dict[str, str]:
    """Read the committed Git dependency pins without opening the checkouts."""
    pins = {}
    for package in manifest["packages"]:
        name = package["name"]
        if package["type"] != "git":
            raise ValueError(f"Lake dependency {name} has no Git revision pin")
        pins[name] = package["rev"]
    return pins


def pinned_dependencies(root: Path, *, allow_missing: bool = False) -> dict[str, str]:
    """Check that Lake will load clean Git sources at the committed dependency pins."""
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    overrides = root / manifest.get("lakeDir", ".lake") / "package-overrides.json"
    if overrides.exists() or overrides.is_symlink():
        raise ValueError("Lake package overrides prevent pinned witness replay")
    packages = root / manifest["packagesDir"]
    revisions = {}
    for name, pin in dependency_pins(manifest).items():
        path = packages / name
        if allow_missing and not path.exists() and not path.is_symlink():
            continue  # Lake can initialize a missing checkout from the manifest.
        git = ["git", "--no-optional-locks", "-C", str(path)]
        try:
            toplevel, actual = subprocess.check_output(
                [*git, "rev-parse", "--show-toplevel", "HEAD"],
                text=True,
                stderr=subprocess.PIPE,
            ).splitlines()
            if Path(toplevel).resolve() != path.resolve() or actual != pin:
                raise ValueError(
                    f"Lake dependency {name} is not at its pinned Git revision"
                )
            dirty = subprocess.check_output(
                [
                    *git,
                    "status",
                    "--porcelain",
                    "--untracked-files=all",
                    "--ignore-submodules=none",
                ],
                text=True,
                stderr=subprocess.PIPE,
            )
        except subprocess.CalledProcessError as error:
            raise ValueError(
                f"Unable to verify the pinned Git checkout of Lake dependency {name}"
            ) from error
        if dirty:
            raise ValueError(f"Lake dependency {name} has uncommitted source changes")
        revisions[name] = actual
    return revisions


def component_integer(value: Any) -> int:
    """Decode a bounded exact integer suitable for a generated Lean term."""
    if type(value) is int:
        return value
    if (
        isinstance(value, str)
        and len(value) <= 512
        and re.fullmatch(r"0|-?[1-9][0-9]*", value)
    ):
        return int(value)
    raise ValueError("Expected an exact integer in the requested component")


def component_values(
    candidate: bytes, route: ReplayRoute
) -> dict[str, int | list[int]]:
    """Identify the supplied values whose individual typed proofs must be present."""
    if not route.components:
        return {}
    data = json.loads(candidate, object_pairs_hook=unique_object)
    values: dict[str, int | list[int]] = {}
    for component in route.components:
        if (value := data.get(component.field)) is None:
            continue
        if component.vector:
            if not isinstance(value, list):
                raise ValueError(f"Expected an exact list in {component.field}")
            values[component.field] = [component_integer(item) for item in value]
        else:
            values[component.field] = component_integer(value)
    if not values:
        raise ValueError("Candidate does not supply a component of the requested fact")
    return values


def verifier(
    ainvs: tuple[int, ...], route: ReplayRoute, values: dict[str, int | list[int]]
) -> str:
    """Assemble a confined checker script from trusted route and validated coefficients."""
    components = "\n".join(
        f"example : (StoredCurve.certificate.{route.projection}.bind (·.{c.projection})) "
        f"= some ({values[c.field]}) := rfl"
        for c in route.components
        if c.field in values
    )
    coefficients = ", ".join(map(str, ainvs))
    legacy = (
        f"""if (← getEnv).contains `StoredCurve.{route.legacy} then
      Lean.collectAxioms `StoredCurve.{route.legacy}
    else pure #[]"""
        if route.legacy
        else "pure #[]"
    )
    return f"""import VerifiedLmfdb.Tactic.CertifyEC

open Lean Elab Command Meta

set_option Elab.async false

certify_ec StoredCurve from_json "witness.json"

example : StoredCurve.curve = (⟨{coefficients}⟩ : WeierstrassCurve ℤ) := rfl
{components}

run_cmd do
  liftTermElabM do
    let entry ← Term.elabTerm (← `(StoredCurve.certificate.{route.projection})) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let entry ← withTransparency .all <| whnf (← instantiateMVars entry)
    unless entry.isAppOfArity ``Option.some 2 do
      throwError "Stored witness does not provide the requested typed fact"
    let fact := entry.appArg!
    let type ← inferType fact
    let some factType := type.getAppFn.constName? |
      throwError "Expected a named certificate Fact type"
    let proof ← mkAppM (factType ++ `correct) #[fact]
    let proposition ← inferType proof
    addDecl (.thmDecl {{
      name := `storeProof, levelParams := [], type := proposition, value := proof
    }})
    let axioms ← Lean.collectAxioms `storeProof
    let legacyAxioms ← {legacy}
    let fullType := (← ppExpr proposition).pretty
    let explicitlyRequired ← forallTelescope proposition fun args _ => do
      let mut requirements := #[]
      for arg in args do
        let domain ← inferType arg
        let name := domain.getAppFn.constName?.getD .anonymous
        if (← isProp domain) || name == `VerifiedLmfdb.Modularity.ArithmeticModularRealization ||
            (`VerifiedLmfdb.Assumptions).isPrefixOf name then
          requirements := requirements.push ((← ppExpr domain).pretty)
      pure requirements
    IO.println <| "{MARKER}" ++ (Json.mkObj [
      ("proof_axioms", toJson (axioms.map Name.toString)),
      ("legacy_axioms", toJson (legacyAxioms.map Name.toString)),
      ("explicit_hypotheses", toJson explicitlyRequired),
      ("statement", toJson fullType)
    ]).compress
"""


def audit(candidate: bytes, ainvs: tuple[int, ...], knowl: str) -> dict[str, Any]:
    """Replay the typed proof and read only the auditor's dependency report."""
    route = ROUTES.get(knowl)
    if route is None:
        raise ValueError(f"No stored JSON replay route is available for {knowl}")
    values = component_values(candidate, route)
    root = checkout()
    with lock.held_or_exit(root, CHECKER_BUILD):
        verifier_revision = revision(root)
        pinned_dependencies(root, allow_missing=True)
        # Use Lake's source and dependency traces before importing the checker.
        built = lock.run(
            CHECKER_BUILD,
            root=root,
            cwd=root,
            text=True,
            capture_output=True,
            check=False,
        )
        if built.returncode:
            raise ValueError(
                built.stdout + built.stderr or "Unable to build the verifier"
            )
        if revision(root) != verifier_revision:
            raise ValueError("Verifier revision changed while building")
        dependencies = pinned_dependencies(root)
        with tempfile.TemporaryDirectory(prefix="verified-lmfdb-store-") as work:
            directory = Path(work)
            (directory / "witness.json").write_bytes(candidate)
            check = directory / "Check.lean"
            check.write_text(verifier(ainvs, route, values), encoding="utf-8")
            checked = invoke([str(check)])
        if revision(root) != verifier_revision:
            raise ValueError("Verifier revision changed during replay")
        if pinned_dependencies(root) != dependencies:
            raise ValueError("Verifier dependency revisions changed during replay")
    reports = [
        json.loads(line.removeprefix(MARKER))
        for line in checked.splitlines()
        if line.startswith(MARKER)
    ]
    if len(reports) != 1:
        raise ValueError("Lean did not emit exactly one replay audit")
    return validation_report(reports[0], route, verifier_revision, values, dependencies)


def validation_report(
    report: dict[str, Any],
    route: ReplayRoute,
    verifier_revision: str,
    components: dict[str, int | list[int]],
    dependencies: dict[str, str],
) -> dict[str, Any]:
    """Enforce independent axiom budgets for the typed proof and legacy theorem."""
    axioms = set(report["proof_axioms"])
    legacy_axioms = set(report["legacy_axioms"])
    if unexpected := axioms - KERNEL_AXIOMS:
        raise ValueError(
            f"Unexpected typed proof axioms: {', '.join(sorted(unexpected))}"
        )
    if unexpected := legacy_axioms - KERNEL_AXIOMS - route.legacy_assumptions:
        raise ValueError(
            f"Unexpected legacy proof axioms: {', '.join(sorted(unexpected))}"
        )
    return {
        "verifier_revision": verifier_revision,
        "dependency_revisions": dependencies,
        "domain": route.domain,
        "components": components,
        "typed_proof": {
            "statement": report["statement"],
            "explicit_hypotheses": report["explicit_hypotheses"],
            "axioms": sorted(axioms),
            "project_assumptions": [],
        },
        "legacy_proof": {
            "axioms": sorted(legacy_axioms),
            "project_assumptions": sorted(legacy_axioms & route.legacy_assumptions),
        }
        if route.legacy
        else None,
    }
