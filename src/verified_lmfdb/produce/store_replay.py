"""Replay stored candidate JSON and audit the selected proof in Lean."""

import json
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from verified_lmfdb.paths import checkout
from verified_lmfdb.produce.ec_witness import invoke

MARKER = "STORED_WITNESS_AUDIT "
KERNEL_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
AUTHORIZED_AXIOMS = {
    "VerifiedLmfdb.Assumptions.ellipticModularity",
    "VerifiedLmfdb.Assumptions.analyticOrder_le_one_implies_finrank",
}


@dataclass(frozen=True)
class ReplayRoute:
    """The typed conclusion and dependency-audit scope for a JSON route."""

    projection: str
    domain: str = "finite"
    legacy: str | None = None


ROUTES = {
    "ec.j_invariant": ReplayRoute("jInvariant"),
    "ec.discriminant": ReplayRoute("discriminant"),
    "ec.q.minimal_weierstrass_equation": ReplayRoute("minimalWeierstrassEquation"),
    "ec.bad_reduction": ReplayRoute("badReduction"),
    "ec.semistable": ReplayRoute("semistable"),
    "ec.q.conductor": ReplayRoute("conductor", legacy="conductor"),
    "ec.root_number": ReplayRoute("rootNumber", legacy="root_number"),
    "aplist": ReplayRoute("primeCoefficients"),
    "anlist": ReplayRoute("dirichletCoefficients"),
    "ec.torsion_order": ReplayRoute("torsionOrder"),
    "ec.intrinsic_torsion": ReplayRoute("intrinsicTorsion"),
    "ec.q.analytic_rank": ReplayRoute("analyticRank", "analytic", "analytic_rank"),
    "special_value": ReplayRoute("specialValue", "analytic"),
}


def revision() -> str:
    """Find the Git revision used to replay the candidate."""
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=checkout(), text=True
        ).strip()
    except subprocess.CalledProcessError as error:
        raise ValueError("Unable to identify the verifier Git revision") from error


def verifier(ainvs: tuple[int, ...], route: ReplayRoute) -> str:
    """Assemble a confined checker script from trusted route and validated coefficients."""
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

run_cmd do
  liftTermElabM do
    let entry ← Term.elabTerm (← `(StoredCurve.certificate.{route.projection})) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let entry ← withTransparency .all <| whnf (← instantiateMVars entry)
    unless entry.isAppOfArity ``Option.some 2 do
      throwError "Stored witness does not provide the requested typed fact"
    let fact := entry.appArg!
    let type ← inferType fact
    addDecl (.defnDecl {{
      name := `storeFact, levelParams := [], type, value := fact
      hints := .opaque, safety := .safe
    }})
    let proof ← Term.elabTerm (← `(storeFact.correct)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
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
    verifier_revision = revision()
    with tempfile.TemporaryDirectory(prefix="verified-lmfdb-store-") as work:
        directory = Path(work)
        (directory / "witness.json").write_bytes(candidate)
        check = directory / "Check.lean"
        check.write_text(verifier(ainvs, route), encoding="utf-8")
        checked = invoke([str(check)])
    if revision() != verifier_revision:
        raise ValueError("Verifier revision changed during replay")
    reports = [
        json.loads(line.removeprefix(MARKER))
        for line in checked.splitlines()
        if line.startswith(MARKER)
    ]
    if len(reports) != 1:
        raise ValueError("Lean did not emit exactly one replay audit")
    report = reports[0]
    axioms = set(report["proof_axioms"])
    legacy_axioms = set(report["legacy_axioms"])
    unexpected = (axioms | legacy_axioms) - KERNEL_AXIOMS - AUTHORIZED_AXIOMS
    if unexpected:
        raise ValueError(f"Unexpected replay axioms: {', '.join(sorted(unexpected))}")
    return {
        "verifier_revision": verifier_revision,
        "domain": route.domain,
        "typed_proof": {
            "statement": report["statement"],
            "explicit_hypotheses": report["explicit_hypotheses"],
            "axioms": sorted(axioms),
            "project_assumptions": sorted(axioms & AUTHORIZED_AXIOMS),
        },
        "legacy_proof": {
            "axioms": sorted(legacy_axioms),
            "project_assumptions": sorted(legacy_axioms & AUTHORIZED_AXIOMS),
        }
        if route.legacy
        else None,
    }
