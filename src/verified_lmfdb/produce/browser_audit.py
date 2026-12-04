"""Audit the exact stored curve witness with its original Lean verifier."""

import json
import re
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any

from verified_lmfdb.lean import lock
from verified_lmfdb.produce.class_one import BOUND, LOCAL_PROJECTIONS, PROJECTIONS
from verified_lmfdb.produce.class_two import SLOTS
from verified_lmfdb.produce.store import digest
from verified_lmfdb.produce.store_replay import (
    CHECKER_BUILD,
    KERNEL_AXIOMS,
    ROUTES,
    pinned_dependencies,
    revision,
)

MARKER = "LOCAL_CURVE_AUDIT "
AUDIT_VERSION = 2
SLOT_PATTERN = re.compile(r"\bc\.([A-Za-z_][A-Za-z_0-9]*)")
VERIFIED_SLOTS = {
    **{
        knowl: match[1]
        for knowl, route in PROJECTIONS.items()
        if (match := SLOT_PATTERN.search(route.check))
    },
    **{knowl: slot for knowl, (_, slot) in LOCAL_PROJECTIONS.items()},
    **SLOTS,
}


def audit_source(ainvs: list[int], knowls: list[str]) -> str:
    """Build typed proof queries from the same trusted slots as the producer."""
    if len(ainvs) != 5 or any(type(value) is not int for value in ainvs):
        raise ValueError("Expected five integral Weierstrass coefficients")
    coefficients = ", ".join(map(str, ainvs))
    slots = ",\n      ".join(
        f"({json.dumps(knowl)}, `{'valid' if knowl == BOUND else 'correct'},"
        f" ← `(BrowserCurve.certificate.{VERIFIED_SLOTS[knowl]}))"
        for knowl in knowls
        if knowl in VERIFIED_SLOTS
    )
    legacy = sorted(
        {
            route.legacy
            for knowl in knowls
            if (route := ROUTES.get(knowl)) and route.legacy
        }
    )
    names = ", ".join(f"`BrowserCurve.{name}" for name in legacy)
    return f"""import VerifiedLmfdb.Tactic.CertifyEC

open Lean Elab Command Meta
set_option Elab.async false
certify_ec BrowserCurve from_json "witness.json"
example : BrowserCurve.curve = (⟨{coefficients}⟩ : WeierstrassCurve ℤ) := rfl

private def checkedOption (value : Expr) : MetaM (Option Expr) := do
  let value ← withTransparency .all <| whnf value
  return if value.isAppOfArity ``Option.some 2 then some value.appArg! else none

private def generatorProof (fact : Expr) : MetaM Expr := do
  let mut proofs := #[]
  if let some free ← checkedOption (← mkAppM ``VerifiedLmfdb.MordellWeilGeneratorsFact.free #[fact]) then
    proofs := proofs.push (← mkAppM ``VerifiedLmfdb.MwGeneratorsFact.correct #[free])
  if let some torsion ← checkedOption
      (← mkAppM ``VerifiedLmfdb.MordellWeilGeneratorsFact.torsion #[fact]) then
    let points ← mkAppM ``VerifiedLmfdb.TorsionGeneratorFamilyFact.points #[torsion]
    proofs := proofs.push (← mkAppM ``VerifiedLmfdb.MwGeneratorsFact.correct #[points])
    if let some orders ← checkedOption
        (← mkAppM ``VerifiedLmfdb.TorsionGeneratorFamilyFact.orders #[torsion]) then
      let orderProof ← forallTelescope (← inferType orders) fun indices _ => do
        mkLambdaFVars indices (← mkAppM ``Subtype.property #[mkAppN orders indices])
      proofs := proofs.push orderProof
  let first :: remaining := proofs.toList | throwError "Expected checked generator proofs"
  remaining.foldlM (fun combined proof => mkAppM ``And.intro #[combined, proof]) first

private def auditProof (index : Nat) (projection : Name) (stx : TSyntax `term) : TermElabM Json := do
  let entry ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let some fact ← checkedOption (← instantiateMVars entry)
    | throwError "Expected a verified certificate slot"
  let some factType := (← inferType fact).getAppFn.constName? |
    throwError "Expected a named certificate Fact type"
  let generators := factType == ``VerifiedLmfdb.MordellWeilGeneratorsFact
  let proof ← if generators then generatorProof fact else mkAppM (factType ++ projection) #[fact]
  let proposition ← inferType proof
  let name := Name.num `browserProof index
  addDecl (.thmDecl {{name, levelParams := [], type := proposition, value := proof}})
  let axioms ← Lean.collectAxioms name
  let shown ← if generators then pure (← dsimp proposition (← Simp.mkContext)).1
    else pure proposition
  let statement := (← ppExpr shown).pretty
  let hypotheses ← forallTelescope proposition fun args _ => do
    let mut requirements := #[]
    for arg in args do
      let domain ← inferType arg
      let head := domain.getAppFn.constName?.getD .anonymous
      if (← isProp domain) || head == `VerifiedLmfdb.Modularity.ArithmeticModularRealization ||
          (`VerifiedLmfdb.Assumptions).isPrefixOf head then
        requirements := requirements.push ((← ppExpr domain).pretty)
    pure requirements
  return Json.mkObj ([
    ("axioms", toJson (axioms.map Name.toString)),
    ("hypotheses", toJson hypotheses), ("statement", toJson statement)] ++
    if generators then [("generator_families", toJson true)] else [])

run_cmd do
  liftTermElabM do
    let slots : List (String × Name × TSyntax `term) := [
      {slots}]
    let mut proofs := #[]
    for (knowl, projection, slot) in slots do
      proofs := proofs.push (knowl, ← auditProof proofs.size projection slot)
    let mut named := #[]
    let names : List Name := [{names}]
    for name in names do
      if (← getEnv).contains name then
        named := named.push (name.toString, toJson ((← Lean.collectAxioms name).map Name.toString))
    let certificate ← Lean.collectAxioms `BrowserCurve.certificate
    IO.println <| "{MARKER}" ++ (Json.mkObj [
      ("certificate_axioms", toJson (certificate.map Name.toString)),
      ("proofs", Json.mkObj proofs.toList), ("named_theorems", Json.mkObj named.toList)]).compress
"""


def audit_curve(
    root: Path,
    verifier: dict[str, Any],
    curve: dict[str, Any],
    knowls: list[str],
    progress: Callable[[str], None],
) -> dict[str, Any]:
    """Recheck the stored witness and return the actual axiom and hypothesis audit."""
    payload = curve["witness_json"].encode("utf-8")
    if digest(payload) != curve["witness_sha256"]:
        raise ValueError("Stored witness digest mismatch")
    script = audit_source(json.loads(curve["ainvs_json"]), knowls)
    progress("waiting")
    with lock.build_lock(root, CHECKER_BUILD):
        progress("preparing")
        if revision(root) != verifier["verifier_revision"]:
            raise ValueError("The audit checkout does not match the recorded verifier")
        if pinned_dependencies(root) != verifier["dependencies"]:
            raise ValueError(
                "The audit dependencies do not match the recorded verifier"
            )
        built = lock.run(
            CHECKER_BUILD, cwd=root, root=root, capture_output=True, text=True
        )
        if built.returncode:
            raise ValueError(
                built.stderr or built.stdout or "Unable to refresh the checker"
            )
        with tempfile.TemporaryDirectory(
            prefix="verified-lmfdb-browser-audit-"
        ) as directory:
            work = Path(directory)
            (work / "witness.json").write_bytes(payload)
            source = work / "Audit.lean"
            source.write_text(script, encoding="utf-8")
            progress("checking")
            checked = lock.run(
                [
                    "lake",
                    "-f",
                    "lakefile.certificates.lean",
                    "env",
                    "lean",
                    str(source),
                ],
                cwd=root,
                root=root,
                capture_output=True,
                text=True,
            )
        if checked.returncode:
            raise ValueError(checked.stderr or checked.stdout or "Lean audit failed")
        if revision(root) != verifier["verifier_revision"]:
            raise ValueError("The checker changed during the audit")
    reports = [
        json.loads(line.removeprefix(MARKER))
        for line in checked.stdout.splitlines()
        if line.startswith(MARKER)
    ]
    if len(reports) != 1:
        raise ValueError("Lean did not emit exactly one curve audit")
    report = reports[0]
    report["version"] = AUDIT_VERSION
    for proof in report["proofs"].values():
        proof["project_axioms"] = sorted(set(proof["axioms"]) - KERNEL_AXIOMS)
    report["kernel_axioms"] = sorted(KERNEL_AXIOMS)
    report["knowl_theorems"] = {
        knowl: "BrowserCurve." + route.legacy
        for knowl in knowls
        if (route := ROUTES.get(knowl))
        and route.legacy
        and "BrowserCurve." + route.legacy in report["named_theorems"]
    }
    report["verifier_revision"] = verifier["verifier_revision"]
    report["witness_sha256"] = curve["witness_sha256"]
    return report
