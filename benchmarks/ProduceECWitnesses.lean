/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdb.Tactic.Json
import VerifiedLmfdb.Tactic.CurveDataJson
import VerifiedLmfdb.Verification.CurveData
import VerifiedLmfdb.Verification.AbcQuality

/-! The remaining benchmark-only analytic and abc witness search.
Python supplies the finite reduction transcripts. The JSON output is untrusted input
for `certify_ec`. -/

open Lean VerifiedLmfdb VerifiedLmfdb.EllipticCurve

private def number (n : Int) : Json := .str (toString n)
private def natural (n : Nat) : Json := .str (toString n)
private def rational (q : Rat) : Json := .str s!"{q.num}/{q.den}"
private def interval (i : Rat × Rat) : Json := toJson [rational i.1, rational i.2]

private def tateJson : Option TateWitness → Json
  | none => .null
  | some w => Json.mkObj [
      ("r", number w.r), ("s", number w.s), ("t", number w.t),
      ("starT", number w.starT), ("cubicRoot", number w.cubicRoot),
      ("quadraticRoot", number w.quadraticRoot), ("chain", toJson (w.chain.map number)),
      ("kodaira", number w.kodaira)]

-- Factor the same integer used by the verifier. Preserve the reported center,
-- including when its asserted radius will fail verification.
private def proposeAbcQuality (e : WeierstrassCurve ℤ) (j : Json) :
    Except String (List (String × Json) × List String) := do
  let .ok claim := j.getObjVal? "abc_quality" | return ([], [])
  if claim == .null then return ([], [])
  let invariant := Certification.abcJ e
  if invariant = 0 || invariant = 1728 then
    return ([], ["abc_quality_undefined"])
  let _ ← CurveDataJson.exactReportedDecimal claim
  let q := invariant / 1728
  let c : ℤ := q.den
  let product := (q.num * (c - q.num) * c).natAbs
  -- Mathlib uses trial division. Leave larger products for supplied evidence.
  if product > 10 ^ 12 then
    return ([], ["abc_quality_factorization_inconclusive"])
  let factors := product.primeFactorsList
  return ([("abc_quality_evidence", Json.mkObj [
    ("error", rational (1 / 10 ^ 12)), ("factors", toJson (factors.map natural))])], [])

private def encodeWitness (w : EllipticWitness) : Except String Json := do
  let some m := w.minimality | throw "Missing minimality data"
  let some d := w.localData | throw "Missing local reduction data"
  let (e, N, bits, terms, steps, cutoff, cs, al, ah, tail, box, evaluator, m, d, rank) ←
    match w.centralResult, w.derivativeResult with
    | some r, none =>
      pure (r.equation, r.conductor, r.policy.precisionBits, r.termLimit, 0, 0,
       r.coefficients, r.alphaLo, r.alphaHi, r.tail, r.box,
       [("geometric_upper", rational r.geometricUpper)], m, d, "0")
    | none, some r =>
      pure (r.equation, r.conductor, r.policy.precisionBits, r.termLimit,
       r.stepsPerUnit, r.cutoff, r.coefficients, r.alphaLo, r.alphaHi, r.tail, r.box,
       [("finite", interval r.finite)], m, d, "1")
    | _, _ => throw "Expected exactly one numerical rank payload"
  return Json.mkObj [
    ("schema", .str "lcalc.ec-rank.v1"),
    ("subject", Json.mkObj [
      ("ainvs", toJson ([e.a₁, e.a₂, e.a₃, e.a₄, e.a₆].map number)),
      ("conductor", natural N)]),
    ("parameters", Json.mkObj [
      ("precision_bits", natural bits), ("terms", natural terms),
      ("steps_per_unit", natural steps), ("cutoff", natural cutoff)]),
    ("rank", .str rank), ("coefficients", toJson (cs.map number)),
    ("arithmetic", Json.mkObj [
      ("minimality", toJson (m.primes.map natural)),
      ("at_two", tateJson d.atTwo), ("at_three", tateJson d.atThree)]),
    ("enclosure", Json.mkObj [
      ("real", interval (box.reLo, box.reHi)), ("imag", interval (box.imLo, box.imHi))]),
    ("evaluator", Json.mkObj
      ([("alpha", interval (al, ah)), ("tail", rational tail)] ++ evaluator))]

private def propose (e : WeierstrassCurve ℤ) (N : Nat) (m : MinimalityWitness)
    (d : WildData) :
    Except String EllipticWitness := do
  if e.Δ = 0 then throw "singular_input"
  let ps := m.primes.eraseDups
  let (level, sign) := wildConductorRootFromPrimes e d ps
  unless level == N do throw "conductor_mismatch"
  if sign = 1 then
    for terms in [4, 8, 16, 24, 32, 48, 64, 96, 128] do
      if let some r := evaluateCentral e N sign terms then
        if r.box.excludesZero then return .central r m d
    throw "central_enclosure_inconclusive"
  else if sign = -1 then
    for (terms, steps, cutoff) in
        [(24, 1, 8), (32, 1, 12), (48, 1, 16), (64, 2, 16), (96, 4, 24), (128, 8, 32)] do
      if let some r := evaluateDerivative e N terms steps cutoff then
        if r.box.excludesZero then return .derivative r m d
    throw "derivative_enclosure_inconclusive"
  else throw "root_number_inconclusive"

-- The last displayed decimal place determines the requested rounding tolerance.
private def displayedHalfUnit (j : Json) : Except String Rat := do
  let text ← match j with
    | .str s => pure s
    | .obj _ => j.getObjValAs? String "data"
    | _ =>
      let number ← j.getNum?
      return 1 / (2 * (10 : Rat) ^ number.exponent)
  let (digits, power) ← match text.toLower.splitOn "e" with
    | [digits] => pure (digits, (0 : Int))
    | [digits, exponent] =>
      let exponent := if exponent.startsWith "+" then exponent.drop 1 |>.toString else exponent
      let some power := exponent.toInt? | throw "Invalid reported decimal exponent"
      unless power.natAbs ≤ 512 do throw "Oversized reported decimal exponent"
      pure (digits, power)
    | _ => throw "Invalid reported decimal"
  let places := match digits.splitOn "." with
    | [_, fractional] => fractional.length
    | _ => 0
  let scale := power - (places : Int)
  return if scale < 0 then 1 / (2 * (10 : Rat) ^ scale.natAbs)
    else (10 : Rat) ^ scale.natAbs / 2

private def proposeSpecialValue (j : Json) (w : EllipticWitness) :
    Except String (List (String × Json) × List String) := do
  let some raw := CurveDataJson.optionalData j "special_value" | return ([], [])
  let reported ← CurveDataJson.exactReportedDecimal raw
  let halfUnit ← displayedHalfUnit raw
  let (lo, hi) ← match w.centralResult, w.derivativeResult with
    | some r, none => pure (r.box.reLo, r.box.reHi)
    | none, some r => pure r.realDerivativeBounds
    | _, _ => throw "Expected exactly one rank-zero or rank-one enclosure"
  -- Both supported Taylor coefficients have factorial one.
  let radius := max |lo - reported| |hi - reported|
  let disjoint := decide (reported + halfUnit < lo ∨ hi < reported - halfUnit)
  let (error, obligations) :=
    if disjoint then (halfUnit, ["special_value_disagrees_with_enclosure"])
    else if radius > halfUnit then (radius, ["special_value_precision_inconclusive"])
    else (radius, [])
  return ([("special_value_evidence", Json.mkObj [("error", rational error)])], obligations)

private def proposeNativeAnalytic (j : Json) :
    Except String (List (String × Json) × List String) := do
  if (CurveDataJson.optionalData j "analytic_rank").isNone &&
      (CurveDataJson.optionalData j "special_value").isNone then return ([], [])
  let e ← CurveDataJson.equation j
  let some rawConductor := CurveDataJson.optionalData j "conductor" |
    return ([], ["analytic_witness_requires_conductor"])
  let conductor ← CurveDataJson.nonnegativeInteger rawConductor
  let some m ← CurveDataJson.minimalityField j |
    return ([], ["analytic_witness_inconclusive:minimality_inconclusive"])
  let some d ← CurveDataJson.localDataField j |
    return ([], ["analytic_witness_inconclusive:wild_reduction_inconclusive"])
  -- Search the equation's independently computed sign; the native ranks are never used.
  match propose e conductor m d with
  | .error reason => return ([], ["analytic_witness_inconclusive:" ++ reason])
  | .ok witness => do
    let rank ← encodeWitness witness
    let (specialEvidence, obligations) ← proposeSpecialValue j witness
    return (("analytic_witness", rank) :: specialEvidence, obligations)

private def proposeSingleCurve (j : Json) : Except String Json := do
  let e ← CurveDataJson.equation j
  let (abc, abcObligations) ← proposeAbcQuality e j
  let (analytic, analyticObligations) ← proposeNativeAnalytic j
  return Json.mkObj [
    ("evidence", Json.mkObj (abc ++ analytic)),
    ("obligations", toJson (abcObligations ++ analyticObligations))]

/-- Propose the numerical and abc recipe for one equation on stdout. -/
def main (args : List String) : IO UInt32 := do
  let ["--arithmetic", input] := args |
    throw (IO.userError "Usage: --arithmetic INPUT.json")
  let raw ← IO.FS.readFile input
  let evidence ← IO.ofExcept ((Json.parse raw).bind proposeSingleCurve)
  IO.println evidence.compress
  return 0
