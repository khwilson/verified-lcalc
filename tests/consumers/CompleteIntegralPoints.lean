/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import VerifiedLmfdbTests.Fixtures.Curve27a3
import VerifiedLmfdbTests.Fixtures.LmfdbCI

/-! # Consume the checked complete integral-point set. -/

open VerifiedLmfdb VerifiedLmfdb.Examples.Curve27a3 Lean Elab Command

/-- Count distinct affine integral points even though the source lists the seed twice. -/
theorem imported_complete_integer_count : Nat.card Checked.curve.integralPoints = 2 :=
  ((Checked.certificate.integralPoints.bind IntegralPointsFact.complete).get
    (by decide +kernel)).integralPoints_card

example : (Checked.certificate.integralPoints.bind IntegralPointsFact.complete).isSome = true :=
  by rfl
example : Checked.certificate.regulator.isSome = true := by rfl
example :
    (Checked.certificate.regulator.get (by decide +kernel)).exact_value.isSome = true :=
  rfl

/-- The imported 286.f1 certificate rules out all integral points via reduction modulo four. -/
theorem imported_mod_four_integral_count : Nat.card LMFDB.C286f1.curve.integralPoints = 0 :=
  ((LMFDB.C286f1.certificate.integralPoints.bind IntegralPointsFact.complete).get
    (by decide +kernel)).integralPoints_card

certify_ec SageRealLiteralRegulator from_json_string
  r#"{
    "ainvs":[0,0,1,0,-7],
    "regulator":{"__RealLiteral__":0,"data":"1.000000000000000000000","prec":97}
  }"#
  with_proofs proofs

example : SageRealLiteralRegulator.certificate.regulator.isSome = true := by rfl

theorem imported_regulator_value_is_one :
    ((Checked.certificate.regulator.get (by decide +kernel)).exact_value.get
      (by decide +kernel)).val = 1 := rfl

theorem imported_regulator_eq_one :
    (Checked.curve.baseChange ℚ).toAffine.regulator = 1 := by
  let value := (Checked.certificate.regulator.get (by decide +kernel)).exact_value.get
    (by decide +kernel)
  calc
    (Checked.curve.baseChange ℚ).toAffine.regulator = value.val := value.property
    _ = 1 := rfl

theorem imported_regulator_within_error :
    |(Checked.curve.baseChange ℚ).toAffine.regulator -
      ((Checked.certificate.regulator.get (by decide +kernel)).reported : ℝ)| ≤
      ((Checked.certificate.regulator.get (by decide +kernel)).error : ℝ) :=
  (Checked.certificate.regulator.get (by decide +kernel)).within_error

certify_ec ExactRegulator from
  { equation := curve, regulator := some ⟨1, none⟩ }
  with_proofs proofs

example : ExactRegulator.certificate.regulator.isSome = true := by rfl
example : ExactRegulator.claimed_regulator.error = none := by decide +kernel

certify_ec ApproxRegulator from
  { equation := curve, regulator := some ⟨999 / 1000, some (1 / 1000)⟩ }
  with_proofs proofs

example : ApproxRegulator.certificate.regulator.isSome = true := by rfl

certify_ec TypedApproxRegulator from
  { equation := curve, regulator := some ⟨999 / 1000, some (1 / 1000)⟩ }
  with_proofs proofs

example : TypedApproxRegulator.certificate.regulator.isSome = true := by rfl

certify_ec NoRankForRegulator from
  { equation := curve, regulator := some ⟨1, none⟩ }

example : NoRankForRegulator.certificate.regulator.isNone = true := by rfl

def partialProofs : IntegralCurveProofs curve :=
  { proofs with algebraicRank := some ((proofs.algebraicRank.get (by decide +kernel)).weaken
      0 1 (by decide +kernel) (by decide +kernel)) }

certify_ec PartialRankForRegulator from
  { equation := curve, regulator := some ⟨1, none⟩ }
  with_proofs partialProofs

example : (PartialRankForRegulator.certificate.rank.bind RankFact.exactRank).isNone = true := by rfl
example : PartialRankForRegulator.certificate.regulator.isNone = true := by rfl

private meta def expectRegulatorRejected (name : Name) (command : Syntax) : CommandElabM Unit := do
  let messages := (← get).messages
  let failed ← try
    elabCommand command
    pure (← get).messages.hasErrors
  catch _ => pure true
  set { (← get) with messages }
  unless failed do throwError "Incorrect regulator report accepted: {name}"
  for suffix in [`curve, `certificate, `regulator_value_valid, `regulator_eq_one,
      `padic_regulator_valid, `padic_regulator_good_ordinary, `padic_regulator_fact] do
    if (← getEnv).contains (name ++ suffix) then
      throwError "Rejected regulator report leaked {name ++ suffix}"

run_cmd do
  expectRegulatorRejected `DisjointRegulator (← `(certify_ec DisjointRegulator from
    { equation := curve, regulator := some ⟨99 / 100, some 1 / 1000⟩ }
    with_proofs proofs))
  expectRegulatorRejected `NegativeRegulatorError (← `(certify_ec NegativeRegulatorError from
    { equation := curve, regulator := some ⟨1, some (-1)⟩ }
    with_proofs proofs))
/-- The imported aggregate preserves the reported prime and the three ball coordinates. -/
theorem imported_padic_regulator_coordinates :
    let fact := Checked.certificate.padicRegulator.get (by rfl)
    ((fact.report.p : ℕ), fact.report.prec, fact.report.val, fact.report.unit) = (7, 20, 0, 1) :=
  rfl

/-- Read the exact enclosure of the determinant from the compiled mixed certificate. -/
theorem imported_padic_regulator_contains :
    let fact := Checked.certificate.padicRegulator.get (by rfl)
    letI := fact.elliptic
    letI : Fact (fact.report.p : ℕ).Prime := ⟨fact.report.p.property⟩
    ‖VerifiedLmfdb.EllipticCurve.rankZeroPadicRegulator (Checked.curve.baseChange ℚ)
        fact.rankZero fact.report.p -
      (fact.report.p : ℚ_[(fact.report.p : ℕ)]) ^ fact.report.val *
        (fact.report.unit : ℚ_[(fact.report.p : ℕ)])‖ ≤
      ((fact.report.p : ℕ) : ℝ) ^ (-fact.report.prec) :=
  (Checked.certificate.padicRegulator.get (by rfl)).contains

run_cmd do
  let modularity := ``VerifiedLmfdb.Assumptions.ellipticModularity
  unless (← liftTermElabM <| Lean.collectAxioms ``Checked.conductor).contains modularity do
    throwError "Expected the mixed certificate's conductor to depend on modularity"
  for fact in [``Checked.certificate, ``imported_padic_regulator_coordinates,
      ``imported_padic_regulator_contains] do
    for axiomName in ← liftTermElabM <| Lean.collectAxioms fact do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected p-adic regulator axiom in {fact}: {axiomName}"

certify_ec TypedPadicRegulator from
  { equation := curve, padicRegulator := some ⟨7, 1, 0, 1⟩ }
  with_proofs proofs

example : TypedPadicRegulator.certificate.padicRegulator.isSome = true := rfl

-- The p = 53 row from https://www.lmfdb.org/EllipticCurve/Q/data/37.a1.
-- Absolute precision 20 permits 21 unit digits.
-- The catalogue class and rank are metadata and the row supplies no determinant proof.
certify_ec PositiveRankPadicReport from_json_string
  r#"{
    "ainvs":[0,0,1,-1,0],
    "rank":1,
    "padic_regulator":{
      "lmfdb_iso":"37.a","p":53,"prec":20,"val":"-1","unit":28826931810788641528595139585738795
    }
  }"#

example : PositiveRankPadicReport.certificate.padicRegulator.isNone = true := rfl
example : PositiveRankPadicReport.claimed_padic_regulator.val = -1 := rfl

-- A signed-valuation report can retain more unit digits than its absolute precision.
certify_ec SignedValuationPadicReport from
  { equation := curve, padicRegulator := some ⟨7, 1, -1, 8⟩ }

example : SignedValuationPadicReport.certificate.padicRegulator.isNone = true := rfl

certify_ec PartialRankForPadicRegulator from
  { equation := curve, padicRegulator := some ⟨7, 20, 0, 1⟩ }
  with_proofs partialProofs

example : PartialRankForPadicRegulator.certificate.padicRegulator.isNone = true := rfl

run_cmd do
  expectRegulatorRejected `BadReductionPadicRegulator (← `(
    certify_ec BadReductionPadicRegulator from
    { equation := curve, padicRegulator := some ⟨3, 20, 0, 1⟩ }
    with_proofs proofs))
  expectRegulatorRejected `SupersingularPadicRegulator (← `(
    certify_ec SupersingularPadicRegulator from
    { equation := curve, padicRegulator := some ⟨5, 20, 0, 1⟩ }
    with_proofs proofs))
  expectRegulatorRejected `ShortPadicRegulator (← `(certify_ec ShortPadicRegulator from
    { equation := curve, padicRegulator := some ⟨7, 0, 0, 1⟩ }
    with_proofs proofs))
  expectRegulatorRejected `UnnormalizedPadicRegulator (← `(
    certify_ec UnnormalizedPadicRegulator from
    { equation := curve, padicRegulator := some ⟨7, 1, 0, 8⟩ }
    with_proofs proofs))
  expectRegulatorRejected `WrongCenterPadicRegulator (← `(
    certify_ec WrongCenterPadicRegulator from
    { equation := curve, padicRegulator := some ⟨7, 20, 0, 2⟩ }
    with_proofs proofs))

example : (Checked.certificate.integralPoints.bind IntegralPointsFact.fibers).isSome = true :=
  by rfl
example : (Checked.certificate.rank.bind RankFact.exactRank).isSome = true := by rfl

example :
    ((Checked.certificate.integralPoints.bind IntegralPointsFact.complete).get
      (by decide +kernel)).coordinates =
    ({(3, -5), (3, 4)} : Finset (ℤ × ℤ)) := by decide +kernel

example : Module.finrank ℤ (Checked.curve.baseChange ℚ).toAffine.Point = 0 :=
  (Checked.certificate.rank.get (by decide +kernel)).correct.1 _ rfl

certify_ec ReuseSupport from
  { equation := Checked.curve, integralFiberRoots := some [(3, -5), (3, 4), (3, -5)],
    numIntegralPoints := some 2 }
  with_proofs { integralXSupport := some Checked.integral_point_certificate.support }

example : Nat.card ReuseSupport.curve.integralPoints = 2 := ReuseSupport.num_int_pts
example : ReuseSupport.listed_integral_coordinates.card ≤ 2 :=
  ReuseSupport.listed_integral_count_lower_bound

certify_ec OneSeed from
  { equation := Checked.curve, integralFiberRoots := some [(3, 4)], numIntegralPoints := some 2 }

example : OneSeed.listed_integral_coordinates.card ≤ 2 :=
  OneSeed.listed_integral_count_lower_bound
example : (OneSeed.certificate.integralPoints.bind IntegralPointsFact.fibers).isSome = true :=
  by rfl
example : (OneSeed.certificate.integralPoints.bind IntegralPointsFact.complete).isNone = true :=
  by rfl

certify_ec NoSupport from_json_string
  r#"{"ainvs":[0,0,1,0,-7],"xcoord_integral_points":[3],"num_int_pts":2}"#

example : NoSupport.listed_integral_coordinates.card = 2 := by decide +kernel
example : NoSupport.witness.numIntegralPoints = some 2 := rfl
example : (NoSupport.certificate.integralPoints.bind IntegralPointsFact.complete).isNone = true :=
  by rfl
example : (NoSupport.certificate.integralPoints.bind IntegralPointsFact.fibers).isSome = true :=
  by rfl

certify_ec DuplicateListedPoints from
  { equation := curve, integralCoordinates := some [(3, 4), (3, 4)], numIntegralPoints := some 1 }

example : DuplicateListedPoints.listed_integral_coordinates.card ≤ 1 :=
  DuplicateListedPoints.listed_integral_count_lower_bound

private meta def expectCountRejected (name : Name) (command : Syntax) : CommandElabM Unit := do
  let messages := (← get).messages
  let failed ← try
    elabCommand command
    pure (← get).messages.hasErrors
  catch _ => pure true
  set { (← get) with messages }
  unless failed do throwError "Incorrect integral point count accepted: {name}"
  for suffix in [`curve, `num_int_pts, `certificate, `integral_point_certificate,
      `integral_points_complete] do
    if (← getEnv).contains (name ++ suffix) then
      throwError "Rejected integral point count leaked {name ++ suffix}"

certify_ec ModTwoHasSolution from_json_string
  r#"{"ainvs":[1,1,1,0,-1],"xcoord_integral_points":[],"num_int_pts":0}"#

example : (ModTwoHasSolution.certificate.integralPoints.bind IntegralPointsFact.complete) =
    none := rfl

certify_ec ModThreeObstruction from_json_string
  r#"{"ainvs":[0,0,0,2,2],"xcoord_integral_points":[],"num_int_pts":0,
      "integral_point_obstruction_modulus":3}"#

example : Nat.card ModThreeObstruction.curve.integralPoints = 0 :=
  ModThreeObstruction.num_int_pts

run_cmd do
  if (← getEnv).contains `NoSupport.num_int_pts then
    throwError "A raw count without exhaustive support became a theorem"
  expectCountRejected `WrongCount (← `(certify_ec WrongCount from
    { equation := curve, integralFiberRoots := some [(3, 4)], numIntegralPoints := some 1 }
    with_proofs { integralXSupport := some integralSupport }))
  expectCountRejected `MissingSeed (← `(certify_ec MissingSeed from
    { equation := curve, integralFiberRoots := some [], numIntegralPoints := some 0 }
    with_proofs { integralXSupport := some integralSupport }))
  expectCountRejected `UndersizedWithoutSupport (← `(certify_ec UndersizedWithoutSupport from
    { equation := curve, integralCoordinates := some [(3, 4), (3, 4), (3, -5)],
      numIntegralPoints := some 1 }))
  expectCountRejected `UndersizedSeedFiber (← `(certify_ec UndersizedSeedFiber from
    { equation := curve, integralFiberRoots := some [(3, 4)], numIntegralPoints := some 1 }))
  expectCountRejected `FalseObstructionCount (← `(certify_ec FalseObstructionCount
    from_json_string
      r#"{"ainvs":[1,1,1,0,-1],"xcoord_integral_points":[],"num_int_pts":1,
          "integral_point_obstruction_modulus":4}"#))
  for fact in [``imported_complete_integer_count, ``imported_mod_four_integral_count,
      ``Checked.certificate, ``Checked.algebraic_rank,
      ``Checked.regulator_eq_one, ``Checked.regulator_within_error,
      ``imported_regulator_eq_one, ``imported_regulator_within_error,
      ``natCard_rational_points] do
    for axiomName in ← liftTermElabM (Lean.collectAxioms fact) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected integral-point axiom in {fact}: {axiomName}"

private def emptyIntegralModel : WeierstrassCurve ℤ := ⟨0, 0, 1, 1, 1⟩

private def emptyIntegralSupport : IntegralXSupport emptyIntegralModel where
  xs := []
  covers x y h := by
    have he : y ^ 2 + y = x ^ 3 + x + 1 := by
      simpa [WeierstrassCurve.Affine.equation_iff, emptyIntegralModel,
        WeierstrassCurve.toAffine] using h
    have impossible : ∀ a b : ZMod 2, b ^ 2 + b ≠ a ^ 3 + a + 1 := by decide +kernel
    have hz := congrArg (Int.castRingHom (ZMod 2)) he
    apply (impossible x y ?_).elim
    simpa only [map_pow, map_add, map_one, Int.coe_castRingHom] using hz

certify_ec EmptyIntegral from
  { equation := emptyIntegralModel, integralFiberRoots := some [], numIntegralPoints := some 0 }
  with_proofs { integralXSupport := some emptyIntegralSupport }

example : Finite EmptyIntegral.curve.integralPoints ∧
    Nat.card EmptyIntegral.curve.integralPoints = 0 := by
  let facts := (EmptyIntegral.certificate.integralPoints.bind
    IntegralPointsFact.complete).get (by decide +kernel)
  exact ⟨facts.finite, facts.integralPoints_card⟩
