/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
import CertifiedCurves.Invariants
import VerifiedLmfdb.Verification.Conductor
import VerifiedLmfdb.Verification.WeierstrassInvariants
import Lean

/-! Reuse invariant certificates from a compiled certificate module. -/

theorem imported_j_invariant : (Invariants37.curve.baseChange ℚ).j = 110592 / 37 :=
  Invariants37.j_invariant

theorem imported_bad_prime : 37 ∈ Invariants37.claimed_bad_primes :=
  (Invariants37.bad_primes 37).mpr ⟨by decide, by decide⟩

theorem imported_coefficient_prefix :
    (List.range 8).map (fun n => (Invariants37.curve.baseChange ℚ).LFunction (n + 1)) =
      [1, -2, -3, 2, -2, 6, -1, 0] := Invariants37.dirichlet_coefficients

theorem imported_semistability : WeierstrassCurve.IsSemistable (NumberField.RingOfIntegers ℚ)
    (Invariants37.curve.baseChange ℚ) := Invariants37.semistable.mpr rfl

theorem imported_squarefree_discriminant : Squarefree Invariants37.curve.Δ.natAbs :=
  Invariants37.squarefree_discriminant.mpr rfl

theorem imported_local_invariants (row : VerifiedLmfdb.LocalReductionClaim)
    (h : row ∈ Invariants37.claimed_local_invariants) :
    row.Spec Invariants37.curve := Invariants37.local_invariants row h

example : VerifiedLmfdb.DiscriminantWitness ℤ := ProofCarrying37.discriminant_witness

example : ProofCarrying37.discriminant_witness.curve.Δ = 37 :=
  ProofCarrying37.discriminant_witness.discriminant_eq

example : FileProofCarrying37.curve.Δ = 37 := FileProofCarrying37.discriminant

example : VerifiedLmfdb.EllipticProofs ProofCarrying37.curve := ProofCarrying37.checked_facts

example : ProofCarrying37.checked_facts.bInvariants.map Subtype.val = some (0, -2, 1, -1) := rfl
example : ProofCarrying37.checked_facts.cInvariants.map Subtype.val = some (48, -216) := rfl
example : ProofCarrying37.checked_facts.discriminant.map Subtype.val = some 37 := rfl

example : Invariants37.checked_facts.bInvariants.isSome = true := rfl
example : Invariants37.checked_facts.cInvariants.isSome = true := rfl
example : Invariants37.checked_facts.discriminant.isSome = true := rfl

/-- A newly compiled finite projection of a certificate that also checked a modular conductor. -/
theorem imported_aggregate_discriminant :
    Invariants37.curve.Δ = (Invariants37.certificate.equationFacts.discriminant.getD
      ⟨Invariants37.curve.Δ, rfl⟩).val :=
  (Invariants37.certificate.equationFacts.discriminant.getD ⟨Invariants37.curve.Δ, rfl⟩).property

/-- The conductor projection takes an explicit realization of the same curve. -/
theorem imported_aggregate_conductor
    (model : VerifiedLmfdb.Modularity.ArithmeticModularRealization Invariants37.curve) :
    model.level = 37 :=
  (Invariants37.certificate.conductor.get (by decide +kernel)).correct model

/-- The checked discriminant valuation is available without using modularity. -/
theorem imported_aggregate_finite_local_row :
    VerifiedLmfdb.LocalPrimeSpec PartialLocal37.curve 37 () ∧
      PartialLocal37.curve.Δ.natAbs.factorization 37 = 1 := by
  let row :=
    PartialLocal37.certificate.discriminantValuation.checkedPrimeRows[0]'(by decide +kernel)
  exact row.correct.2

/-- The complete valuation roster covers precisely the intrinsic bad primes. -/
theorem imported_intrinsic_bad_prime_coverage (p : ℕ) [Fact p.Prime] :
    WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
        (Invariants37.curve.baseChange ℚ) ∧
      (p ∈ [37] ↔ ¬ (Invariants37.curve.baseChange (ZMod p)).IsElliptic) :=
  let coverage := (Invariants37.certificate.discriminantValuation.get (by rfl)).correct rfl
  ⟨coverage.1, coverage.2.2.2 p⟩

/-- The standalone bad-reduction Fact keeps the minimality of its equation. -/
theorem imported_bad_reduction_minimality :
    WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
      (Invariants37.curve.baseChange ℚ) :=
  (Invariants37.certificate.badReduction.get (by rfl)).correct.1

/-- The supplied local exponent is accessible through the conditional family. -/
theorem imported_aggregate_conductor_valuation
    (model : VerifiedLmfdb.Modularity.ArithmeticModularRealization Invariants37.curve) :
    model.level.factorization 37 = 1 :=
  let row := Invariants37.certificate.conductorValuation.checkedPrimeRows[0]'(by decide +kernel)
  row.correct.2 model

/-- The flat discriminant Fact retains both minimality and the absolute value. -/
theorem imported_knowl_discriminant :
    WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
        (Invariants37.curve.baseChange ℚ) ∧ Invariants37.curve.Δ.natAbs = 37 :=
  (Invariants37.certificate.discriminant.get (by rfl)).correct.1 37 rfl

/-- The flat semistability Fact states the same intrinsic predicate. -/
theorem imported_knowl_semistability :
    WeierstrassCurve.IsSemistable (NumberField.RingOfIntegers ℚ)
      (Invariants37.curve.baseChange ℚ) :=
  (Invariants37.certificate.semistable.get (by rfl)).correct.mpr rfl

/-- The squarefree Fact carries minimality independently of the transitional aggregate. -/
theorem imported_knowl_squarefree :
    WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
        (Invariants37.curve.baseChange ℚ) ∧ Squarefree Invariants37.curve.Δ.natAbs :=
  ⟨(Invariants37.certificate.squarefreeDiscriminant.get (by rfl)).correct.1,
    (Invariants37.certificate.squarefreeDiscriminant.get (by rfl)).correct.2.mpr rfl⟩

example : Invariants37.certificate.discriminant.bind VerifiedLmfdb.DiscriminantFact.absolute =
    some 37 := rfl
example : Invariants37.certificate.semistable.map VerifiedLmfdb.SemistableFact.value =
    some true := rfl
example : Invariants37.certificate.squarefreeDiscriminant.map
    VerifiedLmfdb.SquarefreeDiscriminantFact.value = some true := rfl
example : Invariants37.certificate.potentialGoodReduction = none := rfl
example : Invariants37.certificate.primeCoefficients = none := rfl
example : Invariants37.certificate.dirichletCoefficients.map
    VerifiedLmfdb.DirichletCoefficientsFact.values = some [1, -2, -3, 2, -2, 6, -1, 0] := rfl

open Lean Elab Command in
run_cmd do
  let modularity := ``VerifiedLmfdb.Assumptions.ellipticModularity
  let conductorAxioms ← liftTermElabM <| Lean.collectAxioms ``Invariants37.conductor
  unless conductorAxioms.contains modularity do
    throwError "The mixed certificate lacks its expected modularity-dependent conductor"
  for fact in [``imported_aggregate_discriminant, ``imported_aggregate_conductor,
      ``imported_aggregate_conductor_valuation, ``imported_aggregate_finite_local_row,
      ``imported_intrinsic_bad_prime_coverage, ``imported_bad_reduction_minimality,
      ``imported_knowl_discriminant, ``imported_knowl_semistability, ``imported_knowl_squarefree] do
    let finiteAxioms ← liftTermElabM <| Lean.collectAxioms fact
    for name in finiteAxioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected aggregate axiom in {fact}: {name}"

example : Invariants37.certificate.jInvariant.map VerifiedLmfdb.JInvariantFact.j =
    some (110592 / 37) := rfl
example : Invariants37.certificate.discriminant.bind VerifiedLmfdb.DiscriminantFact.sign = some 1 :=
  rfl
example : ProofCarrying37.certificate.equationFacts.discriminant.map Subtype.val = some 37 := rfl

certify_ec ReusedAggregateFacts from
  { equation := Invariants37.certificate.equation, cInvariants := some (48, -216) }
  with_proofs Invariants37.certificate.equationFacts

example : ReusedAggregateFacts.certificate.equationFacts.bInvariants.map Subtype.val =
    some (0, -2, 1, -1) := rfl
example : ReusedAggregateFacts.certificate.equationFacts.cInvariants.map Subtype.val =
    some (48, -216) := rfl

namespace FactConstructors

open VerifiedLmfdb

example : (verifyJInvariant (curve := Invariants37.curve) (110592 / 37)).toOption.map
    JInvariantFact.j = some (110592 / 37) := by decide +kernel
example : (verifyJInvariant (curve := Invariants37.curve) 0).toOption.isNone = true := by
  decide +kernel

/-- The executable comparison gives the exact rational j-invariant. -/
theorem constructed_j_invariant : (Invariants37.curve.baseChange ℚ).j = 110592 / 37 := by
  let fact := (verifyJInvariant (curve := Invariants37.curve) (110592 / 37)).toOption.get
    (by decide +kernel)
  have value : fact.j = 110592 / 37 := by decide +kernel
  exact fact.correct.trans value

/-- The same typed result is available through the imported aggregate. -/
theorem aggregate_j_invariant : (Invariants37.curve.baseChange ℚ).j = 110592 / 37 :=
  (Invariants37.certificate.jInvariant.get (by rfl)).correct

private def minimality : GlobalMinimalityFact Invariants37.curve :=
  (Invariants37.certificate.minimalWeierstrassEquation.get (by rfl))

private def transcripts : LocalTranscriptsFact Invariants37.curve :=
  Invariants37.certificate.localTranscripts.get (by rfl)

example : (verifyConductor minimality transcripts 37).toOption.map ConductorFact.n = some 37 := by
  decide +kernel
example : (verifyConductor minimality transcripts 38).toOption.isNone = true := by decide +kernel

/-- The executable comparison identifies the level for an explicitly supplied realization. -/
theorem constructed_conductor
    (model : Modularity.ArithmeticModularRealization Invariants37.curve) : model.level = 37 := by
  let fact := (verifyConductor minimality transcripts 37).toOption.get (by decide +kernel)
  have value : fact.n = 37 := by decide +kernel
  exact (fact.correct model).trans value

example : (verifyDiscriminant minimality 37).toOption.isSome = true := by decide +kernel
example : (verifyDiscriminant minimality 38).toOption.isNone = true := by decide +kernel
example : (verifySemistable minimality true).toOption.isSome = true := by decide +kernel
example : (verifySemistable minimality false).toOption.isNone = true := by decide +kernel
example : (verifySquarefreeDiscriminant minimality Invariants37.minimality
    Invariants37.minimality_valid true).toOption.isSome = true := by decide +kernel
example : (verifySquarefreeDiscriminant minimality Invariants37.minimality
    Invariants37.minimality_valid false).toOption.isNone = true := by decide +kernel
example : (verifyPotentialGoodReduction (curve := Invariants37.curve) false).toOption.isSome =
    true := by decide +kernel
example : (verifyPotentialGoodReduction (curve := Invariants37.curve) true).toOption.isNone =
    true := by decide +kernel
example : (verifyPrimeCoefficients Invariants37.nonsingular [(2, -2), (3, -3)]).toOption.isSome =
    true := by decide +kernel
example : (verifyPrimeCoefficients Invariants37.nonsingular [(2, 99)]).toOption.isNone =
    true := by decide +kernel
example : (verifyDirichletCoefficients Invariants37.nonsingular Invariants37.minimality
    Invariants37.minimality_valid [1, -2, -3]).toOption.isSome = true := by decide +kernel
example : (verifyDirichletCoefficients Invariants37.nonsingular Invariants37.minimality
    Invariants37.minimality_valid [1, 99]).toOption.isNone = true := by decide +kernel

certify_ec ReusedMinimality from
  { equation := Invariants37.curve, minimalDiscriminantAbs := some 37, semistable := some true }
  with_proofs ({ globalMinimality := some minimality } : IntegralCurveProofs Invariants37.curve)

certify_ec JsonReusedMinimality from_json_string
  r#"{"ainvs":[0,0,1,-1,0],"absD":37,"semistable":true}"#
  with_proofs ({ globalMinimality := some minimality } : IntegralCurveProofs Invariants37.curve)

example : ReusedMinimality.witness.minimality = none := rfl
example : ReusedMinimality.certificate.minimalityTranscript = none := rfl
example : ReusedMinimality.certificate.discriminant.bind
  VerifiedLmfdb.DiscriminantFact.absolute = some 37 := rfl
example : JsonReusedMinimality.certificate.semistable.map SemistableFact.value = some true := rfl

/-- The command can construct a new Fact from a supplied Fact without a raw transcript. -/
theorem reused_prerequisite_discriminant : ReusedMinimality.curve.Δ.natAbs = 37 :=
  ((ReusedMinimality.certificate.discriminant.get (by rfl)).correct.1 37 rfl).2

/-- One shared minimality Fact supplies several construction routes. -/
theorem shared_minimality :
    WeierstrassCurve.IsGlobalMinimal (NumberField.RingOfIntegers ℚ)
      (Invariants37.curve.baseChange ℚ) :=
  minimality.correct

/-- The discriminant constructor proves its formula from a shared prerequisite. -/
theorem constructed_discriminant : Invariants37.curve.Δ.natAbs = 37 :=
  (((verifyDiscriminant minimality 37).toOption.get (by decide +kernel)).correct.1 37 rfl).2

/-- A second constructor reuses the identical prerequisite Fact. -/
theorem constructed_semistability :
    WeierstrassCurve.IsSemistable (NumberField.RingOfIntegers ℚ)
      (Invariants37.curve.baseChange ℚ) :=
  ((verifySemistable minimality true).toOption.get (by decide +kernel)).correct.mpr rfl

open Lean Elab Command in
run_cmd do
  for name in [``shared_minimality, ``constructed_discriminant, ``constructed_semistability,
      ``constructed_conductor, ``constructed_j_invariant, ``aggregate_j_invariant,
      ``reused_prerequisite_discriminant] do
    for axiomName in ← liftTermElabM (Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected constructor axiom in {name}: {axiomName}"

end FactConstructors
