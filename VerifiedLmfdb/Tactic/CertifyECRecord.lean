/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Verification.Support.CheckedElliptic
public import VerifiedLmfdb.Verification.MellinDerivative
public import VerifiedLmfdb.Verification.TorsionBoundFacts
public import VerifiedLmfdb.Verification.MordellWeilSaturation
public import VerifiedLmfdb.Tactic.CertifyECCommon
public import VerifiedLmfdb.Tactic.CertifyECArithmeticFacts
public import VerifiedLmfdb.Tactic.CertifyECAnalyticFacts
public import VerifiedLmfdb.Tactic.CertifyECBSD
public meta import VerifiedLmfdb.Tactic.FieldCatalogue
public meta import Lean

/-! Assemble the public certificate from the facts the command has already audited. -/

public meta section
namespace VerifiedLmfdb.CertifyEC
open Lean Elab Command Meta Parser.Term

private def invariantValue (base label : Name) : CommandElabM (TSyntax `term) := do
  let theoremName := base ++ label
  unless (← getEnv).contains theoremName do return ← `(none)
  let value := rootIdent (base ++ Name.mkSimple s!"claimed_{label}")
  let proof := rootIdent theoremName
  `(some ⟨$value, $proof⟩)

private def rationalFactsTerm (base : Name) :
    CommandElabM (Array (Name × TSyntax `term)) := do
  let integral ← invariantValue base `j_integral
  let abcQuality ← if (← getEnv).contains (base ++ `abc_quality) then
    `(some (Certification.abcQualityFactsOfCheck _
      $(rootIdent (base ++ `claimed_abc_quality))
      $(rootIdent (base ++ `abc_quality_valid))).facts)
  else `(none)
  pure #[(`jIntegral, integral), (`abcQuality, abcQuality)]

private def integralPointsTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let witnessName := base ++ `witness
  unless (← optionalInput witnessName `integralCoordinates).isSome do return ← `(none)
  let w := rootIdent witnessName
  let point := rootIdent (base ++ `point)
  let integral := rootIdent (base ++ `point_integral)
  `(some ⟨(($w).integralCoordinates.getD []).length, fun i => ⟨$point i, $integral i⟩⟩)

private def generatorFamilyTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let coords := rootIdent (base ++ `coordinates)
  let point := rootIdent (base ++ `point)
  let sound := rootIdent (base ++ `points_on_curve)
  `({ family := ⟨($coords).length, $point⟩
      coordinates := fun i => ($coords)[i]
      correct := fun i =>
        ⟨$sound (($coords)[i]).1 (($coords)[i]).2 (List.getElem_mem i.isLt), rfl⟩ })

private def infiniteOrderFactsTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let ixName := base ++ `infinite_order_indices
  unless (← getEnv).contains ixName do return ← `(none)
  let ix := rootIdent ixName
  let count ← liftTermElabM do
    let size ← Term.elabTerm (← `(($ix).length)) (some (mkConst ``Nat))
    let some n ← (evalNat (← whnf size)).run
      | throwError "Expected closed checked infinite-order indices"
    return n
  let mut facts := #[]
  for i in [:count] do
    let child := base ++ `infiniteOrder ++ Name.mkSimple s!"point{i}"
    let index := rootIdent (child ++ `index)
    let valid := rootIdent (child ++ `index_valid)
    let sound := rootIdent (child ++ `infinite_order)
    facts := facts.push (← `(⟨⟨$index, $valid⟩, $sound⟩))
  `(some [$facts,*])

private def independenceFactsTerm (base inputEquality : Name) :
    CommandElabM (TSyntax `term) := do
  unless (← getEnv).contains (base ++ inputEquality) do return ← `(none)
  let child := base ++ `algebraic
  let indices := rootIdent (child ++ `indices)
  let selected := rootIdent (child ++ `point_indices)
  let independent := rootIdent (child ++ `points_independent)
  `(some ⟨($indices).length, $selected, by
    first
    | exact $independent
    | let empty : IsEmpty (Fin ($indices).length) := ⟨fun i => Fin.elim0 i⟩
      exact linearIndependent_empty_type⟩)

private def rankLowerBoundTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let theoremName := base ++ `algebraic_rank_lower_bound
  unless (← getEnv).contains theoremName do return ← `(none)
  let indicesName := base ++ `algebraic.indices
  let count ← if (← getEnv).contains indicesName then
    `(($(rootIdent indicesName)).length)
  else `(1)
  let proof := rootIdent theoremName
  `(some ⟨$count, $proof⟩)

private def rankBoundsTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let proofName := base ++ `algebraic_rank_witness
  unless (← getEnv).contains proofName do return ← `(none)
  `(some $(rootIdent proofName))

private def exactRankTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let proofName := base ++ `algebraic_rank
  unless (← getEnv).contains proofName do return ← `(none)
  `(some ⟨$(rootIdent (base ++ `mordell_weil_rank)), $(rootIdent proofName)⟩)

private def regulatorFactsTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let name := base ++ `regulator_facts
  unless (← getEnv).contains name do return ← `(none)
  `(some $(rootIdent name))

private def torsionGeneratorOrderTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let child := base ++ `torsion_generators
  unless (← getEnv).contains (child ++ `exact_order) do return ← `(none)
  let order := rootIdent (child ++ `order)
  let positive := rootIdent (child ++ `order_positive)
  let exactOrder := rootIdent (child ++ `exact_order)
  `(some (fun i => ⟨⟨$order i, $positive i⟩, $exactOrder i⟩))

private def integralYFiberTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let completeName := base ++ `integral_y_fiber_complete
  unless (← getEnv).contains completeName do return ← `(none)
  let roots := rootIdent (base ++ `integral_fiber_roots)
  let seed := rootIdent (base ++ `integral_fiber_seed)
  let fiber := rootIdent (base ++ `integral_y_fiber)
  let complete := rootIdent completeName
  `(some ⟨($roots).length, $seed, $fiber, by
    intro i y
    simpa only [$seed:term, WeierstrassCurve.pointOfIntegralSolution_eq_some,
      WeierstrassCurve.Affine.Point.xCoord_some, Rat.num_intCast] using $complete i y⟩)

private def completeIntegralPointsTerm (base : Name) : CommandElabM (TSyntax `term) := do
  let name := base ++ `integral_point_certificate
  if (← getEnv).contains name then
    return ← `(some $(rootIdent name))
  `(none)

private def optionalFactTerm (base field : Name) : CommandElabM (TSyntax `term) := do
  let name ← catalogueFactName base field
  if (← getEnv).contains name then
    `(some $(rootIdent name))
  else
    `(none)

/-- Compose the finite saturation check with membership on the identical point family. -/
def certifyMordellWeilBasis (base : Name) (free : Option (TSyntax `term)) :
    CommandElabM (TSyntax `term) := do
  let attachment := base ++ `integral_proofs
  let proofs := if (← getEnv).contains attachment then some (rootIdent attachment) else none
  let some source ← attachedFact proofs `mordellWeilSaturation | do
    if let some generators := free then return ← `(some $generators)
    if (← optionalInput (base ++ `witness) `generatorCount).isSome then
      logInfo m!"Unverified {base} ngens: supply the generator coordinate list"
    `(none)
  let valid := base ++ `mordell_weil_saturation_valid
  checked valid (← `(($source).2.valid = true)) (← `(by decide +kernel))
  let curve := rootIdent (base ++ `curve)
  let basis ← `(($source).2.toFact $(rootIdent valid))
  let fact ← if let some submitted := free then do
    let checkedFamily ← `(($submitted : MwGeneratorsFact $curve))
    let matchesName := base ++ `mordell_weil_basis_coordinates_match
    checked matchesName
      (← `(List.ofFn ($checkedFamily).coordinates = List.ofFn ($source).1.coordinates))
      (← `(by first | rfl | decide +kernel))
    `(($checkedFamily).withBasis ($source).1 $(rootIdent matchesName) $basis)
  else do
    if let some count ← optionalInput (base ++ `witness) `generatorCount then
      checked (base ++ `generators.count_valid)
        (← `(($source).1.family.1 = $count)) (← `(by first | rfl | decide +kernel))
    `({ ($source).1 with basis := some $basis })
  let name := rootIdent (base ++ `mordell_weil_basis_fact)
  emit (← `(noncomputable def $name : MwGeneratorsFact $curve := $fact))
  auditAxioms name.getId
  `(some $name)

private def algebraicFactsTerm (base : Name) :
    CommandElabM (Array (Name × TSyntax `term)) := do
  let integral ← integralPointsTerm base
  let fibers ← integralYFiberTerm base
  let completeIntegralPoints ← completeIntegralPointsTerm base
  let integral ← `(IntegralPointsFact.ofChecked $integral $fibers $completeIntegralPoints)
  let freeBase := base ++ `generators
  let free ← if (← getEnv).contains (freeBase ++ `point) then
    some <$> generatorFamilyTerm freeBase
  else pure none
  let free ← certifyMordellWeilBasis base free
  let torsionBase := base ++ `torsion_generators
  let torsion ← if (← getEnv).contains (torsionBase ++ `point) then
    let family ← generatorFamilyTerm torsionBase
    let orders ← torsionGeneratorOrderTerm base
    `(some ⟨$family, $orders⟩)
  else `(none)
  let generators ← `(MordellWeilGeneratorsFact.ofChecked $free $torsion)
  let heights ← optionalFactTerm base `canonicalHeights
  let infinite ← infiniteOrderFactsTerm base
  let independent ← independenceFactsTerm base `independent_points_eq
  let independentGenerators ← independenceFactsTerm base `independent_generator_points_eq
  let lowerBound ← rankLowerBoundTerm base
  let rankBounds ← rankBoundsTerm base
  let exactRank ← exactRankTerm base
  let rank ← `(RankFact.ofChecked $exactRank $lowerBound $rankBounds)
  let regulator ← regulatorFactsTerm base
  pure #[(`integralPoints, integral), (`mwGenerators, generators),
    (`canonicalHeight, ← `(($heights).map CanonicalHeightFact.ofEvidence)),
    (`infiniteOrderPoints, infinite),
    (`independentPoints, independent),
    (`independentGeneratorPoints, independentGenerators),
    (`rank, rank), (`regulator, ← `(($regulator).map RegulatorFact.ofEvidence))]

private def torsionFactsTerm (base : Name) (curve : Ident) :
    CommandElabM (Array (Name × TSyntax `term)) := do
  let child := base ++ `torsion_generators
  let generation ← if (← getEnv).contains (child ++ `generates_torsion) then
    `(some ⟨$(rootIdent (child ++ `generates_torsion))⟩)
  else `(none)
  let presName := base ++ `torsion_presentation
  let presentation ← if (← getEnv).contains presName then
    `(some $(rootIdent presName))
  else `(none)
  let boundName := base ++ `torsion_bound
  let evidence := rootIdent (base ++ `claimed_torsion_bound)
  let checkedBound := rootIdent (base ++ `torsion_bound_value_valid)
  let consistent ← if (← getEnv).contains (base ++ `torsion_claim_consistent) then
    `(some ⟨$(rootIdent (base ++ `claimed_torsion)),
      $(rootIdent (base ++ `torsion_claim_consistent))⟩)
  else `(none)
  let divisor ← if (← getEnv).contains boundName then
    `(some ({ Certification.torsionDivisorFacts_of_check $curve $evidence
      $checkedBound with consistentClaim := $consistent }))
  else `(none)
  let exactName := base ++ `torsion
  let exactCardinality ← if (← getEnv).contains exactName then do
    let value ← liftTermElabM do
      let type ← inferType (mkConst exactName)
      let some (_, _, value) := type.eq? | throwError "Expected an exact torsion cardinality"
      pure value
    let n ← literalSyntax value
    `(some ⟨$n, $(rootIdent exactName)⟩)
  else `(none)
  let primeSupport ← if (← getEnv).contains (base ++ `torsion_primes_exact) then
    `(some ⟨$(rootIdent (base ++ `torsion_primes)),
      $(rootIdent (base ++ `torsion_primes_nodup)),
      $(rootIdent (base ++ `torsion_primes_exact))⟩)
  else `(none)
  pure #[(`torsionGeneration, generation),
    (`torsionSubgroup, ← `(($presentation).map TorsionSubgroupFact.ofEvidence)),
    (`torsionDivisor, divisor),
    (`torsionOrder, exactCardinality),
    (`torsionPrimes, ← `(($primeSupport).map TorsionPrimeSupportFact.ofEvidence))]

private def geometryFactsTerm (base : Name) : CommandElabM (Array (Name × TSyntax `term)) := do
  let modular ← optionalFactTerm base `modularDegree
  let period ← optionalFactTerm base `area
  pure #[(`modularParametrization, ← `(($modular).map CertifiedModularParametrization.evidence)),
    (`modularDegree, ← `(($modular).bind CertifiedModularParametrization.degreeFact)),
    (`maninConstant, ← `(($modular).bind CertifiedModularParametrization.maninConstantFact)),
    (`optimal, ← `(($modular).bind CertifiedModularParametrization.optimalFact)),
    (`area, ← `(($period).bind PeriodGeometryFacts.areaFact)),
    (`faltingsHeight, ← `(($period).bind PeriodGeometryFacts.heightFact)),
    (`faltingsRatio, ← `((($period).bind PeriodGeometryFacts.ratio).map
      FaltingsAreaRatioFact.ofEvidence))]

private def galoisFactsTerm (base : Name) :
    CommandElabM (Array (Name × TSyntax `term) × Bool) := do
  let env ← getEnv
  let mut fields := #[]
  let mut noncomputableFact := false
  for (slot, constructor, first, second) in
      #[(`galoisRepAdelicImage, ``GaloisRepAdelicImageFact.ofChecked,
          `adelicGenerators, `adelicImage),
        (`galoisRepElladicImage, ``GaloisRepElladicImageFact.ofChecked,
          `padicImage, `padicImages)] do
    let left ← optionalFactTerm base first
    let right ← optionalFactTerm base second
    let firstDecl ← catalogueFactName base first
    let secondDecl ← catalogueFactName base second
    if env.contains firstDecl || env.contains secondDecl then
      let term ← `(letI := Classical.decEq (AlgebraicClosure ℚ)
        $(rootIdent constructor) $left $right)
      fields := fields.push (slot, term)
      noncomputableFact := true
    else
      fields := fields.push (slot, ← `(none))
  let row ← optionalFactTerm base `modPrimeImage
  let listing ← optionalFactTerm base `modPrimeImages
  let modTwo ← optionalFactTerm base `modTwoImage
  let rowDecl ← catalogueFactName base `modPrimeImage
  let listDecl ← catalogueFactName base `modPrimeImages
  let modTwoDecl ← catalogueFactName base `modTwoImage
  if env.contains rowDecl || env.contains listDecl || env.contains modTwoDecl then
    fields := fields.push (`galoisRepModellImage, ← `(GaloisRepModellImageFact.ofChecked
      $row $listing $modTwo))
    noncomputableFact := noncomputableFact || env.contains rowDecl || env.contains listDecl
  else
    fields := fields.push (`galoisRepModellImage, ← `(none))
  pure (fields, noncomputableFact)

private def nativeConstructor (slot : Name) : Option Name :=
  (#[(`complexMultiplication, ``ComplexMultiplicationFact.ofEvidence),
    (`intrinsicTorsion, ``IntrinsicTorsionOrderFact.ofEvidence),
    (`cremonaCatalogue, ``CremonaLabelFact.ofEvidence),
    (`serreInvariants, ``SerreInvariantsFact.ofEvidence),
    (`modifiedSzpiroRatio, ``SzpiroRatioFact.ofEvidence),
    (`minimumQuadraticTwist, ``MinimalTwistFact.ofEvidence),
    (`modulusImages, ``ModulusImagesFact.ofEvidence),
    (`iwasawa, ``IwasawaInvariantsFact.ofEvidence),
    (`faltingsIndex, ``FaltingsHeightIndexFact.ofEvidence)] : Array (Name × Name)).findSome?
    fun (field, ctor) => if slot == field then some ctor else none

-- The specialized assemblers construct indexed records from several
-- declarations. Direct optional slots reuse one checked record per projection.
private def directFacts (specialized : Array Name) :
    CommandElabM (Array (Name × Name)) := do
  let paths := FieldCatalogue.columns.flatMap (·.paths) ++ FieldCatalogue.extensions
  let mut facts : NameMap Name := {}
  let mut slots := #[]
  for path in paths do
    if let (some (.str owner field), some fact) := (path.output.head?, path.fact) then
      let slot := Name.mkSimple field
      if owner == ``EllipticCertificate && !specialized.contains slot then
        if let some old := facts.find? slot then
          unless old == fact do
            throwError "Conflicting certificate facts {old} and {fact} for {slot}"
        else
          facts := facts.insert slot fact
          slots := slots.push (slot, fact)
  return slots

private def certifyMellinMoment (base : Name) (curve : Ident)
    (facts : Array (Name × TSyntax `term)) : CommandElabM Unit := do
  let some input ← optionalInput (base ++ `witness) `mellinMoment | return
  let lookup (field : Name) := (facts.find? (fun pair => pair.1 == field)).map Prod.snd
  let some conductor := lookup `conductor | return
  let some rootNumber := lookup `rootNumber | return
  let some coefficients := lookup `dirichletCoefficients | return
  let prerequisites ← `(do
    let conductor ← ($conductor : Option (ConductorFact $curve))
    let rootNumber ← ($rootNumber : Option (RootNumberFact $curve))
    let coefficients ← ($coefficients : Option (DirichletCoefficientsFact $curve))
    pure (conductor, rootNumber, coefficients))
  unless ← hasOptionalProof prerequisites `mellin_moment do
    logInfo m!"Unverified {base} Mellin moment: supply checked level, sign, and coefficients"
    return
  let candidate := rootIdent (base ++ `mellin_moment_candidate)
  emit (← `(def $candidate : Option (Σ order : ℕ, MellinMomentFact $curve order) := do
    let (conductor, rootNumber, coefficients) ← ($prerequisites)
    let data : ℕ × MellinMomentWitness := $input
    let (order, witness) := data
    let fact ← (verifyMellinDerivative order conductor rootNumber coefficients witness).toOption
    pure ⟨order, fact⟩))
  let valid := base ++ `mellin_moment_valid
  checked valid (← `(($candidate).isSome = true)) (← `(by decide +kernel))
  let name := rootIdent (← catalogueFactName base `mellinMoment)
  emit (← `(def $name := ($candidate).get $(rootIdent valid)))
  auditAxioms name.getId

/-- Emit the indexed public certificate with a standard-axiom dependency audit. -/
def certifyRecord (base : Name) : CommandElabM Unit := do
  let curve := rootIdent (base ++ `curve)
  let nonsingular := rootIdent (base ++ `nonsingular)
  let eqName := base ++ `checked_facts
  let equationFacts ← if (← getEnv).contains eqName then
    `($(rootIdent eqName))
  else `({})
  let rational ← rationalFactsTerm base
  let algebraic ← algebraicFactsTerm base
  let arithmetic ← arithmeticFactsTerm base curve
  certifyMellinMoment base curve arithmetic
  let analytic ← analyticFactsTerm base curve
  let torsion ← torsionFactsTerm base curve
  let period ← optionalFactTerm base `realPeriod
  let tamagawa ← optionalFactTerm base `tamagawaProduct
  certifyAnalyticSha base curve (analytic ++ torsion ++ algebraic ++
    #[(`realPeriod, period), (`tamagawaProduct, tamagawa)])
  let geometry ← geometryFactsTerm base
  let (galois, noncomputableGalois) ← galoisFactsTerm base
  let name := base ++ `certificate
  let certificate := rootIdent name
  let edgeName := base ++ `degree_two_isogeny
  let isogeny ← if (← getEnv).contains edgeName then
    `(some ⟨$(rootIdent (base ++ `isogeny_target)), $(rootIdent edgeName)⟩)
  else `(none)
  let className := base ++ `isogeny_class
  let isogenyClass ← if (← getEnv).contains className then
    `(some ⟨$(rootIdent className), ($(rootIdent (base ++ `isogeny_class_evidence))).ordering⟩)
  else `(none)
  let isogenyClass ← `(show Option (Σ facts : IsogenyClassFacts $curve,
    Option (IsogenyClassOrdering facts.representatives)) from $isogenyClass)
  let classFact ← `(($isogenyClass).map (fun entry => IsogenyClassFact.ofEvidence entry.1 entry.2))
  let classDegree ← `(($isogenyClass).map (fun entry => IsogenyClassDegreeFact.ofClass entry.1))
  let isogenyMatrix ←
    `(($isogenyClass).map (fun entry => IsogenyMatrixFact.ofClass entry.1 entry.2))
  let growthField ← optionalFactTerm base `torsionGrowthField
  let growthGroup ← optionalFactTerm base `torsionGrowthFactors
  let growth ← `(TorsionGrowthFact.ofChecked $growthField $growthGroup)
  let catalogueName := base ++ `lmfdb_catalogue
  let catalogue ← if (← getEnv).contains catalogueName then
    `(LmfdbLabelFact.ofChecked $(rootIdent catalogueName))
  else `(none)
  let env ← getEnv
  let minimality := rootIdent (base ++ `global_minimality_fact)
  let absolute ← if env.contains (base ++ `minimal_discriminant_abs) then
    some <$> `(DiscriminantFact.ofMinimality $minimality
      $(rootIdent (base ++ `claimed_minimal_discriminant_abs))
      $(rootIdent (base ++ `abs_discriminant_value_valid)))
  else pure none
  let discriminant ← if env.contains (base ++ `discriminant_sign) then
    let value := rootIdent (base ++ `claimed_discriminant_sign)
    let sign := rootIdent (base ++ `discriminant_sign)
    match absolute with
    | some fact => `(some (DiscriminantFact.withSign $fact $value $sign))
    | none => `(some (DiscriminantFact.ofSign $value $sign))
  else
    match absolute with
    | some fact => `(some $fact)
    | none => `(none)
  let semistable ← if env.contains (base ++ `semistable) then
    `(some (SemistableFact.ofMinimality $minimality $(rootIdent (base ++ `claimed_semistable))
      $(rootIdent (base ++ `semistable_value_valid))))
  else `(none)
  let specialized : Array (Name × TSyntax `term) := #[
    (`nonsingular, ← `($nonsingular)), (`equationFacts, equationFacts),
    (`discriminant, discriminant), (`semistable, semistable),
    (`isogeny, isogeny), (`isogenyClass, classFact), (`isogenyClassDegree, classDegree),
    (`isogenyMatrix, isogenyMatrix), (`torsionGrowth, growth), (`lmfdbCatalogue, catalogue)]
    ++ rational ++ algebraic ++ arithmetic ++ analytic ++ torsion ++ geometry ++ galois
  let mut fields ← specialized.mapM fun (slot, value) =>
    `(structInstField| $(mkIdent slot):ident := $value)
  let degreeDecl ← catalogueFactName base `modularDegree
  let periodDecl ← catalogueFactName base `area
  let growthFieldDecl ← catalogueFactName base `torsionGrowthField
  let growthGroupDecl ← catalogueFactName base `torsionGrowthFactors
  let mut needsNoncomputable := noncomputableGalois || env.contains edgeName ||
    env.contains className || env.contains (base ++ `mordell_weil_basis_fact) ||
    (env.contains growthFieldDecl && isNoncomputable env growthFieldDecl) ||
    (env.contains growthGroupDecl && isNoncomputable env growthGroupDecl) ||
    (env.contains degreeDecl && isNoncomputable env degreeDecl) ||
    (env.contains periodDecl && isNoncomputable env periodDecl)
  for (slot, fact) in ← directFacts (specialized.map Prod.fst) do
    let decl := base ++ fact
    if env.contains decl then
      let checked := rootIdent decl
      let fact ← if slot == `nonmaxPrimes then
        let radical ← invariantValue base `nonmax_rad
        `(MaximalElladicGaloisRepFact.ofEvidence $checked $radical)
      else if let some constructor := nativeConstructor slot then
        `($(rootIdent constructor) $checked)
      else `($checked)
      fields := fields.push (← `(structInstField| $(mkIdent slot):ident := some $fact))
      -- The checked modulus labels use the classical equality instance of the algebraic closure.
      needsNoncomputable := needsNoncomputable || slot == `modulusImages || isNoncomputable env decl
  let record ← `({ $fields:structInstField,* })
  if needsNoncomputable then
    emit (← `(noncomputable def $certificate : EllipticCertificate $curve := $record))
  else
    emit (← `(def $certificate : EllipticCertificate $curve := $record))
  auditAxioms name

end VerifiedLmfdb.CertifyEC
