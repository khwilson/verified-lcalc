import Lake
open Lake DSL

package «verified-lmfdb»

require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
require TauCeti from git "https://github.com/TauCetiProject/TauCeti" @
  "e0e414ce57522ba17560057ad0d7f2edab91bf0c"

lean_lib VerifiedLmfdb

-- Keep the matrix inputs in sync with lakefile.toml.
input_file witness_tests_fixtures_lmfdb_112_a2 where
  path := "tests/fixtures/lmfdb/112.a2.json"
  text := true

input_file witness_tests_fixtures_lmfdb_179_a1 where
  path := "tests/fixtures/lmfdb/179.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_197_a1 where
  path := "tests/fixtures/lmfdb/197.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_214_a1 where
  path := "tests/fixtures/lmfdb/214.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_243_a1 where
  path := "tests/fixtures/lmfdb/243.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_254_a1 where
  path := "tests/fixtures/lmfdb/254.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_275_a1 where
  path := "tests/fixtures/lmfdb/275.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_286_f1 where
  path := "tests/fixtures/lmfdb/286.f1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_288_a1 where
  path := "tests/fixtures/lmfdb/288.a1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_291_d1 where
  path := "tests/fixtures/lmfdb/291.d1.json"
  text := true

input_file witness_tests_fixtures_lmfdb_107200_dh1_tamagawa where
  path := "tests/fixtures/lmfdb/107200.dh1-tamagawa.json"
  text := true

input_file witness_tests_fixtures_lmfdb_37_a1_trace_hash where
  path := "tests/fixtures/lmfdb/37.a1-trace-hash-source.json"
  text := true

input_file witness_real_period_11_a2 where
  path := "tests/fixtures/lmfdb/11.a2-real-period.json"
  text := true

input_file witness_real_period_17_a2 where
  path := "tests/fixtures/lmfdb/17.a2-real-period.json"
  text := true

input_file witness_real_period_37_a1 where
  path := "tests/fixtures/lmfdb/37.a1-real-period.json"
  text := true

input_file torsionFixture120b4 where
  path := "tests/fixtures/torsion/120.b4.json"
  text := true

input_file witnessModTwo40_a2 where
  path := "tests/fixtures/lmfdb/40.a2-mod-two-image.json"
  text := true

input_file witnessModTwo1040_c2 where
  path := "tests/fixtures/lmfdb/1040.c2-mod-two-image.json"
  text := true

input_file witnessModTwo648_a1 where
  path := "tests/fixtures/lmfdb/648.a1-mod-two-image.json"
  text := true

input_file witnessModTwo11_a2 where
  path := "tests/fixtures/lmfdb/11.a2-mod-two-image.json"
  text := true

input_file witnessModTwo11_a2_divisors where
  path := "tests/fixtures/lmfdb/11.a2-divisors-mod-two-image.json"
  text := true

input_file witness_analytic_sha_17_a4 where
  path := "tests/fixtures/lmfdb/17.a4-analytic-sha.json"
  text := true

input_file witnessMellin389a1 where
  path := "tests/fixtures/lmfdb/389.a1-mellin.json"
  text := true

input_file witnessMellin37a1 where
  path := "tests/fixtures/lmfdb/37.a1-mellin.json"
  text := true

lean_lib VerifiedLmfdbTests where
  srcDir := "tests"
  needs := #[
    `@/witness_tests_fixtures_lmfdb_112_a2,
    `@/witness_tests_fixtures_lmfdb_179_a1,
    `@/witness_tests_fixtures_lmfdb_197_a1,
    `@/witness_tests_fixtures_lmfdb_214_a1,
    `@/witness_tests_fixtures_lmfdb_243_a1,
    `@/witness_tests_fixtures_lmfdb_254_a1,
    `@/witness_tests_fixtures_lmfdb_275_a1,
    `@/witness_tests_fixtures_lmfdb_286_f1,
    `@/witness_tests_fixtures_lmfdb_288_a1,
    `@/witness_tests_fixtures_lmfdb_291_d1,
    `@/witness_tests_fixtures_lmfdb_107200_dh1_tamagawa,
    `@/witness_tests_fixtures_lmfdb_37_a1_trace_hash,
    `@/witnessModTwo40_a2,
    `@/witnessModTwo1040_c2,
    `@/witnessModTwo648_a1,
    `@/witnessModTwo11_a2,
    `@/witnessModTwo11_a2_divisors,
    `@/witness_real_period_11_a2,
    `@/witness_real_period_17_a2,
    `@/witness_real_period_37_a1,
    `@/witness_analytic_sha_17_a4,
    `@/torsionFixture120b4,
    `@/witnessMellin389a1,
    `@/witnessMellin37a1]

input_file witness_data_witnesses_11a1 where
  path := "data/witnesses/11a1.json"
  text := true

input_file witness_data_witnesses_37a1 where
  path := "data/witnesses/37a1.json"
  text := true

input_file witness_data_witnesses_112a2 where
  path := "data/witnesses/112a2.json"
  text := true

input_file witness_data_curve_data_11a1 where
  path := "data/curve-data/11a1.json"
  text := true

input_file witness_data_curve_data_37a1 where
  path := "data/curve-data/37a1.json"
  text := true

@[default_target]
lean_lib CertifiedCurves where
  srcDir := "examples/certify_ec"
  needs := #[
    `@/witness_data_witnesses_11a1,
    `@/witness_data_witnesses_37a1,
    `@/witness_data_witnesses_112a2,
    `@/witness_data_curve_data_11a1,
    `@/witness_data_curve_data_37a1]

input_file witness_tests_fixtures_lmfdb_49_a4_tamagawa where
  path := "tests/fixtures/lmfdb/49.a4-tamagawa.json"
  text := true

/--
Regression tests in the Mathlib style: a test passes when its module compiles, and
expected messages such as `#print axioms` output are pinned with `#guard_msgs`.
`lake -f lakefile.certificates.lean test` builds this library, so Lake reruns a
test only when its source, its imports or a `needs` input changes. The `needs`
list covers every file these tests read while elaborating.

`verified-lmfdb lean check` still replays `tests/VerifiedLmfdbTests/Fixtures/Cubic.lean`
(a deliberate fresh source check of a compiled fixture) and
`tests/consumers/WitnessLayout.lean` (it lists a source directory, which Lake cannot
track) in fresh processes.
-/
@[test_driver]
lean_lib RegressionTests where
  srcDir := "tests"
  globs := #[
    .one `CertifyEC,
    .one `CertifyECData,
    .one `CertifyECInvariants,
    .one `CertifyECJson,
    .one `CertifyECPoints,
    .one `CertifyECSerialization,
    .one `CurveHypotheses,
    .one `CyclicTorsionStructure,
    .one `FinitePointCount,
    .one `GlobalMinimality,
    .one `IntervalMultiplication,
    .one `MathlibReuse,
    .one `OddPointCount,
    .one `OrderCheckGenerality,
    .one `TwoFactorTorsion,
    .one `UpstreamCandidates,
    .one `audits.Audit,
    .one `audits.AuditArithmetic,
    .one `audits.AuditAssumptions,
    .one `audits.AuditDerivative,
    .one `audits.AuditExtended,
    .one `audits.AuditGeneralModularity,
    .one `audits.AuditIntegration,
    .one `audits.AuditIntervalComponents,
    .one `audits.AuditLowRankBSD,
    .one `audits.AuditTame,
    .one `audits.AuditWild,
    .one `consumers.Additive,
    .one `consumers.AdelicInfrastructure,
    .one `consumers.BSDFields,
    .one `consumers.CanonicalHeight,
    .one `consumers.CatalogueAnalyticRank,
    .one `consumers.CertificateCompatibility,
    .one `consumers.CertificateContracts,
    .one `consumers.CertificateSourceBoundary,
    .one `consumers.CertificateProofCompanions,
    .one `consumers.CertifiedECConsumer,
    .one `consumers.CertifiedECDataConsumer,
    .one `consumers.CertifiedECInvariantsConsumer,
    .one `consumers.CertifiedECPointsConsumer,
    .one `consumers.CompleteIntegralPoints,
    .one `consumers.CremonaLabels,
    .one `consumers.Cubic,
    .one `consumers.CurveWitnessCompatibility,
    .one `consumers.DegreeTwoIsogeny,
    .one `consumers.ExtensionData,
    .one `consumers.FieldCatalogue,
    .one `consumers.FixtureFieldCoverage,
    .one `consumers.GaloisImage,
    .one `consumers.Geometry,
    .one `consumers.IntrinsicTorsionFaltingsIndex,
    .one `consumers.IsogenyClass,
    .one `consumers.Iwasawa,
    .one `consumers.LmfdbCatalogue,
    .one `consumers.LowRankBSD,
    .one `consumers.LowRankFullBSD,
    .one `consumers.LowRankBSDDefaultAbsent,
    .one `consumers.MellinMoments,
    .one `consumers.ModularParametrization,
    .one `consumers.ModTwoImage,
    .one `consumers.MordellWeilRank,
    .one `consumers.MordellWeilSaturation,
    .one `consumers.TamagawaTerminal,
    .one `consumers.NumericalPrimitives,
    .one `consumers.PeriodGeometry,
    .one `consumers.OneRootRealPeriod,
    .one `consumers.ThreeRootRealPeriod,
    .one `consumers.RawCertificateData,
    .one `consumers.Regulator,
    .one `consumers.RawWitnessImports,
    .one `consumers.SecondMellinDerivative,
    .one `consumers.SerreInvariants,
    .one `consumers.SpecialLValue,
    .one `consumers.SpecialValueContract,
    .one `consumers.StoredPadicRegulator,
    .one `consumers.TorsionBound,
    .one `consumers.TorsionBoundCompatibility,
    .one `consumers.TorsionFacts,
    .one `consumers.TwoFactorTorsion,
    .one `consumers.VerificationSupportHelpers,
    .one `consumers.Wild]
  needs := #[
    `@/witness_data_witnesses_11a1,
    `@/witness_data_witnesses_37a1,
    `@/witness_data_curve_data_37a1,
    `@/witness_tests_fixtures_lmfdb_49_a4_tamagawa,
    `@/witness_tests_fixtures_lmfdb_107200_dh1_tamagawa]
