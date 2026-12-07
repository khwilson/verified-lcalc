# LMFDB fields and their Lean witnesses

Start with [`EllipticWitness`](EllipticWitness.lean) for input to `certify_ec` and [`EllipticCertificate`](EllipticCertificate.lean) for the checked output, `Name.certificate`. The tables identify each field’s Lean structure and say what evidence it holds. For `ainvs`, the equation itself is the input that indexes the certificate.

The index covers **85 distinct column names** across **101 table-qualified columns** in the eight EC/ℚ tables, excluding the database row identifier `id`. Each name appears once. The table column omits the `ec_` prefix. [LMFDB schema for 37.a1](https://www.lmfdb.org/EllipticCurve/Q/data/37.a1)

All 85 names have a Lean record. **Checked** means `certify_ec` can populate the indicated evidence in the stated cases. **Structure** means a record specifies a proof obligation for a future constructor. **Report** records supplied data and may enforce local conditions such as primality. **Metadata** records catalogue provenance. **Mixed** gives the status for each table or case in the row. Command coverage is **85 of 85 distinct names** and **101 of 101 table-qualified columns** in the stated cases. The extension torsion check requires a supplied full invariant-factor proof. [Certification guide](../../../docs/LMFDB_INVARIANTS.md) · [EC/ℚ roadmap](../../../docs/roadmaps/LMFDB_Q_CERTIFICATION.md)

The witness modules hold structures with documented data and proof fields,
and data-only inductives with documented constructors. Companion modules
hold helper functions, computations and theorem proofs.

The first knowl migration group is defined in [`Facts.lean`](../Facts.lean), with
constructors in [`KnowlFacts.lean`](../../Verification/KnowlFacts.lean). Its output paths are
`certificate.discriminant`, `semistable`, `squarefreeDiscriminant`,
`potentialGoodReduction`, `primeCoefficients` and `dirichletCoefficients`.
Each optional Fact holds its data and a single `correct` proof.
`certificate.minimalWeierstrassEquation` exports the shared global-minimality Fact.
Raw input stores the curve and its transcript once; verification constructs and
reuses this prerequisite before checking the requested values. The original
aggregate fields remain transitional views of the same command-checked records.
The command still accepts the existing JSON keys and raw Lean input fields.

## How a field reaches the certificate

To trace a database column in Lean, start with its table and column name in the
[field catalogue](../../Tactic/FieldCatalogue.lean). For example, `ec_curvedata.degree`
asks for the minimum degree of a modular parametrization, while
`ec_torsion_growth.degree` asks for the degree of the supplied number field.
Each entry identifies the input and the corresponding certificate evidence.

JSON decoding or a Lean term supplies an `EllipticWitness`. An optional
`with_proofs` attachment supplies the mathematical evidence in
[`IntegralCurveProofs`](EllipticCertificate.lean). The shared `certify_ec`
dispatch checks the requested fields and assembles an `EllipticCertificate`.
Import the certificate's module to reuse its data and proofs through
`Name.certificate`.

For example, in the [179.a1 JSON fixture](../../../tests/fixtures/lmfdb/179.a1.json)
the row at prime 179 has `"tamagawa_number": 1`. It is decoded by
[`CurveDataJson.localReductionClaim`](../../Tactic/CurveDataJson.lean) into a
[`LocalReductionClaim`](InputData.lean), the same row a Lean caller can
build. The row goes in `EllipticWitness.localInvariants`.
[`LocalReductionClaim.checkTamagawa` and `tamagawa_correct`](../../Verification/StoredInvariants.lean)
check it and prove the supported equality. [`checkedTamagawaFacts`](../../Verification/Support/Arithmetic.lean)
keeps the checked rows as
`Name.certificate.localTamagawaRows` with individually checked rows. The terminal Tate
route additionally verifies a rational change, prime-integral coefficients, and the residue
polynomial evidence for every supplied Kodaira family. With a checked bad-prime roster,
`Name.certificate.tamagawaNumbers` exposes the complete canonical Kodaira and Tamagawa claims.
Use `Name.certificate.checkedTamagawaRows` for the intrinsic factors from either route.
Each [`LocalTamagawaFact.correct`](../Facts.lean) proves equality
with TauCeti's `tamagawaNumberAt` at that row's prime. The tame type III
route also takes the optional `LocalReductionClaim.tamagawaTypeIIIShift`.
JSON spells it `tamagawa_type_iii` with exact integer `r`, `s`, and `t`.
The producer proposes the change and the checker tests the submitted coordinates.
The tame type IV route takes `LocalReductionClaim.tamagawaTypeIVEvidence` as
`tamagawa_type_iv`: exact integer `r`, `s`, and `t`, plus exactly one of
`residue_root` or `nonsplit_euler_power`. The checker validates the submitted
unit-scale change and evidence against the derived terminal quadratic; it does
not search for a change or a residue. A root proves factor three, while a
verified nonsplit Euler value at an odd prime proves factor one.
The tame type II route uses `LocalReductionClaim.tamagawaTypeIIShift`, encoded
as `tamagawa_type_ii` with exact integer `r`, `s`, and `t`. The checker applies
that supplied scale-one change and checks the exact five terminal conditions;
TauCeti's type II local-index formula then gives factor one without residue
evidence or a verifier search. The 107200.dh1 regression projects a pinned
John Cremona ecdata source row; it is not an LMFDB HTTP capture.
[Imported 179.a1 consumer](../../../tests/consumers/LmfdbCI.lean).

The certificate-level `LocalReductionClaim.TamagawaSpec`, `KodairaSpec`
and `RootNumberSpec` live beside their checkers and soundness proofs.
Direct callers of the former `VerifiedLmfdb.Certificate.LocalInvariantSpecs`
module can import `VerifiedLmfdb.Verification.StoredInvariants`.

## Curve data (`ec_curvedata`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `Ciso` | `curvedata` | Checked | [`CremonaSingletonFacts.isoLabel`](../Facts.lean). The conductor and suffix `a` with a complete singleton conductor roster. |
| `Clabel` | `curvedata` | Checked | [`CremonaSingletonFacts.curveLabel`](../Facts.lean). The conductor and suffix `a1` with both complete singleton orderings. |
| `Cnumber` | `curvedata` | Checked | [`CremonaSingletonFacts.number`](../Facts.lean). One with a complete singleton rational isogeny class. |
| `abc_quality` | `curvedata` | Checked | [`AbcQualityFacts.within_error`](../Facts.lean). The reported rational and its error enclose the curve’s abc quality, using a checked factorization with j distinct from 0 and 1728. |
| `absD` | `curvedata` | Checked | [`DiscriminantFact.correct`](../Facts.lean). Absolute discriminant of a model proved globally minimal. |
| `adelic_genus` | `curvedata` | Checked with evidence | [`EllipticWitness.adelicGenus`](EllipticWitness.lean) and [`AdelicGenusFact`](FinitePrimes.lean). Genus of the compactified effective modular quotient. |
| `adelic_index` | `curvedata` | Checked with evidence | [`EllipticWitness.adelicIndex`](EllipticWitness.lean) and [`AdelicImageFact`](FinitePrimes.lean). Index in the full integral adelic general linear group. |
| `adelic_level` | `curvedata` | Checked with evidence | [`EllipticWitness.adelicLevel`](EllipticWitness.lean) and [`AdelicImageFact`](FinitePrimes.lean). Least positive modulus with full congruence-kernel containment. |
| `ainvs` | `curvedata` | Checked | [`EllipticWitness.equation`](EllipticWitness.lean) supplies the five coefficients as a Mathlib Weierstrass curve over ℤ. [`EllipticCertificate.nonsingular`](EllipticCertificate.lean) proves its discriminant is nonzero. All checked fields are indexed by that equation. |
| `analytic_rank` | `curvedata` | Checked | [`ConditionalAnalyticRank.correct`](../Facts.lean), stored in [`EllipticCertificate.analyticRank`](EllipticCertificate.lean). The catalogue value is compared with the order at 1 for each arithmetic modular realization. The curve evaluators currently certify orders 0 and 1 with full evidence. |
| `bad_primes` | `curvedata` | Checked | [`EllipticCertificate.badReduction`](EllipticCertificate.lean). Complete, duplicate-free list of bad-reduction primes of the globally minimal model. |
| `class_deg` | `curvedata`, `classdata` | Checked | [`IsogenyClassFacts.classDegree`](../Facts.lean). Maximum of the complete matrix of minimum isogeny degrees. Requires a proved complete class model. |
| `class_size` | `curvedata`, `classdata` | Checked | [`IsogenyClassData.classSize`](Algebraic.lean). Number of distinct rational isomorphism classes, with exhaustive representatives supplied through `with_proofs`. |
| `cm` | `curvedata` | Checked | [`ComplexMultiplicationFacts.endomorphismRing`](../Facts.lean). The zero code identifies the geometric endomorphism ring with ℤ. A negative code identifies the quadratic order of that discriminant. Requires a geometric ring proof in `with_proofs`. Available at `certificate.complexMultiplication`. |
| `conductor` | `curvedata`, `classdata`, `mwbsd`, `localdata`, `galrep` | Checked | [`ConductorFact.correct`](../Facts.lean). With verified minimality and local data, the value equals the level of each arithmetic modular realization of this curve. This statement concerns the curve supplied to the certifier. |
| `degree` | `curvedata`, `torsion_growth` | Checked | [`CertifiedModularParametrization.degree`](Algebraic.lean) checks the minimum rational modular-map degree in `curvedata`. [`TorsionGrowthFieldFact.degree_eq`](../Support/ExtensionData.lean) checks the absolute degree of the extension in `torsion_growth`. |
| `elladic_images` | `curvedata` | Checked with evidence | [`EllipticWitness.padicImages`](EllipticWitness.lean) and [`PadicImageListFact`](../Facts.lean). Exact listed images with optional non-CM exceptional-prime coverage. |
| `faltings_height` | `curvedata` | Checked | [`PeriodGeometryFacts.height`](Algebraic.lean). Enclosure of `−log(area)/2` on the globally minimal input. |
| `faltings_index` | `curvedata` | Checked | [`FaltingsIndexFact.mem_predecessors`](../Facts.lean). Counts the exact predecessors in the proved complete isogeny class, with ties ordered by native LMFDB number. |
| `faltings_ratio` | `curvedata` | Checked | [`PeriodGeometryFacts.ratio`](Algebraic.lean). Exact maximum-to-input area ratio for globally minimal representatives of a proved complete rational isogeny class. |
| `intrinsic_torsion` | `curvedata` | Checked | [`IntrinsicTorsionFact.torsion_card`](../Facts.lean). When rational torsion is proved trivial, every subgroup, including the radical of the rational torsion pairing, has order one. |
| `iso_nlabel` | `curvedata` | Checked | [`LmfdbCatalogueFacts.classIndex`](../Facts.lean). Zero-based index with a complete ordered conductor roster. |
| `isogeny_degrees` | `curvedata` | Checked | [`IsogenyClassFacts.isogenyDegrees`](../Facts.lean). Distinct minimum degrees from the input curve, using its row in the proved complete class. |
| `jinv` | `curvedata` | Checked | [`JInvariantFact.correct`](../Facts.lean). Exact equality with the j-invariant after base change to ℚ. |
| `lmfdb_iso` | `curvedata`, `classdata`, `padic` | Checked | [`LmfdbCatalogueFacts.isoLabel`](../Facts.lean). Class label derived from the actual conductor and ordered roster. Stored p-adic rows use [`StoredPadicRegulatorFact.classLabel_eq`](../Facts.lean) with the independently proved class and reduced model. |
| `lmfdb_label` | `curvedata`, `mwbsd`, `iwasawa`, `torsion_growth`, `localdata`, `galrep` | Checked | [`LmfdbCatalogueFacts.curveLabel`](../Facts.lean). Curve label derived from both mathematical orderings. Stored p-adic rows use [`StoredPadicRegulatorFact.classLabel_eq`](../Facts.lean) with the independently proved class and reduced model. |
| `lmfdb_number` | `curvedata` | Checked | [`LmfdbCatalogueFacts.number`](../Facts.lean). One-based position of the reduced minimal equation within its isogeny class. |
| `manin_constant` | `curvedata` | Checked | [`CertifiedModularParametrization.maninConstant`](Algebraic.lean). Positive pullback scaling of the normalized Néron differential along a proved minimal modular parametrization. |
| `min_quad_twist_ainvs` | `curvedata` | Checked | [`MinimumQuadraticTwistFacts.equation`](Algebraic.lean). Requires a globally minimal integral model, a rational change of variables and minimum algorithmic conductor among quadratic twists. Available at `certificate.minimumQuadraticTwist.minimum`. Its optional `uniqueMinimum` evidence proves uniqueness in the ordinary non-CM case. Producer tie-breaking remains open. |
| `min_quad_twist_disc` | `curvedata` | Checked | [`MinimumQuadraticTwistFacts.discriminant`](Algebraic.lean). Fundamental discriminant of the same minimum-conductor twist, at `certificate.minimumQuadraticTwist.minimum.discriminant`. Producer tie-breaking remains open. |
| `modell_images` | `curvedata` | Checked with evidence | [`EllipticWitness.modPrimeImages`](EllipticWitness.lean) and [`ModPrimeImageListFact`](../Facts.lean). Verifies each listed residual conjugacy class, with optional exhaustive non-CM residual support. |
| `modm_images` | `curvedata` | Checked with evidence | [`EllipticWitness.modulusImages`](EllipticWitness.lean) and [`ModulusImageListFact`](../Facts.lean). Verified ordered sublist of the reported finite images, with optional evidence for every submitted entry. |
| `nonmax_primes` | `curvedata` | Checked | [`EllipticWitness.nonmaxPrimes`](EllipticWitness.lean) with [`NonmaxPrimeSupportFact`](FinitePrimes.lean). Proves precisely the exceptional primes for geometrically non-CM curves. |
| `nonmax_rad` | `curvedata` | Checked | [`EllipticWitness.nonmaxRadical`](EllipticWitness.lean) and [`NonmaxPrimeSupportFact.primes`](FinitePrimes.lean). Exact product over the proved support. |
| `num_bad_primes` | `curvedata` | Checked | [`BadReductionFact.count`](../Facts.lean). Cardinality of the set of prime factors of the absolute minimal discriminant. |
| `num_int_pts` | `curvedata` | Checked | [`CompleteIntegralPointFacts.integralPoints_card`](../Facts.lean). The count covers every affine integral solution on the supplied model. It requires [`IntegralXSupport.covers`](InputData.lean). |
| `optimality` | `curvedata` | Mixed | [`CertifiedModularParametrization.optimality`](Algebraic.lean) compares the full integral period image for binary codes. Codes above one stay as raw ambiguity metadata. |
| `potential_good_reduction` | `curvedata` | Checked | [`PotentialGoodReductionFact.correct`](../Facts.lean). The Boolean is equivalent to potential good reduction at every rational prime. |
| `rank` | `curvedata` | Checked | [`RankFact.correct`](../Facts.lean). A proved singleton rank interval determines the exact Mordell–Weil rank over ℚ. |
| `regulator` | `curvedata` | Checked | [`RegulatorFacts.within_error`](../Facts.lean). The structure bounds the error against TauCeti’s regulator. The command currently constructs it for proved rank zero, where the regulator equals one. |
| `semistable` | `curvedata` | Checked | [`SemistableFact.correct`](../Facts.lean). The Boolean characterizes semistable reduction of the rational curve using a checked globally minimal model. |
| `serre_invariants` | `curvedata` | Checked semistable recipe | [`EllipticWitness.serreInvariants`](EllipticWitness.lean) carries all exceptional triples. [`SemistableSerreRecipeFact`](../Facts.lean) verifies the full list on a globally minimal semistable equation with good reduction at two. |
| `sha` | `curvedata` | Checked | [`AnalyticShaFact`](../Facts.lean). A radius below one and a proved BSD equality give exact Sha cardinality. Available at `certificate.analyticSha`. |
| `sha_primes` | `curvedata` | Checked | [`AnalyticShaFact.primes`](../Facts.lean). Checked prime support of the exact Sha cardinality. Available at `certificate.analyticSha`. |
| `signD` | `curvedata` | Checked | [`DiscriminantFact.correct`](../Facts.lean). Sign of the integral equation’s discriminant. |
| `squarefree_disc` | `curvedata` | Checked | [`SquarefreeDiscriminantFact.correct`](../Facts.lean). The Boolean characterizes squarefreeness of the absolute minimal discriminant. |
| `stable_faltings_height` | `curvedata` | Checked | [`PeriodGeometryFacts.stableHeight`](Algebraic.lean). Enclosure for the height plus the logarithmic correction from the j-invariant denominator and discriminant. |
| `szpiro_ratio` | `curvedata` | Checked | [`ModifiedSzpiroRatioFacts.within_error`](../Facts.lean). Enclosure for the modified ratio using the minimal model’s c-invariants and the norm of TauCeti’s algorithmic conductor. Requires arithmetic evidence and an explicit radius. Available at `certificate.modifiedSzpiroRatio`. |
| `torsion` | `curvedata`, `torsion_growth` | Checked | [`TorsionOrderFact.correct`](../Facts.lean) is the checked rational torsion order in `curvedata`. [`StoredTorsionGrowthFact`](../Facts.lean) links the exact row to an additive equivalence onto the full torsion group over the stated extension in `torsion_growth`. |
| `torsion_primes` | `curvedata` | Checked | [`TorsionPrimeSupportFacts.exact_support`](../Facts.lean). Distinct prime divisors of the verified rational torsion order. |
| `torsion_structure` | `curvedata` | Checked | [`EllipticCertificate.torsionSubgroup`](EllipticCertificate.lean). The verified product of invariant factors is the full subgroup. Each standard generator maps to a specified supplied point. |

## Isogeny class (`ec_classdata`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `anlist` | `classdata` | Checked | [`DirichletCoefficientsFact.correct`](../Facts.lean). Consecutive coefficients of the rational curve’s L-function, starting at a₁. The JSON decoder checks and removes the initial a₀ = 0. An independently checked prefix from a rank payload is available here when there is no explicit checked coefficient-list claim. |
| `aplist` | `classdata` | Checked | [`PrimeCoefficientsFact.correct`](../Facts.lean). Each supplied prime-indexed coefficient agrees with the represented curve’s L-function. |
| `isogeny_matrix` | `classdata` | Checked | [`IsogenyClassData.isogenyMatrix`](Algebraic.lean). Each entry is attained by an isogeny and bounds every degree from below for that ordered pair. The check requires the canonical LMFDB ordering of reduced minimal models. |
| `trace_hash` | `classdata` | Checked | [`TraceHashFact.correct`](../Facts.lean). Exact weighted residue from a full proof of the curve’s prescribed prime coefficients. |

## Mordell–Weil and BSD data (`ec_mwbsd`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `area` | `mwbsd` | Checked | [`PeriodGeometryFacts.area`](Algebraic.lean). Enclosure of the Euclidean covolume of the complex period lattice for the globally minimal equation. |
| `gens` | `mwbsd` | Checked | [`EllipticCertificate.mwGenerators`](EllipticCertificate.lean) holds the optional `free` family of Mathlib rational points in input order. Spanning the Mordell–Weil group is a separate assertion. The optional generator-index request checks supplied integer independence at `certificate.independentGeneratorPoints`. |
| `heights` | `mwbsd` | Checked | [`CanonicalHeightFacts.within_error`](../Facts.lean) in `certificate.canonicalHeight`. The enclosures are indexed by the checked `gens` points in order. |
| `ngens` | `mwbsd` | Checked | [`EllipticCertificate.mwGenerators`](EllipticCertificate.lean). Length of the supplied and checked generator list, checked against `ngens` at ingestion. |
| `rank_bounds` | `mwbsd` | Checked | [`EllipticCurve.AlgebraicRankBounds`](Algebraic.lean), stored in [`RankFact.bounds`](../Facts.lean). Both endpoints bound Mathlib’s integer-module finrank of the rational points. |
| `real_period` | `mwbsd` | Checked | [`RealPeriodFact.correct`](../Facts.lean). Enclosure for the full minimal real period, including all real components. Available at `certificate.realPeriod`. |
| `sha_an` | `mwbsd` | Checked | [`AnalyticShaFact.correct`](../Facts.lean). Enclosure for the analytic BSD quotient for each arithmetic modular realization. Available at `certificate.analyticSha`. |
| `special_value` | `mwbsd` | Checked | [`SpecialLValueFacts.correct`](../Facts.lean). At proved order $r=0$ or $1$, the reported value differs from the Taylor leading coefficient $L^{(r)}(1)/r!$ by at most the supplied error for each arithmetic modular realization. |
| `tamagawa_product` | `mwbsd` | Checked | [`TamagawaProductFact.correct`](../Facts.lean). Equality with the product of intrinsic Tamagawa factors over finite places. Available at `certificate.tamagawaProduct`. |
| `torsion_generators` | `mwbsd` | Checked | The `torsion` member of [`EllipticCertificate.mwGenerators`](EllipticCertificate.lean) holds the submitted points and any checked exact orders. Full generation and invariant-factor generator images use those same indices. |
| `xcoord_integral_points` | `mwbsd` | Checked | [`IntegralYFiberFacts.complete`](../Facts.lean). Every integral y at each supplied x is accounted for. A proof that the list covers all integral x-values can be supplied as [`IntegralXSupport.covers`](InputData.lean). |

## Local reduction (`ec_localdata`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `conductor_valuation` | `localdata` | Checked | [`EllipticCertificate.conductorValuation`](EllipticCertificate.lean). Each supplied prime and exponent is checked against the factorization of the modular realization’s level. |
| `discriminant_valuation` | `localdata` | Checked | [`EllipticCertificate.discriminantValuation`](EllipticCertificate.lean) checks [`LocalReductionClaim.discriminantValuation`](InputData.lean) against the valuation of the absolute minimal discriminant. |
| `j_denominator_valuation` | `localdata` | Checked | [`EllipticCertificate.jInvariantDenominatorValuation`](EllipticCertificate.lean) checks [`LocalReductionClaim.jDenominatorValuation`](InputData.lean) against the valuation of the reduced denominator of j. |
| `kodaira_symbol` | `localdata` | Mixed | [`LocalKodairaFact.correct`](../Facts.lean) checks Iₙ exactly and excludes every Iₙ for an additive code. [`LocalKodairaSymbolFact.correct`](../Facts.lean) specifies the full intrinsic symbol at the supplied prime. |
| `prime` | `localdata`, `galrep` | Mixed | [`EllipticCertificate.localPrimes`](EllipticCertificate.lean) proves primality for a checked local row. In `galrep`, [`PrimeGaloisImageClaim.prime`](FinitePrimes.lean) indexes a prime-specific report and [`AdelicGaloisImageClaim`](FinitePrimes.lean) represents the adelic sentinel 0. |
| `reduction_type` | `localdata` | Checked | [`EllipticCertificate.reductionType`](EllipticCertificate.lean) checks [`LocalReductionClaim.reductionType`](InputData.lean). On a bad-prime row the code distinguishes additive (0), split multiplicative (1), and nonsplit multiplicative (−1) reduction and agrees with the Frobenius trace. |
| `root_number` | `localdata` | Exact arithmetic formula | [`LocalReductionClaim.rootNumber`](InputData.lean) and [`LocalRootNumberFact.correct`](../Facts.lean). With checked minimality and finite transcripts, the command exports the local sign through `certificate.localRootNumbers`. Comparison with the intrinsic local epsilon factor remains open. |
| `tamagawa_number` | `localdata` | Checked | [`LocalTamagawaFact.correct`](../Facts.lean). The record accepts a proof of any intrinsic local factor. The command verifies one at good or I₁ reduction and two at I₂ or supported tame III reduction. |

## Galois representations (`ec_galrep`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `adelic_gens` | `galrep` | Checked | [`EllipticWitness.adelicGenerators`](EllipticWitness.lean) with [`FiniteGaloisImageFact`](FinitePrimes.lean). The matrices generate the entire image on torsion at the reported modulus. |
| `adelic_image` | `galrep` | Checked with evidence for `N.i.g.?` | [`EllipticWitness.adelicImage`](EllipticWitness.lean) and [`AdelicImageCertificate.partialLabel`](../Facts.lean). Exact level, index and genus with the conjugacy-class suffix unspecified at source prime 0. |
| `elladic_image` | `galrep` | Checked with evidence | [`EllipticWitness.padicImage`](EllipticWitness.lean) and [`PadicImageLabelFact`](FinitePrimes.lean). Full Tate-module image up to conjugacy for a supported native subgroup label. |
| `modell_image` | `galrep` | Checked with evidence | [`EllipticWitness.modPrimeImage`](EllipticWitness.lean) and [`ModPrimeImageFact`](FinitePrimes.lean). Identifies the full residual image up to conjugacy at the source row's prime. |

## p-adic regulators (`ec_padic`)

The native path is conditional on independent sigma evaluation, an integral
Mordell–Weil basis, class order, and a unique reduced minimal model in the
rational isogeny class.

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `p` | `padic` | Checked with evidence | [`StoredPadicRegulatorFact.good`](../Facts.lean) and [`ordinary`](Analytic.lean) prove good ordinary reduction at the reported prime. |
| `prec` | `padic` | Checked with evidence | [`StoredPadicRegulatorFact.contains`](../Facts.lean) proves containment at the submitted absolute precision. |
| `unit` | `padic` | Checked with evidence | [`StoredPadicRegulatorFact.normalized`](../Facts.lean) and [`contains`](Analytic.lean) identify the canonical residue representative. |
| `val` | `padic` | Checked with evidence | [`StoredPadicRegulatorFact.valuation_eq`](../../Verification/PadicRegulator.lean) gives the exact valuation of the nonzero normalized height. |

The curve-level rank-zero display has a separate checked finite-precision encoding.

| Field | Scope | Status | Checked projection |
| --- | --- | --- | --- |
| `p` | Rank-zero display | Checked | [`RankZeroPadicRegulatorFact.good`](../Facts.lean) and [`RankZeroPadicRegulatorFact.ordinary`](../Facts.lean) prove smooth ordinary reduction at the prime in the report. |
| `prec`, `val`, `unit` | Rank-zero display | Checked | [`RankZeroPadicRegulatorFact.contains`](../Facts.lean) proves that the normalized ball contains the curve’s empty height determinant. [`RankZeroPadicRegulatorFact.normalized`](../Facts.lean) bounds the unit representative. |

The fact is available through `certificate.padicRegulator`.
Proofs use the specified equation and its actual Mordell–Weil rank.
The class label supplies catalogue provenance.

## Torsion growth (`ec_torsion_growth`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `field` | `torsion_growth` | Checked | [`TorsionGrowthFieldFact.polynomial`](Algebraic.lean) in `certificate.torsionGrowth.bind TorsionGrowthFact.field`. The integral coefficient list presents a field with a torsion point outside the image of rational base change. |

## Iwasawa data (`ec_iwasawa`)

| LMFDB field | Table(s) | Status | Witness and scope |
| --- | --- | --- | --- |
| `iwdata` | `iwasawa` | Mixed | [`IwasawaPrimeEvidence`](Analytic.lean) and [`IwasawaSeriesOrder.correct`](../../Verification/Iwasawa.lean) check supported rows using actual curve-normalized modular symbols. Unknown and unsupported rows stay as reports. |
| `iwp0` | `iwasawa` | Mixed | [`IwasawaThresholdEvidence.vanishing`](../../Verification/Iwasawa.lean) proves simultaneous analytic Iwasawa vanishing at every good prime at or above a checked positive prime. Zero is a report sentinel. |
