# Design: a certificate keyed only by LMFDB knowl

Status: approved design; implementation is staged. The #130 source-boundary work has
landed. The first #131 group introduces six named Facts and matching Witnesses, with
flat certificate outputs alongside the transitional aggregate fields.

## Problem

`EllipticCertificate` is organized by the history of the project, not by what the
facts mean:

* five aggregate records, `rational`, `algebraic`, `arithmetic`, `analytic` and
  `torsion`, each holding unrelated optional facts;
* about thirty further flat fields, such as `traceHash`, `iwasawa` and
  `periodGeometry`;
* nesting that exists only for implementation reasons, for example
  `arithmetic.minimalModel.localRows`, or `isogenyClass : Option (Σ facts, …)`.

A consumer has to know this history to find a fact. The path to the absolute
minimal discriminant is `E.certificate.arithmetic.minimalModel.minimalDiscriminantAbs`.
The path to the same kind of fact for the conductor is
`E.certificate.arithmetic.modular.conductor`. Neither path says which LMFDB
concept it carries, and a witness file such as `FinitePrimes.lean` collects
unrelated types ranging from Tamagawa numbers to adelic images.

The witness type convention (`docs/WITNESS_TYPE_CONVENTION.md`, introduced in
PR #115) already gives each knowl one structure. This design finishes the job by making the knowl the only
organizing principle.

## Terminology

* A **Fact** is a checked output: a structure holding data and one `correct`
  field that states the conclusion about the actual curve.
* A **Witness** is the evidence a caller supplies for one knowl: the claimed value
  and whatever proofs or transcripts the checker needs. A checker turns a Witness
  into a Fact.

Today both are called "witness" and share a directory. This design separates them.

## Layering rule: `Certificate` holds data, Props and approved specifications

The `Certificate` directory holds structures, inductives and type/Prop-valued definitions, which are the
Facts, the Witnesses, `EllipticCertificate` and the statements of what each
`correct` field asserts. The maintainer's [D1 decision on #130](https://github.com/khwilson/verified-lcalc/issues/130#issuecomment-7366379407)
also permits a narrow set of proof-free specification terms used by those statements.
The exact declaration/module allowlist in
[`CertificateSourceBoundary.lean`](../tests/consumers/CertificateSourceBoundary.lean)
covers native labels/reference data, the Serre recipe, period/Faltings formulas,
abc/modified-Szpiro expressions, the subject center, torsion-growth polynomial
and finite central expression. This allowance does not admit checkers, general
helpers, numerical algorithms or proof implementations. Those live elsewhere, for example
under `Verification/` and `Tactic/`:

* checkers that turn a Witness into a Fact, and their soundness theorems;
* helper functions and decidable tests;
* JSON decoding, the field catalogue and other tooling.

Facts and Witnesses may state a proposition about the curve, since that is data
for the reader. They may not contain the proof that a particular value satisfies
it. A field of type `P` in a Fact is the proof carried by the certificate. How the
proof is built is not part of `Certificate`.

The #130 audit identified the constructive modules; groups G1–G6 moved their
implementations and proof companions out and removed the six compatibility shims.
The G7 source audit parses every Certificate file, including opt-in and unimported
sources, and rejects unknown commands, proof/helper declarations and unapproved
term-valued definitions. It permits ordinary data derivations and the existing
finite payload predicate's derived Decidable, and checks data defaults separately
from field types. Approved specification bodies cannot contain tactic proofs,
local helper implementations or explicit record/proof-field construction. A fresh
replay prevents a cached test module from hiding a newly added source file.
The specification list also records expected result-type syntax, compared with
source positions removed, so a proof-valued replacement cannot hide behind an
allowlisted name and stale compiled metadata. Imported declaration provenance and
non-proof result types are checked separately.
Fresh value elaboration and typed term information also reject term-mode proof
construction and local function implementations hidden under a data/Prop result.
The audit preserves source scope and provided proof evidence, with narrow allowances
for the existing reduction-predicate class plumbing and mathematical matrix data.
It restores temporary elaboration state rather than adding declarations to the
consumer environment. This source-policy check does not certify mathematics;
the existing Lean verification theorems and axiom audits continue to do that.
The stronger witness field/constructor documentation and ordinary/opt-in import
checks remain in `WitnessLayout.lean`. The knowl-keyed reorganization and final
six-folder migration below remain separate work.

## Target directory layout

`VerifiedLmfdb/` has exactly six folders and no loose modules:

| Folder | Holds |
| --- | --- |
| `Assumptions/` | Axioms and hypothesis records that a verification may assume. |
| `Certificate/` | Facts, Witnesses and `EllipticCertificate`: data, Props and the narrow D1 specifications. |
| `Numerics/` | Numerical verification machinery that could become its own library: derivative calculations, quadrature, dyadic arithmetic, interval bounds. |
| `Tactic/` | Metaprograms, including the JSON readers and the field catalogue. |
| `Upstream/` | Anything intended to move to TauCeti or Mathlib. |
| `Verification/` | The theorems and checkers that construct a Fact from a Witness. |

### Where `EllipticCurve/` goes

`EllipticCurve/` (72 files, about 6,400 lines) is not only a bridge to TauCeti and
Mathlib, so it should not be relabeled as one. A skim of its directories and file
headers shows four kinds of content:

* **Local reduction mathematics** in `Tate/` (17 files): canonical Kodaira
  symbols, Tamagawa numbers, tame and wild arithmetic, potential good reduction.
  These are specifications (Props) plus proofs and transcript arithmetic.
* **Modularity** in `Modularity/` (15 files): the modular realization structures
  and the proofs about their coefficients, Fourier expansion and central
  derivatives.
* **L-function evaluation** at the top of the folder: `Central*`, `Derivative*`,
  `Euler*`, `Coefficients`, `Bounds`, `Prefix*`, which feed the numerical checks.
* **Bridging and general lemmas**: `TauCeti.lean`, `RationalPlace`, `Residue`,
  `RationalPrimes`, `TorsionBound` and similar.

Proposed destinations:

| Current content | Destination |
| --- | --- |
| Spec modules (`*Specs.lean`) stating a predicate or Prop | `Certificate/` |
| Data structures for a modular realization | `Certificate/` |
| Proofs, soundness theorems, transcript arithmetic, checkers | `Verification/` |
| Interval, quadrature and evaluator code, with their error bounds | `Numerics/` |
| General lemmas about Weierstrass curves, local rings, torsion | `Upstream/` when TauCeti has the right home, otherwise `Verification/` |
| Modularity hypotheses | `Assumptions/` |

`UpstreamCandidates/` is merged into `Upstream/`. The loose top-level modules
(`Analytic`, `NumericalRank*`, `Precision`, `Scan`, `Certificates`, `Lmfdb*`,
`Demo`, `Regression`, `CertificateDemo`, `CertificateSoundness`) are assigned to
one of the six folders or moved to `tests/` or `examples/`. This table is based on
directory names and file headers. It is not a file-by-file audit, and each file is
classified when it moves.

## Proposal

1. **One Fact per knowl, all in one file.** Every Fact structure lives in a single
   module, `Facts.lean`. There is no per-knowl file and no per-subject file. The
   subject-named files `Algebraic`, `Analytic`, `FinitePrimes` and `Invariants` are
   deleted.
2. **One Witness per knowl, all in one file.** Each Fact has a matching Witness,
   `DiscriminantFact` and `DiscriminantWitness` for `ec.discriminant`. Every
   Witness lives in a single module, `Witnesses.lean`, which contains only these
   per-knowl witnesses. The certificate, the Facts and shared input records live
   elsewhere.
3. **Flat, knowl-keyed certificate.** `EllipticCertificate` keeps `nonsingular`
   and otherwise has one field per knowl, holding the Fact:

   ```lean
   structure EllipticCertificate (curve : WeierstrassCurve ℤ) ... where
     nonsingular : curve.Δ ≠ 0
     discriminant : Option (DiscriminantFact curve)      -- ec.discriminant
     semistable   : Option (SemistableFact curve)        -- ec.semistable
     kodairaSymbol : Option (KodairaSymbolFact curve)    -- ec.q.kodaira_symbol
     ...
   ```

   The field name is the knowl id in lower camel case without the `ec.` or
   `ec.q.` prefix. The access path becomes `E.certificate.<knowl>`, with at most
   one projection to reach the fact's own fields.
4. **One type per knowl, as in the convention.** Columns that share a knowl are
   fields of one structure, in both the Fact and its Witness. A column with no
   knowl keeps a column-named type.
5. **Delete the aggregates.** `RationalInvariantFacts`, `AlgebraicFacts`,
   `ArithmeticFacts`, `MinimalModelArithmeticFacts`, `AnalyticFacts` and
   `TorsionWitness` go away once every field they hold has a knowl-keyed home.
   `EllipticWitness` becomes one optional field per knowl witness, and the
   caller-supplied proof attachments in `IntegralCurveProofs` move into the
   witness of the knowl they support.
6. **Catalogue simplification.** A `Column` gains a `knowl` field. Its `output`
   chain shrinks to `[EllipticCertificate.<knowl>, <Type>Fact.correct]`, and the
   field table in the README and the contract snapshot are generated from the knowl.

## What does not change

* The JSON input stays keyed by LMFDB column name, since it follows the LMFDB
  schema. Only the Lean record that receives it is reorganized.
* The generated `Name.<check>` theorems and their statements.
* What each fact proves. Only where it lives changes.

## Decisions

Each question raised in the first draft is now settled.

1. **Row-indexed knowls.** The local-data knowls (`ec.q.tamagawa_numbers`,
   `ec.q.kodaira_symbol`, `ec.local_root_number`, the valuations and reduction
   type) describe one value per bad prime. The knowl type holds `rows : List Row`,
   and each row carries its prime and its own `correct`.
   * For Tamagawa numbers, and for every other per-prime knowl, the Fact also
     states that the list is exhaustive of the bad primes: every bad prime of the
     curve has a row, and every row is at a bad prime.
2. **Shared prerequisites.** `ec.q.minimal_weierstrass_equation` is a knowl type of
   its own. Dependent facts state their conclusion about the curve and do not embed
   the minimality proof. Verification code may depend on other Facts, so the
   dependency is expressed in the checkers and their theorems.
3. **Project facts without a knowl.** `equationFacts`, `intrinsicTorsion`,
   `torsionGrowthField`, `isogeny` (degree two) and similar facts stay as flat,
   purpose-named fields in a clearly marked section.
4. **One knowl, several columns.** One type per knowl. For
   `ec.galois_rep_modell_image` the single prime row and the list of rows are two
   fields of that type.
5. **`AGENTS.md`.** It is edited to match this design: Facts in one file, Witnesses
   in one file, and no constructive code in `Certificate/`. The edit is part of
   the first implementation PR.
6. **Witness file layout.** The Witnesses start as one module, possibly very large.
   It can be split later if that becomes necessary.
7. **Knowl source coverage.** The class, search and data page templates are scanned
   before the knowl mapping is final.

## Proposed destinations

Candidate knowl for each current top-level field. Rows marked with `?` have no
knowl on the curve page or an uncertain match and are settled case by case during migration.

| Current field | Proposed knowl field |
| --- | --- |
| `rational.jInvariant` | `jInvariant` (`ec.j_invariant`) |
| `arithmetic.minimalModel.minimalDiscriminantAbs` | `discriminant` (`ec.discriminant`) |
| `arithmetic.minimalModel.semistable` | `semistable` (`ec.semistable`) |
| `arithmetic.minimalModel.badPrimes`, `numBadPrimes` | `badReduction` (`ec.bad_reduction`) |
| `arithmetic.minimalModel.kodaira` | `kodairaSymbol` (`ec.q.kodaira_symbol`) |
| `arithmetic.minimalModel.localRows` | `reductionType`, `discriminantValuation`, `jInvariantDenominatorValuation` |
| `arithmetic.minimalModel.localRootNumbers` | `localRootNumber` (`ec.local_root_number`) |
| `arithmetic.tamagawa` | `tamagawaNumbers` (`ec.q.tamagawa_numbers`) |
| `arithmetic.modular.conductor` | `conductor` (`ec.q.conductor`) |
| `arithmetic.modular.conductorValuations` | `conductorValuation` (`ec.conductor_valuation`) |
| `arithmetic.potentialGoodReduction` | `potentialGoodReduction` (`?`) |
| `arithmetic.primeCoefficients`, `dirichletCoefficients` | `primeCoefficients`, `dirichletCoefficients` (`?`) |
| `algebraic.rank`, `rankBounds` | `rank` (`ec.rank`) |
| `algebraic.generators` | `mwGenerators` (`ec.mw_generators`) |
| `algebraic.regulator` | `regulator` (`ec.regulator`) |
| `algebraic.heights` | `canonicalHeight` (`ec.canonical_height`) |
| `algebraic.completeIntegralPoints`, `integralYFibers` | `integralPoints` (`ec.q.integral_points`) |
| `torsion` | `torsionOrder` (`ec.torsion_order`) |
| `analytic.rank` | `analyticRank` (`ec.q.analytic_rank`) |
| `analytic.specialValue` | `specialValue` (`ec.special_value`) |
| `complexMultiplication` | `complexMultiplication` (`ec.complex_multiplication`) |
| `minimumQuadraticTwist` | `minimalTwist` (`ec.q.minimal_twist`) |
| `modifiedSzpiroRatio` | `szpiroRatio` (`ec.q.szpiro_ratio`) |
| `serreInvariants` | `serreInvariants` (`ec.q.serre_invariants`) |
| `torsionGrowth` | `torsionGrowth` (`ec.q.torsion_growth`) |
| `modularParametrization` | `modularDegree`, `maninConstant`, `optimal` (`ec.q.modular_degree`, `ec.q.manin_constant`, `ec.q.optimal`) |
| `periodGeometry` | `faltingsHeight` (`ec.q.faltings_height`), area (`?`) |
| `realPeriod` | `realPeriod` (`ec.q.real_period`) |
| `tamagawaProduct` | `tamagawaNumber` (`ec.tamagawa_number`) |
| `analyticSha`, `roundedAnalyticSha` | `analyticShaOrder` (`ec.analytic_sha_order`), `analyticShaValue` (`ec.q.analytic_sha_value`) |
| `adelicImage`, `adelicGenerators` | `galoisRepAdelicImage` (`ec.galois_rep_adelic_image`) |
| `padicImage`, `padicImages` | `galoisRepElladicImage` (`ec.galois_rep_elladic_image`) |
| `modPrimeImage`, `modPrimeImages`, `modulusImages` | `galoisRepModellImage` (`ec.galois_rep_modell_image`) |
| `nonmaxPrimes` | `maximalElladicGaloisRep` (`ec.maximal_elladic_galois_rep`) |
| `iwasawa` | `iwasawaInvariants` (`ec.iwasawa_invariants`) |
| `intrinsicTorsion` | `intrinsicTorsion` (`ec.intrinsic_torsion`) |
| `lmfdbCatalogue` | `lmfdbLabel` (`ec.q.lmfdb_label`) |
| `cremonaCatalogue` | `cremonaLabel` (`ec.q.cremona_label`) |
| `isogenyClass`, `faltingsIndex` | `isogeny` (`ec.isogeny`), `?` |
| `traceHash`, `torsionGrowthField`, `isogeny` (degree two), `equationFacts` | `?` |

Knowl ids are those found in the LMFDB curve page template at the revision
named in the [EC/Q roadmap](roadmaps/LMFDB_Q_CERTIFICATION.md). A destination in
this table is a proposal. Several rows merge what are today separate types, and
each merge needs the evidence for it reviewed.

## Migration

The change breaks every `E.certificate.…` path, the README field table, the
contract snapshot, the compiled JSON-tracked certificates and the import audit in
`tests/consumers/CertificateContracts.lean`. It is staged so that each step passes
the full test suite.

0. Edit `AGENTS.md` to match this design.
1. Finish converting every bare subtype and merge duplicate types per knowl
   (PR #115).
2. Add the knowl-keyed fields to `EllipticCertificate` next to the existing
   ones, filled by the same checks, with the old fields kept as projections.
3. Switch the catalogue, snapshot, field table and test consumers to the new
   paths.
4. Delete the aggregate records, the old fields and the subject-named witness
   files.

Moving constructive code out of `Certificate/` is a separate step before step 2.
Steps 2 to 4 can proceed one group of knowl types at a time, moving each group
into `Facts.lean` together with its Witness. Each step is its own PR.

## Risks

* A knowl is LMFDB's grouping, not a mathematical boundary, so merging types under
  one knowl can hide that two columns need different evidence. This is accepted:
  the dependencies between facts are expressed in the Verification code, which may
  depend on other Facts.
* Knowl ids can change upstream. The catalogue should record the LMFDB revision it
  was read from and the audit should fail on an unknown id. Aligning this library's
  version number with the LMFDB version is deferred.
* One module holding every Fact and one holding every Witness is large. The files
  should rarely change, and keeping everything in one place and avoiding many small
  imports outweigh the cost, since Lean import times are poor. The build time of the
  modules is still checked after each migration step.
* The change is large and mechanical. The staged plan above keeps each review small.

## First Fact group (#175)

`Certificate/Facts.lean` now owns `DiscriminantFact` (`ec.discriminant`) and
`SemistableFact` (`ec.semistable`), plus the column-named
`SquarefreeDiscriminantFact`, `PotentialGoodReductionFact`, `PrimeCoefficientsFact`
and `DirichletCoefficientsFact`. Each has its data and exactly one `correct` field.
The corresponding input Witnesses are in `Certificate/Witnesses.lean`.
The old ring-generic equation-discriminant attachment is named
`EquationDiscriminantWitness`, distinguishing an equation's discriminant from
`ec.discriminant`, the absolute discriminant of a globally minimal equation.

The command retains its current Lean/JSON input adapter and theorem statements.
Verification-side constructors package the six per-knowl claims with the proofs
already checked by that dispatch. The six optional flat output fields reuse those
same checked records; the old aggregate paths remain during this migration stage.
They will be removed after catalogue/input migration across all groups. The raw
input record's migration into optional per-knowl Witness fields is still pending;
this group does not claim that the entire Witness layout is finished.

Both discriminant Facts include global minimality in `correct`; the squarefree
Fact combines the two existing conclusions without assuming new mathematics.
The coefficient Facts retain the previous supplied-index and consecutive-prefix
statements, with no added completeness or prime-index claim. No local-data knowl
is migrated in this group, so no partial row list is advertised as exhaustive of
bad primes.

Reapply the mechanical type/projection change after a rebase with
`uv run --locked verified-lmfdb lean first-knowl-facts`. The command checks all
source regions before writing and is idempotent. Reports are regenerated separately
from a clean committed source tree.

The pinned LMFDB curve/class/search/data renderers were scanned at
`a0c7fdc3b7ab1d7f11d324242e4707896c5b3529`. The curve page uses
`ec.discriminant` and `ec.semistable`; search uses the broader `ec.reduction`
for both semistability and potential good reduction. This first group uses the
dedicated semistability knowl and leaves potential good reduction column-named
pending the broader reduction grouping. Search also associates `signD` and `absD`
with `ec.discriminant`. The current discriminant Fact certifies the absolute value;
folding the existing independent sign-only evidence into that same Fact remains
a later #131 extension, without creating another Fact for the knowl. The final
catalogue knowl mapping remains part of #132.
