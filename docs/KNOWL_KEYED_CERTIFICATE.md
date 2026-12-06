# Design: a certificate keyed only by LMFDB knowl

Status: constructor-based design approved by the maintainer on 2026-12-03.
The maintainer requested the complete #131 migration in one PR. The knowl organization applies to checked
Facts; input data and verification routes need not mirror the Fact structures.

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

The knowl is the organizing principle for checked outputs. The earlier proposal
for one matching Witness per knowl is superseded by the constructor design below.

## Terminology

* A **Fact** is a checked output. It carries data and an aggregate `correct`
  proof of its mathematical specification, indexed by the curve and any explicit
  realization. It may also carry named proofs of individual guarantees.
* **Raw input** contains proposed values, transcripts and references to shared
  inputs. Parsing constructs this data without establishing mathematical claims.
* A **verification constructor** constructs a Fact from supplied data and checked
  prerequisites. A Fact can have several constructors with different prerequisites.
* **Witness** is optional terminology for evidence used by a particular construction
  route. There is no requirement for a Witness type parallel to each Fact.

The curve is the shared parameter of the certificate and each subject Fact.
The native `ainvs` row is the indexed `WeierstrassCurve ℤ` together with
`certificate.nonsingular`. This keeps the equation available under Mathlib's
canonical type without adding a second equation record. The native-field audit
checks that each other checked output is an optional record in `Facts.lean` with
a `correct` projection. Project support slots and proof attachments can carry
their existing indexed evidence structures.
Transcripts are supplied once, checked once, and their named results are reused.
Constructors consume already established Facts where appropriate.

### Conjunctive correctness

The maintainer approved optional named proof fields alongside `correct` on
2026-12-06. New or revised Facts may use these fields to expose individual
guarantees. Existing Facts may retain their current representation. When a Fact
carries a single proof field, consumers can use named projection theorems in
`Verification/` to obtain the component proofs of a conjunction.

If a Fact stores the components of a conjunction as named proof fields, Lean's
`type_of%` can refer to their proposition types in `correct`. The verification
constructor can assemble the aggregate proof from the same component proofs.
For example, a local Tamagawa Fact can use the following proof fields.

```lean
  kodaira_eq :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    (curve.baseChange ℚ).reductionSymbol (RationalLocalRing (prime : ℕ)) = symbol
  tamagawa_eq :
    letI : Fact (prime : ℕ).Prime := ⟨prime.property⟩
    (curve.baseChange ℚ).tamagawaNumberAt (rationalPlace (prime : ℕ)) = value
  correct : (type_of% kodaira_eq) ∧ (type_of% tamagawa_eq)
```

## Layering rule: `Certificate` holds data, Props and approved specifications

The `Certificate` directory holds structures, inductives and type/Prop-valued definitions, which are the
Facts, raw input and proof-attachment structures, `EllipticCertificate`, and what each
`correct` field asserts. The maintainer's [D1 decision on #130](https://github.com/khwilson/verified-lcalc/issues/130#issuecomment-7366379407)
also permits a narrow set of proof-free specification terms used by those statements.
The exact declaration/module allowlist in
[`CertificateSourceBoundary.lean`](../tests/consumers/CertificateSourceBoundary.lean)
covers native labels/reference data, the Serre recipe, period/Faltings formulas,
abc/modified-Szpiro expressions, the subject center, torsion-growth polynomial
and finite central expression. This allowance does not admit checkers, general
helpers, numerical algorithms or proof implementations. Those live elsewhere, for example
under `Verification/` and `Tactic/`:

* verification constructors and their soundness proofs;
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
checks remain in `WitnessLayout.lean`. The source layout is checked separately
by `CertificateSourceBoundary.lean`.

## Target directory layout

`VerifiedLmfdb/` has exactly six folders and no loose modules:

| Folder | Holds |
| --- | --- |
| `Assumptions/` | Axioms and hypothesis records that a verification may assume. |
| `Certificate/` | Facts, Witnesses and `EllipticCertificate`: data, Props and the narrow D1 specifications. |
| `Numerics/` | Numerical verification machinery that could become its own library: derivative calculations, quadrature, dyadic arithmetic, interval bounds. |
| `Tactic/` | Metaprograms, including the JSON readers and the field catalogue. |
| `Upstream/` | Anything intended to move to TauCeti or Mathlib. |
| `Verification/` | The theorems and checkers that construct Facts from supplied data and checked prerequisites. |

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

The six-folder migration preserves Lean declaration names and changes module
imports. Mixed mathematical definitions used by witnesses live under
`Upstream/` or `Numerics/`; theorem and checker implementations live under
`Verification/`. The contract umbrella is `VerifiedLmfdb.Certificate.Contracts`.
The fixed demonstrations and reference cases live in the test library.
Use `uv run --locked verified-lmfdb lean organize-modules` to replay the moves on
a stacked branch. The file-by-file grouping is recorded in that command.

## Proposal

1. **One Fact per knowl, all in one file.** Every Fact structure lives in a single
   module, `Facts.lean`. There is no per-knowl file and no per-subject file. The
   subject-named files `Algebraic`, `Analytic`, `FinitePrimes` and `Invariants` are
   deleted.
2. **Data-only parsing and several construction routes.** Raw input follows the
   input format and stores shared data once. Verification functions live under
   `Verification/` and may take raw data, checked Facts and explicit prerequisite
   proofs. Their result is a Fact or a reported failure. Do not invent value-only
   Witness wrappers or require one input structure for every output Fact.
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
   fields of one Fact. A column with no
   knowl keeps a column-named type.
5. **Delete the aggregates.** `RationalInvariantFacts`, `AlgebraicFacts`,
   `ArithmeticFacts`, `MinimalModelArithmeticFacts`, `AnalyticFacts` and
   `TorsionWitness` go away once every field they hold has a knowl-keyed home.
   Raw inputs and supplied Lean proof attachments are reorganized around shared
   prerequisites and available construction routes, without copying the curve,
   transcripts or checked prerequisites into every requested output.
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
2. **Shared prerequisites.** `ec.q.minimal_weierstrass_equation` has a Fact for the
   indexed equation's global minimality. Establish it once from supplied evidence,
   then pass that Fact to constructors such as the discriminant constructor.
   Dependent output records do not store copies of prerequisite objects; their
   `correct` field states the resulting mathematical conclusion.
3. **Project facts without a knowl.** `equationFacts`, `intrinsicTorsion`,
   `torsionGrowthField`, `isogeny` (degree two) and similar facts stay as flat,
   purpose-named fields in a clearly marked section.
4. **One knowl, several columns.** One type per knowl. For
   `ec.galois_rep_modell_image` the single prime row and the list of rows are two
   fields of that type.
5. **`AGENTS.md`.** Facts live in one module; verification constructors live outside
   `Certificate/`. No matching Witness type or single Witness module is required.
6. **Input layout.** Keep parsing data-only. Existing raw records and legacy
   Witness/proof-attachment modules can migrate independently of Fact groups.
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
| `analyticSha` | `analyticShaOrder` (`ec.analytic_sha_order`), `analyticShaValue` (`ec.q.analytic_sha_value`) |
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

## Consolidated migration

PR #176 carries the constructor foundation, the remaining checked outputs,
the discriminant's independent sign route, consumer updates and the generated
[field contracts](LMFDB_FIELD_TABLE.md). Review the changes as one candidate.
The six-folder source reorganization remains a separate issue.

To replay the source migration in another checkout, run
`uv run --locked verified-lmfdb lean knowl-migration BEFORE AFTER --target CHECKOUT`
with the recorded before and after revisions. The command validates the full patch
before writing and accepts a checkout that already contains the exact edits.

Raw JSON keys and generated check statements keep their existing meanings.
Each migrated entry can expose only the evidence actually checked.
Combined outputs retain typed component evidence when different routes carry
different statements. For example a single Galois image row carries its exact
conjugacy proof, and a list carries only the coverage established for that list.
The catalogue follows the particular checked component for each native column.
A group-level presence proof never upgrades the scope of a member. For local
tables, each retained row is proved independently. A collection claims
exhaustiveness only with the verified complete list of bad primes.

## Risks

* A knowl is LMFDB's grouping, not a mathematical boundary, so merging types under
  one knowl can hide that two columns need different evidence. This is accepted:
  the dependencies between facts are expressed in the Verification code, which may
  depend on other Facts.
* Knowl ids can change upstream. The catalogue should record the LMFDB revision it
  was read from and the audit should fail on an unknown id. Aligning this library's
  version number with the LMFDB version is deferred.
* One module holding every Fact is large. Keep input and verification modules
  separate, and check import boundaries and build times after each group.
* The change is large and mechanical. The migration uses scoped commits and one review candidate.

## Constructor workflow

For the discriminant, the raw input contains the proposed absolute value and one
shared minimality transcript. Parsing does not build a proof. Verification checks
the transcript, establishes `GlobalMinimalityFact E`, and invokes:

```lean
verifyDiscriminant : GlobalMinimalityFact E → Nat → Except String (DiscriminantFact E)
```

The constructor checks the discriminant formula. Global minimality comes from the
supplied prerequisite Fact. Other constructors can accept different sufficient
prerequisites; their types make those dependencies explicit. `certify_ec` chooses
deterministically from the supplied evidence, establishes prerequisites first,
and assembles successful outputs. An unavailable prerequisite leaves a Fact
absent; a failed check rejects the supplied claim. This introduces no proof search.

JSON stores proposed values and evidence from which Facts can be reconstructed.
A future compiled-proof reference is parsed as data, then resolved and type-checked
against the required curve and specification during verification. This first group
adds no reference syntax and preserves all existing JSON keys.

## Verified construction routes

`Certificate/Facts.lean` contains the checked output records, including the
global-minimality prerequisite. `Verification/KnowlFacts.lean` constructs them
from checked data and proved prerequisites. The original ring-generic
`DiscriminantWitness` remains available for equation-relative attachments.

The command can establish one `GlobalMinimalityFact` from a raw transcript or
accept a checked Fact for the same curve through `with_proofs`. Absolute
discriminant and semistability use that Fact. Discriminant sign evidence is
independent. Squarefreeness still needs checked factorization and consecutive
coefficients still need the proved local-minimality conditions. A missing
check leaves that component absent.

The column mapping uses the curve, class, search and data renderers at LMFDB
`a0c7fdc3b7ab1d7f11d324242e4707896c5b3529`. The catalogue prefers a dedicated
curve-page knowl over a broad search heading and keeps native column names when
there is no dedicated link. For example, search groups both `signD` and `absD`
under `ec.discriminant`. The verified output is one Fact with two independent
optional components.
