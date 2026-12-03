# Certificate witnesses

Import `VerifiedLmfdb.Certificate.Witnesses` for the public structures used by
`certify_ec`. The command entry point is
`VerifiedLmfdb.Tactic.CertifyEC`. The [witness directory](../VerifiedLmfdb/Certificate/Witnesses)
contains their Lean declarations.

| Start here | What to read |
| --- | --- |
| [EllipticWitness.lean](../VerifiedLmfdb/Certificate/Witnesses/EllipticWitness.lean) | `EllipticWitness` holds the integral Weierstrass equation and the optional input for each check. |
| [EllipticCertificate.lean](../VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean) | `EllipticCertificate` is the type of `Name.certificate`. This file also defines `IntegralCurveProofs` for supplied proofs that span subjects. |
| [Facts.lean](../VerifiedLmfdb/Certificate/Facts.lean) | The first six named Facts and shared global minimality, constructed under `Verification/KnowlFacts.lean`; no matching Witness layer. |
| [Invariants.lean](../VerifiedLmfdb/Certificate/Witnesses/Invariants.lean) | `DiscriminantWitness` and `EllipticProofs`, together with exact rational-invariant claims. |

## Mathematical witnesses

A single mathematical witness can certify several LMFDB columns. For example,
the checked rational generator family determines the value of `ngens`. When a
row supplies that column, `certify_ec` compares it with the size of the family.
The checked family uses a native `Fin n → Point` map. Integral point families
use `Fin n → ↥curve.integralPoints`, which carries TauCeti's integrality proof.
Pointwise data such as exact orders use the same `Fin n` index as the points.
The JSON reader accepts ordinary coordinate arrays.

For `torsion_generators`, checking the order of every point proves that the
points belong to the torsion subgroup. Proving that they generate it requires
the additional equality
`AddSubgroup.closure (Set.range points) = AddCommGroup.torsion G`,
where `G` is the rational point group. The one `TorsionWitness` holds the
submitted generator map, optional orders, and optional generation and
presentation proofs. Its presentation ties each invariant-factor standard
generator to an index in the submitted family. A single point of order five
can thus certify a group of five elements once full generation is proved.

| Subject | Witness files and mathematical content |
| --- | --- |
| Rational invariants | [InputData.lean](../VerifiedLmfdb/Certificate/Witnesses/InputData.lean) defines the reported `AbcQualityClaim`; [Invariants.lean](../VerifiedLmfdb/Certificate/Witnesses/Invariants.lean) records the sign, rational j-invariant, and checked abc-quality evidence. |
| Rational and integral points | [Algebraic.lean](../VerifiedLmfdb/Certificate/Witnesses/Algebraic.lean) records point membership, exact orders, linear independence, generator-list length, integral y-fibers, and exhaustive integral-point support. |
| Mordell–Weil rank and regulator | [Algebraic.lean](../VerifiedLmfdb/Certificate/Witnesses/Algebraic.lean) gives bounds on Mathlib's integer `Module.finrank` and states an enclosure for TauCeti's Néron–Tate regulator. |
| Torsion and isogenies | [Algebraic.lean](../VerifiedLmfdb/Certificate/Witnesses/Algebraic.lean) covers rational torsion orders, divisibility, the full torsion subgroup, invariant factors, and degree-two isogeny data. |
| Reduction and arithmetic | Raw local rows live in [InputData.lean](../VerifiedLmfdb/Certificate/Witnesses/InputData.lean); [FinitePrimes.lean](../VerifiedLmfdb/Certificate/Witnesses/FinitePrimes.lean) contains their checked local, minimal-model, Tamagawa, Kodaira, and coefficient facts. Conditional conductor and root-number facts are in [Invariants.lean](../VerifiedLmfdb/Certificate/Witnesses/Invariants.lean). |
| L-function and leading coefficient | [Analytic.lean](../VerifiedLmfdb/Certificate/Witnesses/Analytic.lean) contains verified payloads, enclosures, analytic rank, and leading-coefficient evidence for an explicit realization. |

The directory is organized by subject: `FinitePrimes`, `Analytic`, `Algebraic`,
and `Invariants`. The [InputData](../VerifiedLmfdb/Certificate/Witnesses/InputData.lean)
module is the shared foundation for supplied fields, and
[ArtifactData](../VerifiedLmfdb/Certificate/Witnesses/ArtifactData.lean) contains
the generic request/artifact payloads used by analytic evidence. Meanwhile,
[EllipticWitness](../VerifiedLmfdb/Certificate/Witnesses/EllipticWitness.lean)
and [EllipticCertificate](../VerifiedLmfdb/Certificate/Witnesses/EllipticCertificate.lean)
are the input and checked-output aggregates. The
[Witnesses.lean](../VerifiedLmfdb/Certificate/Witnesses.lean) umbrella re-exports
the ordinary structures and excludes assumptions. Import
[Assumptions](../VerifiedLmfdb/Certificate/Witnesses/Assumptions.lean) for
assumption-dependent evidence and precision claims.

## Module layout and migration

The former `VerifiedLmfdb.Certificates.*` modules now live under
`VerifiedLmfdb.Certificate.*`, grouped by purpose. Fact helpers that construct
or project facts have since moved to `VerifiedLmfdb.Verification.Support.*`:

| Previous module | Current module |
| --- | --- |
| `Certificates.Artifacts`, `.ArtifactContracts`, `.ArtifactPrimitives` | `Certificate.Witnesses.ArtifactData`, `Certificate.Artifacts.Contracts`, `.Primitives` |
| `Certificates.Scan`, `.ScanPredicate` | `Certificate.Witnesses.Analytic` (certificate), `Certificate.Artifacts.ScanWitness` (predicate) |
| `Certificates.AnalyticEnclosures`, `.AnalyticEvidencePredicates` | `Verification.Support.Enclosures`, `Certificate.Analytic.EvidencePredicates` |
| `Certificates.AnalyticEvidence`, `.AnalyticRank` | `Certificate.Witnesses.Analytic` |
| `Certificates.Enclosures`, `.NumericalData`, `.NumericalContracts` | `Numerics.Intervals`, `Certificate.Witnesses.InputData`, `Certificate.Numerical.Payloads` |
| `Certificates.NumericalRanks`, `.NumericalRankContracts`, `.PrecisionPolicy` | `Certificate.Witnesses.ArtifactData`, `Certificate.Numerical.RankContracts`, `Numerics.InputData` |
| `Certificates.AlgebraicRank`, `.CurveWitness`, `.DegreeTwoIsogeny` | `Verification.Support.AlgebraicRank`, `Verification.Support.CurveProofs`, `Verification.Support.Isogenies` |
| `Certificates.IntegralPointCount`, `.IntegralXSupport` | `Certificate.Witnesses.Algebraic`, `Certificate.Witnesses.InputData` |
| `Certificates.PointFacts`, `.RationalInvariants`, `.Regulator` | `Verification.Support.Points`, `Certificate.Witnesses.Invariants`, `Certificate.Witnesses.Algebraic` |
| `Certificates.SpecialValue`, `.TorsionFacts`, `.Transcripts`, `.WeierstrassInstances` | `Certificate.Witnesses.Analytic`, `Verification.Support.Torsion`, `Certificate.Witnesses.InputData`, `Upstream.WeierstrassInstances` |

Backend files formerly in `VerifiedLmfdb.Certification/` are now in
`VerifiedLmfdb.Verification/`; their declarations remain in the
`VerifiedLmfdb.Certification` namespace. `VerifiedLmfdb.Certificates` remains as
a single-file compatibility umbrella. There is no `Certificates/` or
`Certification/` source directory. `VerifiedLmfdb.Certificate.Witnesses` and
`VerifiedLmfdb.Tactic.CertifyEC` are the canonical data and command entrypoints.

Group G2 of the [Certificate audit](https://github.com/khwilson/verified-lcalc/issues/130)
moves the fact builders and the artifact checker as follows. Declaration names,
namespaces, statements and proofs are unchanged.

| Previous module | Current module |
| --- | --- |
| `Certificate.AnalyticFacts` | `Verification.Support.Analytic` |
| `Certificate.ArithmeticFacts` | `Verification.Support.Arithmetic` |
| `Certificate.CheckedElliptic` | `Verification.Support.CheckedElliptic` |
| `Certificate.EllipticWitness` | `Verification.Support.EllipticWitness` |
| `Certificate.SerreInvariants` | `Verification.Support.SerreInvariants` |
| `Certificate.Analytic.BSDQuotient` | `Verification.Support.BSDQuotient` |
| loose `VerifiedLmfdb.Certificate` | `Verification.ArtifactCheck` |

This removes the remaining `Certificate` imports of `Verification`. Later groups
G3–G5 split theorem/specification modules and moved numerical primitives and
general mathematics. The lightweight umbrella re-exports none of the G2 builders.
The import audit checks all seven, alongside the seven G1 helpers.

After rebasing an open branch, reapply the paths with:

```bash
uv run --locked verified-lmfdb lean move-certificate-builders
```

The command refuses conflicting old/new files and is safe to rerun after the move.
It rewrites tracked source and configuration references while keeping mathematical
names and historical migration tables intact.

## Which definitions the checked fields need

The raw `EllipticWitness` uses Mathlib and other witness records. The
checked `EllipticCertificate` also uses TauCeti's integral points,
regulator, reduction symbols and Tamagawa numbers. For example, a checked
local reduction row identifies its signed trace with TauCeti's
`(e.baseChange (ZMod p)).frobeniusTrace`. Its checker proves the equality
from the integer computation.

Some checked fields refer to project definitions. For example, a conditional
analytic rank quantifies over a modular realization with coefficient, conductor and
root-number compatibility. Central-value and derivative payloads record the
exact coefficient list, interval computations and error bounds that the
verifier checked. Their field types name those definitions so clients can
recover the full statements. See the [arithmetic realization](../VerifiedLmfdb/EllipticCurve/Modularity/ArithmeticRealizationData.lean),
[finite payloads](../VerifiedLmfdb/Certificate/Numerical/Payloads.lean)
and [TauCeti roadmap](TAUCETI_ROADMAP.md).

## Predicates, computations and theorems

A witness field may ask for a proof of a proposition. Give the proof where the
witness is constructed. Put named predicates, derived instances, constructors
implemented as functions, verification code, and theorems outside the witness
directory. For example, the [torsion checker](../VerifiedLmfdb/Verification/TorsionBoundFacts.lean)
constructs evidence about the actual rational torsion subgroup, and the
[special-value checker](../VerifiedLmfdb/Verification/SpecialValue.lean)
turns derivative enclosures into an error bound for the reported coefficient.

The `VerifiedLmfdb.Certificates` umbrella remains available for existing
consumers. It no longer re-exports the seven fact helpers that moved to
`VerifiedLmfdb.Verification.Support` (`AlgebraicRank`, `CurveProofs`,
`ExtensionData`, `Isogenies`, `Points`, `Torsion` and `TorsionPresentation`);
modules that use them import them directly, as the
[helper consumer](../tests/consumers/VerificationSupportHelpers.lean) does.
The [layout audit](../tests/consumers/WitnessLayout.lean) parses every witness file with Lean and checks where the main types are defined.
The [import audit](../tests/consumers/CertificateContracts.lean) exercises the
lightweight compatibility API, and the [projection tests](../tests/consumers/CertificateCompatibility.lean)
check existing downstream proofs.

The G3 proof companions now live in `Verification.Support`: `Enclosures`,
`Evidence`, `ArtifactContracts` and `SerreRecipe`. Specification terms stay in
`Certificate.Analytic.EvidencePredicates`, `Certificate.Artifacts.Contracts` and
`Certificate.SerreInvariantSpecs`. The contract umbrella exports the enclosure
predicates and scan witness, while callers of the soundness theorems import the
proof companions explicitly. The [companion consumer](../tests/consumers/CertificateProofCompanions.lean)
checks these interfaces, and the contract import audit excludes all four companions.
After rebasing an open branch, run `verified-lmfdb lean move-proof-companions`
to repeat the split and import updates; edited split boundaries require reconciliation.

G4 moves the shared `Box` and `PrecisionPolicy` types into `Numerics.InputData`,
re-exported by the witness inputs. Numerical checks and coefficient computation
live in `Numerics.Intervals`, `Numerics.Precision` and `Numerics.CoefficientDefinitions`.
`Box.Contains` lives in `Numerics.BoxPredicates`; its two generic zero/nonzero
soundness lemmas live in `Numerics.BoxSound`. The finite `Witness.sound` theorem
stays in `Verification.Support.Enclosures`. Declaration names and proof bodies
are unchanged. The [numerical consumer](../tests/consumers/NumericalPrimitives.lean)
checks type provenance, axiom dependencies and the absence of Certificate from
these numerical import closures. Reapply this stage with
`verified-lmfdb lean move-numerical-primitives` after rebasing an open branch.

G5 places the general integral adelic group, reductions and their proofs in
`Upstream.AdelicImages`, and curve-equation representation/equality instances in
`Upstream.WeierstrassInstances`. Their original project MIT license is explicit
at the file level. Catalogue formatters/reference tables remain in Certificate;
Fact projections now live in `Verification.Support.GaloisImage`. Ordinary witness
signatures import the general mathematics directly, and generated Galois proofs
intentionally re-export its reduction API. The
[adelic consumer](../tests/consumers/AdelicInfrastructure.lean) checks provenance,
standard axiom dependencies and independence from Certificate/Verification/Tactic.
Reapply this stage with `verified-lmfdb lean move-adelic-infrastructure` after rebasing.

G6 deletes the six compatibility shims `Artifacts.Data`, `Numerical.Outputs`,
`Numerical.RankData`, `Support.Regulator`, `Support.SpecialValue` and
`Support.Transcripts` under Certificate. Import their canonical dependencies in
the table above instead. Derived instances remain available in their original
namespaces; the four suffixed `Numerical.RankData` aliases are removed. The data
umbrella still re-exports no Verification helpers, and the imported contract
consumer rejects the removed modules and aliases. Reapply this stage with
`verified-lmfdb lean remove-certificate-shims` after rebasing an open branch.

G7's [source-boundary consumer](../tests/consumers/CertificateSourceBoundary.lean)
parses every Certificate source, including opt-in and unimported files. It accepts
data/type/Prop declarations plus the 19 exact D1 specification declarations, and
rejects proof/helper implementations and executable command syntax. The source
scan checks ordinary data defaults, standard derivations and proof-free specification
bodies, and compares specification result-type syntax without source positions.
Imported declaration provenance and proof-valued result checks are separate, so
a source-level proof replacement is rejected even with stale compiled imports.
Value bodies are also elaborated afresh in their source namespace, open declarations,
scoped variables and universes. Typed term information rejects explicit proof
construction and local function bindings, including term-mode proofs hidden in
data/Prop results. Supplied proof variables/fields remain usable. The existing
reduction predicate's two local class adapters and the matrix input projection
are narrowly identified; generated inference and display-only name references
are distinguished from source implementations. Temporary environments and info
state are restored, and missing/incomplete value information is rejected.
Positive/negative fixtures use the same classifier. The audit is registered in
the regression library and replayed fresh by `make test-lean`, so a new source
cannot hide behind a cached consumer. `WitnessLayout` retains its stronger field,
constructor, import and axiom checks. This does not complete #131 or #149.

## Companion imports

The strict witness audit kept the nine subject files and all 123 witness
structures at that revision and reduced its production modules from 202 to
199. The direct imports below moved to existing companions. Declaration names
stay the same.

| Previous module | Current module |
| --- | --- |
| `VerifiedLmfdb.EllipticCurve.CremonaLabel` | `VerifiedLmfdb.EllipticCurve.LmfdbLabel` |
| `VerifiedLmfdb.Verification.CremonaSingleton` | `VerifiedLmfdb.Verification.LmfdbCatalogue` |
| `VerifiedLmfdb.Verification.IntrinsicTorsion` | `VerifiedLmfdb.Verification.TorsionBoundFacts` |
| `VerifiedLmfdb.Verification.TraceHash` | `VerifiedLmfdb.Verification.CurveData` |

The local row checks later moved `Certificate.LocalInvariantSpecs` into
`Verification.StoredInvariants`. This removed one module from the verifier's
import closure, with the raw witness and finite-prime imports unchanged.

The receiving modules already imported every dependency of the moved
declarations. The standalone internal trace-hash command helper inherits 37
dependencies of `Verification.CurveData` that the public command already loads.
The public command adds one local module and loses three; the standalone raw
witness imports the same modules. These counts follow source imports at the
pinned dependencies and include ordinary and public edges.

`Certificate.InvariantSpecs` contains the integer abc product shared by its witness and
verifier. It also names the modified Szpiro numerator for the checker, while the checked field
exposes the explicit c-invariant formula for direct rewriting. The
Kodaira and adelic specifications own the branching on optional data.
The compiler-backed layout audit checks declaration and field documentation
and rejects inline pattern matches, conditional branches, and tactic proof
bodies. Proof fields still state the mathematical propositions and may name
their companion specifications. Ordinary aggregate constructors are audited
for standard Lean axioms, and the opt-in constructors have a separate audit
for the authorized modularity dependency.
