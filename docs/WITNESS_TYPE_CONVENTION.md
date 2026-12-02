# Witness type convention: one type per LMFDB knowl

Every checked fact in `EllipticCertificate` that corresponds to an LMFDB knowl
has exactly one witness structure. This replaces anonymous subtypes such as
`{ d : ℕ // P d }` and the mixture of `correct`, `valid`, `contains` and
`within_error` proof fields.

## Rules

1. **One type per knowl.** Where LMFDB defines a knowl for a displayed invariant,
   the certificate has one structure for it. Columns that share the knowl are
   fields of that structure. Two types for one knowl are merged.
2. **Name.** The type is the knowl id in upper camel case without the `ec.` or
   `ec.q.` prefix, followed by `Fact`: `ec.q.kodaira_symbol` is
   `KodairaSymbolFact`. Its docstring starts with ``LMFDB knowl `ec.…` ``.
3. **Columns without a knowl** get a type named after the column. These are not
   reassigned to a knowl without a source.
4. **Shape.** Data fields come first and a single `correct : Prop` field comes
   last. It states the mathematical conclusion about the actual curve. Enclosures
   keep the reported value and the explicit error as data fields.
5. **Absent evidence** is `Option` of the structure. Partial evidence keeps its
   membership or bound type, as required by `AGENTS.md`.
6. **Documentation.** Every field is documented, and the docstring says what
   `correct` concludes and under which prerequisites.

The generated theorems `Name.<check>` keep their statements. Only the
certificate structures change, so consumers of those theorems are unaffected.

## Source of knowl ids

Knowl ids come from the LMFDB curve page template
[`ec-curve.html`](https://github.com/LMFDB/lmfdb/blob/a0c7fdc3b7ab1d7f11d324242e4707896c5b3529/lmfdb/elliptic_curves/templates/ec-curve.html)
at the revision used by the [EC/Q roadmap](roadmaps/LMFDB_Q_CERTIFICATION.md).
Other LMFDB templates, such as the isogeny class and search pages, are not yet
mapped. Where the template shows several columns under one knowl, the mapping
below is the project's reading and is open to review.

## Mapping

| Knowl | Type | Columns | Status |
| --- | --- | --- | --- |
| `ec.discriminant` | `DiscriminantFact` | `absD` | Converted. The signed discriminant is still in `RationalInvariantFacts`. |
| `ec.semistable` | `SemistableFact` | `semistable` | Converted. |
| `ec.bad_reduction` | `BadReductionFact` | `bad_primes`, `num_bad_primes` | Pending. Two subtype fields. |
| `ec.q.tamagawa_numbers` | `TamagawaNumbersFact` | `tamagawa_number` | Pending. Currently `LocalTamagawaFact`. |
| `ec.tamagawa_number` | `TamagawaNumberFact` | `tamagawa_product` | Pending. Currently `TamagawaProductFact`. |
| `ec.q.kodaira_symbol` | `KodairaSymbolFact` | `kodaira_symbol` | Pending. Merge `LocalKodairaFact` and `LocalKodairaSymbolFact`. |
| `ec.q.reduction_type` | `ReductionTypeFact` | `reduction_type` | Pending. Currently inside `LocalReductionClaim.Spec`. |
| `ec.discriminant_valuation` | `DiscriminantValuationFact` | `discriminant_valuation` | Pending. |
| `ec.j_invariant_denominator_valuation` | `JInvariantDenominatorValuationFact` | `j_denominator_valuation` | Pending. |
| `ec.conductor_valuation` | `ConductorValuationFact` | `conductor_valuation` | Pending. |
| `ec.local_root_number` | `LocalRootNumberFact` | `root_number` | Pending rename. Already one structure. |
| `ec.q.conductor` | `ConductorFact` | `conductor` | Pending. |
| none | `SquarefreeDiscriminantFact` | `squarefree_disc` | Converted. No knowl on the curve page. |
| none | `PotentialGoodReductionFact` | `potential_good_reduction` | Converted. No knowl on the curve page. |
| none | `PrimeCoefficientsFact` | `aplist` | Converted. No knowl on the curve page. |
| none | `DirichletCoefficientsFact` | `anlist` | Converted. No knowl on the curve page. |

Rows for the Galois image, p-adic, torsion, period and class data are added as
those witness files are converted. Columns without a knowl in the template, such
as `squarefree_disc`, `potential_good_reduction`, `aplist` and `anlist`, keep
column-named types.
