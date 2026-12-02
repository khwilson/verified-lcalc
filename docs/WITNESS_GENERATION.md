# Generating witnesses from LMFDB data

LMFDB stores claims: a rank, a regulator, a Kodaira symbol, a list of Galois image
labels. The checker needs evidence for them: a Tate transcript, a quadrature
recipe, a factorization with primality proofs. LMFDB discards most of that evidence.
This document plans how we regenerate it, what we cannot regenerate, and how
generation stays outside the trusted base.

Status: plan for review. Nothing here changes the checker or any theorem.

## Constraints

These come from `AGENTS.md` and the existing producer, and the plan does not relax them.

- `certify_ec` only verifies supplied witnesses. It never searches, calls Python,
  or reads LMFDB. A generator is untrusted: a wrong witness is rejected, never
  accepted.
- Python may download data and orchestrate. It does not certify mathematics, and the
  mathematical algorithms stay in Lean.
- Never use expected LMFDB ranks to construct witnesses. Reference data and
  arithmetic-only results must not become analytic ranks.
- An absent witness is an absent optional field, not a guessed one.

## What exists today

- `scripts/capture_lmfdb_fixture.py` captures the native response of eight tables with
  a provenance manifest, and replays it into a joined format.
- `scripts/produce_ec_witness.py` checks the row joins, calls the Lean proposer
  `benchmarks/ProduceECWitnesses.lean`, runs `certify_ec` on the result, and writes the
  witness only after verification. Its report gives a status and reason per field.
- The proposer already generates minimality, the abc factorization, torsion bounds and
  point orders, Tate data, and Tamagawa factors, plus a central-value or first-derivative
  enclosure for the rank search.
- `docs/roadmaps/lmfdb-producer-next-steps.json` records, for each of the 101
  table-qualified columns, what the producer must supply next.

The plan below organizes that existing work by what evidence LMFDB kept, and says what
is missing.

## What LMFDB keeps and discards

I grouped the 101 columns by the sentence in `lmfdb-producer-next-steps.json`. The
grouping is mine, from reading those sentences, and I have not audited each column.

| Class | Evidence needed | LMFDB keeps | LMFDB discards | Example knowls |
| --- | --- | --- | --- | --- |
| 1. Recomputable from the equation | Exact arithmetic transcripts | The claim (Kodaira symbol, `c_p`, `ord_p(Δ)`, `a_p`, torsion) | The Tate substitution and chain, the minimality witness, the point orders | discriminant, minimal model, bad primes, Kodaira, Tamagawa, local root number, `a_p` / `a_n`, torsion |
| 2. Recomputable with a numerical recipe | Interval enclosures at chosen precision | A decimal to some digits | Truncation, quadrature and precision parameters, and the enclosure | real period, special value, analytic rank, Faltings height, abc quality, Szpiro ratio, regulator given a basis |
| 3. Claim and data stored, proof discarded | Exhaustion, independence, transport | The generators, the points, the class matrix, image labels | Saturation, abscissa exhaustion, explicit isogenies, image generators in `GL₂(ℤ/m)`, exhaustion theorems | `gens`, `integral_points`, `isogeny_matrix`, `class_size`, Galois images, modular degree |
| 4. Needs a search with no stored hint | A bound proved by an independent algorithm | The value only | Everything | exact rank upper bound (descent), minimal twist optimality, CM exclusion, Sha |

The class decides how generation works, and what we can promise.

## Pipeline

1. Capture and replay: unchanged.
2. Join and validate rows: unchanged.
3. Plan. Order the knowls by the prerequisite graph in
   `web/certificates/field-dependency-roadmap.json`. Minimality comes before local data,
   local data before conductor, conductor before `a_p`.
4. Generate. One generator per knowl, `Row → Context → Except Failure Witness`, where
   `Witness` is that knowl's Witness structure from the knowl-keyed design
   ([KNOWL_KEYED_CERTIFICATE.md](KNOWL_KEYED_CERTIFICATE.md)). A generator can read the
   witnesses its prerequisites produced.
5. Verify with `certify_ec`. Unchanged.
6. Report. Each knowl ends in exactly one status: `verified`, `generation_failed` (with a
   reason), `rejected_by_checker`, `not_attempted` (missing prerequisite or no generator
   yet) or `claim_only` (class 4 with no certificate theory).

A partial result is a valid certificate: the failed knowls are absent optional fields.

## Strategy per class

### Class 1: transcripts

These are the cheap wins and mostly exist already. A generator is the checker's own
algorithm run in search mode: Tate's algorithm yields the transcript, point
counting with a certified point order yields `a_p`. Reusing the proved function means
generator and checker cannot drift apart.

- Discriminant: factor `Δ`. The witness carries the prime list, the exponents and a
  primality proof for each prime. LMFDB's `bad_primes` is a hint for the candidate list,
  and the checker multiplies the full product, so a wrong hint only costs time. For
  large primes we need a primality certificate (Pratt or similar) or a decidable bound.
  The repo currently reflects Mathlib's decidable primality predicate
  (`EllipticCurve/Arithmetic.lean`), and I found no Pratt-style certificate code, so I
  do not know how large a prime it can handle. See the open decisions.
- `a_p` and `a_n`: find a point, compute its order, then isolate the Hasse count
  (`SparsePointCount.lean`). Cost is cheap per prime, and the checker's kernel time for
  hundreds of primes is the real cost.
- Additive primes need the full residue tests. These are the dense part of the
  transcripts.

### Class 2: numerical recipes

The witness is a recipe the checker re-runs, not the answer: precision, truncation and
subdivision parameters. The generator searches for parameters that make the checker's
enclosure tight enough, by raising the precision until the interval reaches the target
digits or excludes zero. LMFDB's decimal is used afterwards, to compare, and never to
choose the enclosure.

- Analytic rank: try derivative order 0, then 1, in ascending order, blind to the LMFDB
  value. Orders two and above stay `not_attempted` until the higher derivative
  evaluators, a strict gap and next nonvanishing exist (`AGENTS.md`).
- Regulator and heights need a proved basis (class 3). Without one, only the empty-basis
  case is generated.
- Parameter search runs in Lean against the checker's functions, so a successful search is
  already a successful check, up to kernel versus compiled differences.

### Class 3: rebuilding discarded proofs

The data is there and the proof is not. Some of it is regenerable:

- Isogenies: build the explicit maps with Vélu from the rational torsion subgroups.
  Proving the class is exhausted needs a bound on isogeny degrees plus a check for each
  prime. That is heavy, so class size and the matrix stay `claim_only` until the
  exhaustion theorem exists.
- Generators: the checker already proves each submitted point is on the curve. Saturation
  and independence need separate evidence.
- Integral points: replay the listed fibers. Upgrading a lower bound to an exact count
  needs an abscissa exhaustion proof.
- Galois images: generating `GL₂` generators, kernel containment and minimal level is a
  research-grade task. Plan it last.

### Class 4: independent search

Descent, twist minimality and CM exclusion have no stored hint. These are not
generation problems until the corresponding theory exists. They stay `claim_only`.
Their data is still useful as a comparison after the fact.

## Hints and trust

- A LMFDB value may select among candidates: which primes to try, which model, which
  class member. It may not be copied into a witness field that the checker accepts as
  evidence for that same value.
- Analytic rank and order-of-vanishing hints are banned from generation entirely.
- Each witness records provenance: `row` (derived from a named column), `computed` (our
  Lean code), or `oracle` (an external tool with its name, version and command).
- Mutation tests: corrupt one LMFDB value and run the producer. The knowl must end as
  `generation_failed` or `rejected_by_checker`, never `verified`.

## Where the code lives

- Generators are Lean. The search reuses the checker's own functions and returns
  `Except Failure Witness`.
- Python captures, replays, schedules, and calls the Lean executable.
- Proposal: move the generators from `benchmarks/` to `Tactic/Produce/`, with an
  executable alongside `certify_ec`. `Certificate/` and `Verification/` never import
  them. This is an open decision, since the six-folder layout has no home for untrusted
  search code.

## Phases

Each phase is its own PR, and each leaves `certify_ec` unchanged.

1. Status schema and generator registry keyed by knowl. This waits for the Witness
   structures from the knowl-keyed migration. Until then, extend the current producer.
2. Close class 1. List every class 1 knowl, compare against what the producer generates,
   and fill the gaps. Primality certificates for large discriminant factors are part of
   this.
3. Class 2 parameter search, with a precision schedule per knowl and recorded timings.
4. Oracle-assisted generators (see decision 1), for Vélu isogenies and descent hints.
5. Class 3 exhaustion and class 4 as the matching theory lands.

## Acceptance

- Per-knowl coverage on the 10,000-curve dataset snapshot: the fraction `verified`,
  `generation_failed`, `not_attempted` and `claim_only`, as a report.
- Time per curve and per knowl, so regressions show up.
- The ten CI curves generate end to end in CI, with no witness derived from its own
  claim.
- The mutation test above passes for every knowl that has a generator.

## Open decisions

1. External oracles. May PARI, Sage or Magma act as untrusted hint sources, with
   provenance recorded? `AGENTS.md` lets Python orchestrate, and keeps the mathematics in
   Lean. An oracle only proposes, and the checker verifies, but it is a policy call.
2. Home for generators: `Tactic/Produce/` or elsewhere.
3. Large-prime primality: Pratt certificates in the witness, or a decidable bound with a
   fallback to `claim_only`.
4. Whether to check in generated witnesses. Bulk proof corpora were retired, so the
   proposal is to regenerate on demand and keep only the ten CI curves.
5. Whether a partial certificate is the default outcome, or an `--all-or-nothing` flag.
