# Generating witnesses from LMFDB data

LMFDB stores claims: a rank, a regulator, a Kodaira symbol, a list of Galois image
labels. The checker needs evidence for them: a Tate transcript, a quadrature
recipe, a factorization with primality proofs. LMFDB discards most of that evidence.
This document plans how we regenerate it, what we cannot regenerate, and how
generation stays outside the trusted base.

The generators described below use the existing Lean checker and its published proof routes.

## Constraints

These come from `AGENTS.md` and the existing producer, and the plan does not relax them.

- `certify_ec` only verifies supplied witnesses. It never searches, calls Python,
  or reads LMFDB. A generator is untrusted: a wrong witness is rejected, never
  accepted.
- Python may download data and orchestrate, and (decided 2026-12-02) it hosts the
  generators. It does not certify mathematics: the checker and every theorem stay in
  Lean, and a generator only proposes.
- Never use expected LMFDB ranks to construct witnesses. Reference data and
  arithmetic-only results must not become analytic ranks.
- An absent witness is an absent optional field, not a guessed one.

## What exists today

- `verified-lmfdb lmfdb capture` captures the native response of eight tables with
  a provenance manifest, and `verified-lmfdb lmfdb replay` replays it into a joined
  format.
- `verified-lmfdb produce class-one` proposes class 1 witnesses from each curve's integral
  equation. It calls `certify_ec`, checks for the expected typed certificate projections, and
  compares supplied LMFDB values after verification.
- `verified-lmfdb produce class-two` proposes analytic order zero or one, the leading Taylor
  coefficient and abc quality. For sign minus one, the proposer can search shorter
  quadrature intervals with several grid densities. Lean checks the tail bound and
  requires an enclosure that excludes zero before publication.
- `verified-lmfdb produce ec-witness` checks native row joins and treats supplied values
  as assertions. It uses the same Python arithmetic proposals. The remaining Lean benchmark
  proposes abc factorization and central-value or first-derivative enclosures for rank search.
- `docs/roadmaps/lmfdb-producer-next-steps.json` records, for each of the 101
  table-qualified columns, what the producer must supply next.

The plan below organizes that existing work by what evidence LMFDB kept, and says what
is missing.

## Run the first knowl generator

Use the pinned `cypari2` 2.2.9 wheels on macOS 15+ and Linux. The wheels bundle
PARI 2.19.1 and the generator checks both loaded versions. The lockfile records
the wheel hashes. CI uses the wheel-only install so a suitable prebuilt wheel
loads the same PARI release across platforms. See the
[cypari2 release files](https://pypi.org/project/cypari2/2.2.9/#files) and the
[PARI release](https://pari.math.u-bordeaux.fr/download.html).

```bash
uv run --locked --extra pari --no-build-package cypari2 verified-lmfdb \
  produce knowl ec.j_invariant tests/fixtures/lmfdb/112.a2.json \
  --output /tmp/112.a2-j.json
```

Build the checker with `make certificates` before running the generator locally.
The JSON input supplies the five integral a-invariants. PARI proposes the exact
j-invariant independently of the LMFDB claim. The producer retains the original
curve equation for verification. The command publishes the witness
only after Lean checks the typed `jInvariant` Fact. It writes a per-knowl status
report to stdout. The report compares any supplied reference value exactly after
verification and records agreement or a mismatch. `make test-lmfdb-ci` covers
valid input, an altered reference
claim, and a corrupted proposed invariant.

The discriminant generator runs without the PARI extra.

```bash
uv run --locked verified-lmfdb produce knowl ec.discriminant \
  tests/fixtures/lmfdb/112.a2.json --output /tmp/112.a2-discriminant.json
```

`produce knowl ec.q.integral_points` can generate an empty integral-point witness
from the equation alone. It searches for a congruence obstruction modulo 2, 3 or 4
and saves the witness after Lean publishes `certificate.integralPoints.complete`.
The generator records `not_attempted` if all three rings admit an affine solution.

## Generate and verify a class 1 batch

```bash
uv run --locked --extra pari --no-build-package cypari2 verified-lmfdb \
  produce class-one tests/fixtures/lmfdb/112.a2.json tests/fixtures/lmfdb/288.a1.json \
  --output-dir /tmp/verified-class-one
```

Inputs may be flat curve rows, existing checked fixtures or joined captures. Only the five
integral a-invariants go to the proposers. The optional `--ap-count` and `--an-count` arguments
control the requested coefficient ranges. The command writes one verified witness per curve
using its input basename, plus a JSON report on stdout. The batch rejects output paths that
alias any input. The verifier binds every proposal to the submitted equation and uses its own
field and proof requirements for each knowl.

Each knowl lists the outcome and the proposer provenance. When a candidate fails, the
producer isolates it, leaves its dependent knowls absent, and publishes the independently
verified fields. Malformed reference values are reported as invalid while the batch continues.
The summary includes the checker rejection rate with denominator equal to verified plus
rejected candidates.

For the ten CI curves the existing checker can prove local discriminant and j-denominator
valuations, reduction type, conductor valuations and arithmetic local signs. The JSON
Kodaira route can verify exact multiplicative indices. Additive exact codes and unsupported
Tamagawa factors appear as omitted primes. Exact rational torsion uses a checked good-reduction
bound and verified point orders or a checked two-generator presentation. If that bound is
larger than the proposed order, the bound and any checked point orders remain available.
The JSON Tamagawa-product verifier can use either the all-I₁ route or a complete
roster of checked local factors.

## What LMFDB keeps and discards

I grouped the 101 columns by the sentence in `lmfdb-producer-next-steps.json`. The
grouping is mine, from reading those sentences, and I have not audited each column.

| Class | Evidence needed | LMFDB keeps | LMFDB discards | Example knowls |
| --- | --- | --- | --- | --- |
| 1. Recomputable from the equation | Exact arithmetic transcripts | The claim (Kodaira symbol, `c_p`, `ord_p(Δ)`, `a_p`, torsion) | The Tate substitution and chain, the minimality witness, the point orders | discriminant, minimal model, bad primes, Kodaira, Tamagawa, local root number, `a_p` / `a_n`, torsion |
| 2. Recomputable with a numerical recipe | Interval enclosures at chosen precision | A decimal to some digits | Truncation, quadrature and precision parameters, and the enclosure | real period, special value, analytic rank, Faltings height, abc quality, Szpiro ratio, regulator given a basis, the analytic BSD quotient enclosure `sha_an` |
| 3. Claim and data stored, proof discarded | Exhaustion, independence, transport | The generators, the points, the class matrix, image labels | Saturation, abscissa exhaustion, explicit isogenies, image generators in `GL₂(ℤ/m)`, exhaustion theorems | `gens`, `integral_points`, `isogeny_matrix`, `class_size`, Galois images, modular degree |
| 4. Needs a search with no stored hint | A bound proved by an independent algorithm | The value only | Everything | exact rank upper bound (descent), minimal twist optimality, CM exclusion, the order of the Tate–Shafarevich group |

The class decides how generation works, and what we can promise.

## Pipeline

1. Capture and replay: unchanged.
2. Join and validate rows: unchanged.
3. Plan. Choose the target knowls and eligible generation routes for this run.
   Order selected routes by their prerequisites, using the graph in
   `web/certificates/field-dependency-roadmap.json`.
   Reuse available prerequisite evidence. Minimality comes before local data.
   The `a_p` route needs local minimality and the coefficient evidence. It does not need a
   global conductor certificate. The conductor claim is a separate route that needs the
   local reduction transcripts and a modular realization.
4. Generate. Select a generation route for the requested Fact. Pass its checked Facts and
   prerequisite witnesses as separate inputs. A generator returns a candidate witness in
   the encoding accepted by its Lean verifier, or a reason generation could not finish.
   Reuse a prerequisite across routes when it concerns the same inputs.
5. Verify with `certify_ec`. Dispatch on the supplied witness or proof attachment,
   run the corresponding Lean verifier, and publish the checked Fact.
6. Report. Each requested knowl ends in exactly one status: `verified`, `generation_failed` (with a
   reason), `rejected_by_checker`, `not_attempted` (route excluded, missing prerequisite,
   no generator yet, or a required Lean proof attachment) or `claim_only` (no
   certificate theory yet: class 4, and the class 3 cases listed there).

`verified` means the typed per-knowl certificate field is present in the `certify_ec`
output. A command that succeeds while omitting the field is not `verified`.

### JSON-only routes and routes that need Lean proof attachments

A JSON-only generator can feed only the routes the checker accepts from JSON. Some
routes currently require a Lean proof attached with `with_proofs`. For example, the trace
hash needs `IntegralCurveProofs.traceHashCoefficients`, which identifies the complete
coefficient list at the prescribed primes
([CERTIFY_EC.md](CERTIFY_EC.md#check-a-rational-trace-fingerprint)). The Cremona singleton
labels need `IntegralCurveProofs.cremonaSingleton` in the same way. Such a route is
`not_attempted` with the reason `needs_lean_proof_attachment`, until a finite witness
format and a soundness theorem exist. The first step of phase 2 is to list which class 1
routes are JSON-only today.

### Class 1 route inventory

The following inventory describes checker input, independent of which proposer
currently supplies it. Conditions come from the current JSON reader, field
catalogue, and checked fixture library.

| Group | JSON route | Scope |
| --- | --- | --- |
| Equation and discriminant | `ainvs`, `minimality`, `absD`, `signD` | The sign is for the submitted equation. Absolute minimal discriminant requires verified global minimality. The Python proposer now factors the absolute discriminant of the supplied equation, without reading the LMFDB discriminant or its reported bad primes. |
| Bad primes and squarefreeness | `bad_primes`, `num_bad_primes`, `squarefree_disc` with `minimality` | The shared repeated prime list must pass primality, full-product, and local minimality checks. |
| Tate, local reduction and Tamagawa | `local_data` with `at_two` and `at_three`, `local_invariants`, or `terminal_tamagawa` | Terminal rows carry a variable change, exact Kodaira symbol and residue evidence. A checked `bad_primes` roster gives the complete typed rows and can support a `tamagawa_product` report. |
| Conductor and root numbers | `conductor`, `global_root_number`, and local rows with `minimality` and applicable `local_data` | Uses the current arithmetic verification routes and the documented modularity assumption where required. |
| Euler coefficients | `ap` or `aplist`, and `anlist` | Prime coefficients require checked local minimality at the supplied indices. The full Dirichlet prefix uses the relevant coefficient and local-factor prerequisites. The native `trace_hash` is a separate proof-attachment route. |
| Torsion and point orders | `torsion_bound`, `torsion_generators`, `torsion_generator_orders`, `torsion`, and `torsion_structure` | Membership, exact point order and divisibility bounds are separate conclusions. An exact group result requires a matching checked bound and sufficient generating evidence. |
| Exceptional Serre triples | `serre_invariants` with `minimality` | The generator uses the discriminant's prime exponents on semistable equations with good reduction at 2. Lean checks completeness for the arithmetic Serre recipe. |
| Trace hash and Cremona singleton label | Proof attachment | The single-knowl producer reports `not_attempted` with `needs_lean_proof_attachment` for these routes. |

A partial result is a valid certificate: the failed knowls are absent optional fields.

## Strategy per class

### Class 1: transcripts

Python proposes wild Tate paths, tame Tamagawa translations, point counts and exact
point orders. The pinned PARI `ellglobalred`, `elllocalred`, `ellrootno` and `elltors`
routines propose the corresponding local values and generators. Lean verifies the
resulting JSON in the kernel.

This duplicates algorithms such as Tate's, once in PARI or Python and once in the Lean
checker. We accept that. The duplicate is the point of an untrusted generator, and the
risk is disagreement, which shows up as a checker rejection. The acceptance checks below
track the rejection rate, and every rejection is triaged as a bug in one side.

- Discriminant: the Python proposer computes `Δ` from the equation and supplies
  the factors of its absolute value with repetition. Lean checks primality, the
  full product, and local minimality at every factor. No stored discriminant,
  conductor, or bad-prime claim guides the proposal. For larger prime factors,
  see the optional primality certificate plan below.
- `a_p` and `a_n`: the checker already has a direct route. A JSON witness
  `"ap": [[p, a]]` is checked by `EllipticWitness.primeCoefficientsValid`, which runs
  `computeFrobeniusTrace` under a local-minimality condition
  (`VerifiedLmfdb/Verification/CurveData.lean`). The JSON-backed tests exercise good
  prime 97 and bad primes 11 and 37 (`tests/CertifyECData.lean`). This is the default
  route, and it also covers the supported bad primes.
- Sparse isolation is an optimization at good primes: find points, compute their orders,
  then isolate the Hasse count (`SparsePointCount.lean`). A single point order may fail
  to isolate the count. For `y² = x³ − x` over `F₃` there are four points, the Hasse
  interval contains the counts 1 to 7, and every affine point has order two, so 2, 4 and
  6 all remain possible. The generator then tries more points, and if no order isolates
  the count it uses the direct `"ap"` route. Failure is reserved for an unsupported
  minimality case, a resource limit, or a failed check. Per-prime cost is cheap, and the
  checker's kernel time for hundreds of primes is the real cost. The trace hash still
  needs its separate proof attachment (see above).
- Additive primes need the full residue tests. These are the dense part of the
  transcripts.

### Class 2: numerical recipes

```bash
uv run --locked --extra pari --no-build-package cypari2 verified-lmfdb \
  produce class-two tests/fixtures/lmfdb/112.a2.json \
  --output /tmp/112.a2-numerical.json
```

The command accepts a flat reference row or a joined capture. It gives the proposer
only the five integral coefficients. It writes a replayable `certify_ec` JSON
file once Lean emits at least one of the requested typed Facts. Independent abc
quality can still verify if the analytic route fails. The JSON report gives each
knowl's status and provenance, and compares supplied reference values to the checked output.
A decimal comparison reports whether the submitted value lies within the checked
error radius.

- **Analytic order.** PARI proposes the conductor and functional-equation sign
  from the equation. The existing arithmetic generator proposes global minimality
  and wild Tate paths. Sign +1 selects the central-value recipe and sign −1 the
  first-derivative recipe. At 53-bit dyadic precision, the generator uses the
  exponential decay from the conductor to choose truncation and quadrature
  parameters. It submits the coefficient prefix, enclosure and explicit tail,
  then Lean checks all values and exclusion of zero. The rank and special-value
  Facts each take an explicit `ArithmeticModularRealization`. The separate curve
  rank theorem supplies that realization via `ellipticModularity`. The search has a
  finite budget of 128 coefficients, cutoff 32 and 8 subdivisions per unit.
  An inconclusive search leaves analytic order absent. Orders two and above
  need higher derivative evaluators, a strict gap and a subsequent nonvanishing
  proof.
- **Higher Mellin moments.** `produce.mellin_derivative.generate_mellin_moment`
  proposes a dyadic grid and tail bound from checked conductor, root number
  and consecutive Dirichlet coefficients on the same equation. It checks
  the finite-prefix ratio at the first cell and chooses a cutoff from the
  lower bound on `2π/√N` within the supplied budget. A vanishing Fricke
  factor uses a minimal grid and a zero tail. Replay `dataclasses.asdict` of
  the returned schedule under `mellin_moment` alongside the original
  arithmetic evidence. Lean checks the real part of the scaled central
  Mellin derivative for that one order conditional on an explicit
  arithmetic modular realization. Rank upgrades require their own evidence.
- **Special value.** The witness gives an exact decimal center and a rational
  error radius covering the checked enclosure of the leading Taylor coefficient.
  The derivative recipe can yield a wide interval. The radius determines the
  precision established by the certificate.
- **Abc quality.** The generator factors the reduced abc product of `j/1728` up
  to `10^12`, estimates the ratio of logarithms, and proposes error `10^-12`.
  Lean checks the complete factorization and certifies the absolute error
  using its dyadic logarithm bounds. For `j = 0` or `1728` the value is undefined.
- **Real period.** The bulk proposer chooses the one-root or three-root
  bracket from the equation's discriminant sign. It submits a minimality
  transcript and a decimal center with an exact error that covers the
  outward-rounded AGM interval. Lean checks the bracket and interval through
  `RealPeriodFact`. Benchmark replay also checks the exact center and radius
  on that Fact before recording them in the SQLite knowl result. An
  inconclusive bracket, AGM schedule, or minimality proposal omits this route
  and allows independent routes to proceed.
- **Proof attachments.** Stable and unstable Faltings heights need `IntegralCurveProofs.periodGeometry`.
  For canonical heights, `produce.canonical_height.generate_canonical_height` proposes
  the Bézout identities and exact ordered doubles for `canonical_height_doubling`.
  The public checker uses the submitted `heights` and radii to check containment.
  The caller provides the exact equation, rational points, doubling counts and
  binary precision. The generator omits a proposal if the coordinates or traces
  exceed the JSON reader's limits. This route only requires point membership on the
  submitted curve.
  The analytic BSD quotient needs `IntegralCurveProofs.analyticSha` together
  with the corresponding period, leading coefficient, regulator and other BSD
  inputs. The regulator JSON route needs an independently checked algebraic
  rank of zero. A positive-rank regulator additionally needs a certified basis
  and determinant evidence. The producer reports the attachment-only routes as
  `not_attempted`.

#### Checker costs

The table records one warm-cache Lean v4.37.0-rc1 measurement on arm64 macOS
with the local two-thread cap. Lean's `#time certify_ec` times command
elaboration and kernel checking together, including the `decide +kernel`
reductions. It excludes imports, Python generation and, for attachment
examples, proofs supplied before the command.

| Recipe | Baseline fixture and measured command time | Generated witness replay |
| --- | --- | --- |
| Analytic order 0 | 11.a1 rank witness, 1 coefficient, 706 ms | 11.a1, 22 coefficients, 1,030 ms |
| Analytic order 1 | 37.a1 rank witness, 12 coefficients, 1 subdivision, cutoff 8, 1,030 ms | 37.a1, 24 coefficients and cutoff 12, 1,722 ms. 112.a2, 34 coefficients and cutoff 21, 2,765 ms. Both use 2 subdivisions per unit. |
| Special value | 11.a1 central and 37.a1 derivative witnesses with error 1, 883 ms and 1,018 ms | 11.a1, 868 ms. 37.a1, 1,931 ms. 112.a2, 2,692 ms. Each uses the rank recipe above. |
| Abc quality | 112.a2, 461 ms | 112.a2, 293 ms |
| Real period | `BSDPeriod.PeriodCertificate`, 181 ms with attachment | — |
| Faltings height | `SquarePeriod.Square32`, 379 ms with attachment | — |
| Regulator | `Curve27a3.ApproxRegulator`, 121 ms with exact algebraic rank zero attached | — |
| Analytic BSD quotient | `BSDSha.ShaCertificate`, 141 ms with period and rank-one enclosures supplied as hypotheses | — |

Replay the rank baselines from `data/witnesses/11a1.json` and
`data/witnesses/37a1.json`. For the special-value baselines add `special_value`
of `"0.25"` and `"0.30"` respectively, and `special_value_evidence` with error
`"1/1"`. The abc baseline uses only `ainvs`, `abc_quality` and
`abc_quality_evidence` from `tests/fixtures/lmfdb/112.a2.json`. For attachment
routes, prefix the named commands in `tests/VerifiedLmfdbTests/Fixtures/` with
`#time`. To time a generated JSON recipe, use
`#time certify_ec Recipe from_json "witness.json"` in an adjacent Lean file.
Drop the special-value fields to measure rank alone. Drop the abc fields to
measure the analytic route alone. For abc alone keep the same three fields
used for the abc baseline. Run with the normal local Lean lock.

The measured costs support the bounded Python schedule with one normal combined
replay. The producer only repeats checks to isolate a rejected proposal.

### Class 3: rebuilding discarded proofs

The data is there and the proof is not. Some of it is regenerable:

- Isogenies: build the explicit maps with Vélu. The kernel must be Galois stable, but it
  need not consist of rational points. On `y² = x³ − 2` the conjugate points
  `(0, ±√−2)` generate a stable subgroup of order three that gives a rational
  isogeny and contains no nonidentity rational point. So the generator works from
  kernel polynomials (Galois-stable factors of the division polynomials), not from
  rational torsion points. A factor only supplies candidate roots. The checker has to
  establish that they form a subgroup of the stated order before they are used as a
  kernel. PARI's `ellisomat` can return the isogenies; I have not checked the
  exact form of its output. Generation from rational points alone is only partial
  and must be labelled that way. Proving the class is exhausted needs a bound on isogeny degrees plus a check for each
  prime. That is heavy, so class size and the matrix stay `claim_only` until the
  exhaustion theorem exists.
- Generators: the checker already proves each submitted point is on the curve. Saturation
  and independence need separate evidence.
- Integral points: replay the listed fibers. Upgrading a lower bound to an exact count
  needs an abscissa exhaustion proof.
- Galois images: generating `GL₂` generators, kernel containment and minimal level is a
  research-grade task. Plan it last.

### Class 4: independent search

Descent, twist minimality, CM exclusion and the order of the Tate–Shafarevich group have
no stored hint. The analytic BSD quotient belongs to class 2. Its enclosure
uses the checked Taylor leading coefficient, full torsion order, period,
regulator and Tamagawa product. The exact group order and its prime support
need an independent BSD equality and a natural-centered radius below one.
The optional full BSD assumption supplies the equality at analytic order zero
or one. In the ordinary witness producer the exact cardinality remains a claim
that requires separate proof.

### Terminal Tate and Tamagawa witnesses

`generate_tamagawa_numbers` takes an equation and the projected complete
bad-prime roster that Lean verified for that equation. It proposes integral
translations of scale one through the Tate stages. The residue search is
bounded and any unresolved prime is omitted. A row carries the final change,
proposed Kodaira symbol and proposed factor. For nonsplit quadratics and
complete cubic lists it carries Bézout coefficients against the remainder of
`X^p - X` on the factor left after the supplied roots.

Pass the rows and the original flat minimality/roster witness to
`complete_tamagawa_replay` in `verified_lmfdb.produce.tate.tamagawa_product`.
It matches the saved equation and bad-prime list to the projected roster and
adds `terminal_tamagawa` and the product claim when the rows cover that roster
exactly. It also accepts previously saved rows for the same equation. Replay the bundle with `certify_ec` to obtain both
`Name.certificate.tamagawaNumbers` and `Name.certificate.tamagawaProduct`.
For partial coverage, replay the available `terminal_tamagawa` rows without a
`bad_primes` or `tamagawa_product` claim. The individual equalities are then
available through `Name.certificate.localTamagawaRows`.

## Hints and trust

- A LMFDB value may select among candidates: which primes to try, which model, which
  class member. It may not be copied into a witness field that the checker accepts as
  evidence for that same value.
- Analytic rank and order-of-vanishing hints are banned from generation entirely.
- Each witness records provenance: `row` (derived from a named column), `computed` (our
  Python code), or `oracle` (an external tool such as PARI, with its name, version and
  command).
- Two kinds of mutation test, which test different things:
  1. Mutate a reference value, for example the LMFDB rank. The independently generated
     evidence must be unchanged, and the comparison against the reference must report a
     mismatch. The witness never depends on the reference.
  2. Mutate the evidence in a generated witness. The checker must reject it, or the
     certificate must not contain the claimed fact.

## Generator and verifier routes

The unit of the interface is a route to a Fact. Each route names the Lean Fact it produces,
the Lean verifier and its accepted witness, the corresponding Python generator, the checked
Fact inputs, the prerequisite witness inputs, and the rule Python uses to select the route.
A knowl can expose more than one route. Shared preparation, such as factoring the
discriminant or isolating the roots of the two-division cubic, can serve several routes.

Start every witness-generation issue with an **Interface** section. For each route,
give its identifier and output Fact, the proposed `generate_*` signature and
return value, and the existing or proposed `verify*` signature. Label inputs as
checked Facts, prerequisite witnesses, or ordinary parameters. State which inputs
must concern the same curve or indexed points, how the CLI selects the route, and
which stored evidence the route can reuse. Then document the generation and proof
strategy and give a replay target for acceptance.

- **Fact inputs** correspond to actual Lean Facts. For example, an analytic-rank
  generator uses the checked value from `RootNumberFact` for its sign input.
  The Fact comes from a prior Lean check or a supplied Lean proof attachment. Python
  can read the data projected from that Fact. Replay obtains the proof through
  `certify_ec`.
- **Witness inputs** carry evidence in the encoding accepted by Lean. For example,
  a regulator generator can read the point representatives in a basis witness to
  propose height and pairing bounds. Lean checks that witness for the basis Fact
  that `verifyRegulator` consumes. The generator returns the regulator evidence
  for the selected route.

Python tries routes according to their prerequisites and the search budget. For
example, a discriminant generator can choose the ordinary factor payload or include
Pratt data for expensive primality checks. `certify_ec` uses the supplied payload to
choose the Lean check. Both routes establish the same minimality proposition.
When Python tries another route after a failed candidate, it submits a new witness.
Record the chosen route with the verification result. The current
discriminant implementation already has both witness shapes.
[Lean primality routes](../VerifiedLmfdb/Verification/PrattMinimality.lean) ·
[Python discriminant routes](../src/verified_lmfdb/produce/knowl.py)

### Knowl and route selection

Knowl selection sets the outputs to attempt. Route selection controls which
generators may run. For example, excluding the real-period knowl from a run
still leaves a saved real-period witness available for analytic Sha.

Resolve each prerequisite from supplied or saved evidence for the same curve
and, where relevant, the same indexed points. Reuse that evidence before
scheduling a generator. When a route needs a checked Fact, establish it by
replay or use the supplied Lean proof attachment. An exclusion disables the
generator while leaving its available evidence usable.

A route may schedule a separate prerequisite generator only when that producer is
also selected for the run. Order those selected producers by their dependencies.
If no reusable evidence exists and the producer is outside the selection, report
the downstream route as `not_attempted` with the missing prerequisite. An
alternative selected route remains eligible if its own prerequisites are available.

For example, a rank-one regulator route can consume a saved Mordell–Weil basis
witness for the same point. Basis generation is opt-in. Select the basis route as
well when the run should generate that witness. The same rule applies when
requesting several knowls in bulk.

`regulator.rank_one` uses `select_rank_one_regulator` to reuse a stored saturation
witness and an enclosure for its exact affine generator. The caller supplies
separate generation callbacks only for eligible prerequisite routes. If either
witness is unavailable, this route reports `not_attempted` and identifies the
missing prerequisite. The Python proposal supplies `regulator` and
`regulator_evidence.error`. In Lean, `verifyRankOneRegulatorFromWitnesses` replays
the saturation and height doubling evidence on the same `Fin 1` point family,
then applies `neronTatePairing_self` and the determinant checker. Use the resulting
Fact as `IntegralCurveProofs.regulator` with `certify_ec`. Compare catalogue values
against the checked enclosure after replay.

### Python layout

Mirror Lean's `Verification/` module layout in
`src/verified_lmfdb/produce/`, with Python names in snake case. For example,
`Verification/Regulator.lean` corresponds to `produce/regulator.py`, and
`Verification/RealPeriodOneRoot.lean` corresponds to
`produce/real_period_one_root.py`. Place common arithmetic and numerical
routines where the corresponding generators can share them.

Name a generator `generate_<fact>` when it has one route. When a Fact has
several routes, qualify the names by their method or evidence, such as
`generate_real_period_one_root` and `generate_real_period_three_roots`.
Register the routes with the existing knowl dispatcher and cross-check their
Lean verifier, witness format, and typed output against the Lean field catalogue.
Keep route preference and resource budgets in the Python dispatcher. The
[knowl-keyed certificate design](KNOWL_KEYED_CERTIFICATE.md) governs the witness
encoding, and the Lean readers under `Tactic/` define what replay accepts.
Test each route by generating a sample witness and replaying it through the Lean
reader and checker. The outer producer invokes Lean and records the verification
result. The generation functions return the evidence for that replay.

### Analytic Sha from checked BSD factors

`produce.analytic_sha` takes numerical projections of the checked Taylor
leading coefficient, full rational torsion order, real period, regulator and
Tamagawa product for one equation. The proposer encloses the quotient by
rational endpoint arithmetic with a strictly positive denominator lower
bound. It chooses a positive integer candidate and a finite decimal midpoint
report, with an exact radius rounded outward from that report center.

Replay the returned `sha`, `sha_an` and `sha_an_evidence` with the original
factor witnesses and proof attachments. Lean checks the quotient enclosure
and increases the radius by the displacement from the decimal center to the
natural candidate. This produces an enclosure conditional on an explicit
arithmetic modular realization.

The separately selected exact route takes the checked enclosure and a
reference to the exact equality attachment in `IntegralCurveProofs.analyticSha`.
It proposes `sha_primes` only if the radius **after recentering** is strictly
below one. Lean checks the prime list and exports exact-order and exact-support
theorems only with that equality and radius. A wider valid attachment can
still export the enclosure. The [17.a4 replay regression](../tests/test_produce_analytic_sha.py)
exercises both cases.

### Finite Mordell–Weil saturation

`produce.mordell_weil_saturation` is an opt-in proposal API. Supply the
ordered points and their checked `MwGeneratorsFact` reference, the positive
index multiple and proofs of annihilation and independence, and the
observation matrix at each prime divisor of that multiple. The generator
returns rows of the form `(prime, images, left_inverse)`. Images have one
column for each submitted point in order. A candidate's cache key includes
the equation, exact ordered family, index multiple, prime, and identity of
the proved observation. An observation reference must identify the same
matrix across repeated calls.

`propose_mordell_weil_saturation` retains candidate rows when a prime has a
missing observation or insufficient rank. The complete generator returns
`None` in either case. An index multiple of one needs no rows. Lean's
`MordellWeilSaturationWitness.withFiniteMatrices` assembles the proposed
matrices with the supplied prerequisites. The source witness can use zero
placeholder inverses. Replay replaces them with the proposals and requires
coverage at every obstruction prime and equality of the images with the
proved observations.
`certify_ec` checks the proposed inverses and the exact submitted point
family before exporting the basis through `Name.certificate.mwGenerators`.
A later consumer can import that typed fact directly when generation is
disabled. The [rank-one replay test](../tests/test_produce_mordell_weil_saturation.py)
shows how the numeric matrices reach the proof attachment.

### Planned CLI access

Keep `verified-lmfdb produce knowl KNOWL INPUT --output PATH` for a single
knowl. Extend the multi-knowl producers, including `produce ec-witness` and
`store populate`, with the same selection rules.

- Use `--all` to request every knowl in the producer catalogue for the input,
  or repeat `--knowl KNOWL` for a selection. Omission uses the command's
  usual selection. Repeat `--skip-knowl KNOWL` to exclude targets from any of
  these sets.
- Repeat `--route ROUTE` to select an explicit set of eligible generator routes,
  including any prerequisite producers desired for this run. Omission uses the
  command's default selection.
- Repeat `--skip-route ROUTE` to remove routes from the selection, including
  routes in the default set. Exclusions take precedence. Available witness data
  and checked Facts can still be reused.
- Use `verified-lmfdb produce routes [KNOWL]` to discover stable route identifiers,
  output Facts, Fact and witness inputs, and whether each route can replay the
  required proof attachments. Within a single knowl, an unambiguous short route
  name can be used, such as `--route pratt` for the discriminant. The existing
  `--pratt` option can select that same route.

The knowl set and route set are independent. With `--all`, the usual route
selection still applies, including opt-in basis generation. Record the effective
knowl and route selections, the chosen routes, and any missing prerequisites in
the production report. Test `--all`, a selected subset, and exclusions on
single-curve and bulk runs. Test that the regulator route reuses a saved basis
with saturation excluded, reports a missing basis when evidence is absent, and
runs an explicitly selected basis generator once for multiple dependents.
`certify_ec` remains the Lean entry point for every supported witness.
[Existing CLI entry points](../src/verified_lmfdb/cli.py)

### Planned incremental runs

Use the existing SQLite witness store as the checkpoint and evidence source. A
single-curve producer can opt in with the same `--database PATH` option used
by `store populate`. Track progress per curve and requested knowl. A run can
stop after saving generated evidence and later resume from those witnesses.
Record each run's selection in its report and keep the witness data available
to subsequent selections.

Rerunning the same selection completes pending generation or replay. Running
with a different selection adds the requested coverage to the same store.
For each new knowl, look up saved prerequisite evidence for the exact equation
and other relevant inputs, such as the ordered basis points and required
precision. Reuse compatible fragments and generate only missing or insufficient
evidence through eligible routes. Save expensive intermediate witnesses even
when the final knowl is still waiting for another prerequisite. Check a new
conclusion in Lean using the combined witness and any required proof
attachments. Reuse completed results for the same evidence and verifier
revision. If that revision changes, replay compatible evidence under the new
revision and retain its provenance. Reconsider a prior omission when new
prerequisites become available.

For example, these planned invocations first check periods and later add
analytic Sha to the same store.

```bash
verified-lmfdb store populate --database witnesses.sqlite --knowl ec.q.real_period
verified-lmfdb store populate --database witnesses.sqlite --knowl ec.q.analytic_sha_value
```

The second run can reuse the saved period witness and supply the remaining
evidence needed for Sha. Keep the earlier period result available. Test that
the period generator is called once across the two runs and that an interrupted
run can resume from the witness saved before verification.
[Current checkpoint and replay behaviour](#storing-generated-witnesses)

## Phases

Each phase is its own PR and uses `certify_ec` as the public Lean entry point.

1. The Python package that replaced `scripts/` (queue item 4b, #127), then the PARI dependency
   (settled, see Decisions), the status schema, and the existing generator registry.
   Extend that registry to describe the supported routes for each knowl as the
   matching Witness structures become available.
2. Port the supported class 1 JSON routes to Python in one batch and retire their Lean
   benchmark counterparts. Record the outcomes for each knowl on the ten CI curves.
   Include the optional Pratt route for large discriminant factors.
3. Class 2 parameter generation, with a precision schedule per knowl and recorded
   timings, after measuring the kernel cost of each recipe.
4. Class 3 generators that PARI can supply, such as Vélu isogenies, torsion and
   `ellisomat`, keeping the exhaustion proofs `claim_only` until the theory exists.
5. Class 3 exhaustion and class 4 as the matching theory lands.

The numerical recipes emit `ap` rows in increasing prime order through their
chosen coefficient cutoff. The same computations supply the recipe's
Dirichlet coefficients. When a numerical proposal is combined with a finite
proposal, the merged rows retain all requested primes and require agreeing
values at overlapping indices.

## Benchmark generation and replay separately

Build the checker with `make certificates`, then run the benchmark with a new
output directory.

```bash
uv run --locked --extra pari --no-build-package cypari2 verified-lmfdb \
  bench witness-pipeline --output-dir /tmp/verified-witnesses-100
```

The default sample is the first 100 labels of the pinned 10,000-curve snapshot
in SHA-256 order. The benchmark passes only the equation to the class 1 and
class 2 proposers and writes one JSON candidate per curve before replay begins.
Use `--count` for a smoke run and `--batch-size` to change the default ten
curves per Lean process.

`timings.csv` records generation, Lean command time and allocated Lean wall
time per curve. Command time covers `certify_ec` and the typed projection
checks. When `certify_ec` rejects a witness, each projection guard records a
skip without elaborating the check. The benchmark and SQLite report preserve
the original curve error and record its requested knowls as rejected. Each
curve receives an equal share of its batch's overhead, measured
as the batch wall time minus the sum of its command times. This allocates
startup, imports and other time outside the timed commands, including in a
short final batch. The allocated times add up to measured validation wall time.
`report.json` records the inputs and software revisions, coverage by knowl,
per-batch measurements, and the totals, median and p95 for each timing measure.
The producer and verifier revisions are recorded separately. The reported command
uses the imported Python package's checkout as the uv project and the Lean checkout
as its working directory. The producer must come from a source checkout.
Any modified or untracked producer source, project configuration, or dependency
lockfile is listed with its working-file SHA-256. A removed file is recorded as null.
Rejected candidates remain in the timing and coverage counts. Setup and
build-lock waits are recorded separately. Run with warm artifacts and keep
the output directory outside Git.

To diagnose a run, pass the runner's existing exact witness JSON files to the
separate opt-in profiler. This command needs the built Lean checker and can run
without PARI.

```bash
uv run --locked verified-lmfdb bench witness-profile \
  --output-dir /tmp/verified-witness-profile \
  /tmp/verified-witnesses-100/curve-0.json /tmp/verified-witnesses-100/curve-1.json
```

The profiler measures fresh Lean startup with warm artifacts. It compares bare
Lean, bare Lean through `lake env`, and `lake env` with the checker imported.
The versioned `report.json` includes the startup samples, each witness hash, the
profiled `certify_ec` command time, and named proof elaboration and kernel spans.
The spans can overlap, so use them to locate expensive checks. `--threshold-ms`
controls which spans appear. `--repetitions` controls the startup sample count.
Use `bench witness-pipeline` for normal batched throughput measurements.
Production witness validation and the throughput benchmark run without tracing.

## Acceptance

- Per-knowl coverage on the 10,000-curve dataset snapshot: the fraction `verified`,
  `generation_failed`, `rejected_by_checker`, `not_attempted` and `claim_only`, as a
  report. Rejected witnesses count in the denominator, so a generator cannot raise its
  rate by being rejected.
- Time per curve and per knowl, so regressions show up.
- The ten CI curves generate end to end in CI, with no witness derived from its own
  claim.
- Checker rejection rate on generator output over the dataset, per knowl. Zero is the
  target, and each rejection is triaged as a generator bug, a checker bug, or a
  genuinely wrong LMFDB value.
- Both mutation tests above pass for every knowl that has a generator.

## Decisions

Settled by the user on 2026-12-02:

- Generators live in Python and call C libraries such as PARI as needed.
- A generator's goal is JSON that the Lean verifier parses and checks with
  `decide +kernel`.
- Duplicating algorithms such as Tate's is acceptable.
- Class 2 parameters are generous for now.
- PARI is pinned to an exact version, and vendored if pinning through the package
  manager is not enough.
- Generated witnesses are not checked in. The tooling must be able to push them to a
  database (see "Storing generated witnesses").
- The goal for every curve is one full certificate, covering every knowl we can verify.
  A knowl that fails is an absent optional field with a recorded status, and does not
  stop the other knowls. There is no all-or-nothing mode.

This PR updates `AGENTS.md` to say that Python also hosts the untrusted generators.
Generators propose and certify nothing, so the checker and theorems stay in Lean.

## Storing generated witnesses

Populate a local database from the pinned SQL snapshot with the batch checker.
Run the same command to resume after interruption.

```bash
uv run --locked --extra pari --no-build-package cypari2 verified-lmfdb \
  store populate --database output/lmfdb-sql-10000.sqlite
```

The command stages one exact JSON candidate per curve before beginning Lean
replay. It publishes each completed batch transactionally. Use `--generate-only`
to stage candidates before hydrating Lean's dependencies. Replay checks the
hydrated dependencies against the committed pins. You can resume with a different
Lean thread cap or host while keeping the same snapshot and verifier.
For a local reader, `lmfdb_curves_v1`
contains the original SQL row, normalized equation, reference analytic rank,
candidate JSON and replay status. `lmfdb_knowl_results_v1` joins by `label`
and records which individual projections verified, were omitted, or failed.
Use the per-knowl status to decide whether to show a submitted value as checked.
`lmfdb_snapshot_v1` records the source and verifier revisions for the run.

Browse the live database with the local certificate catalogue.

```bash
uv run --locked verified-lmfdb store browse \
  --database /path/to/lmfdb-sql-10000.sqlite \
  --verifier /path/to/pinned/verifier-checkout
```

The browser listens at `http://127.0.0.1:8003`. It reads the live SQLite file
and searches by label, conductor, reference analytic rank and replay status.
**View exact witness** opens the stored candidate with syntax highlighting and
links to its top-level fields. Switch to Raw to see the original JSON, use Copy
to copy the original text, or download the stored bytes. The page checks the
download against the SHA-256 digest recorded for the candidate.
**Audit in Lean** replays a checked curve at the verifier revision recorded in
SQLite. Each verified result shows its checked values and can display its
Lean statement, axiom dependencies and explicit hypotheses. The analytic
rank row also shows the evaluator settings and exact rational bounds.
Completed audits and audit errors are recorded in SQLite's
`lmfdb_proof_audits_v1` table, keyed by witness digest and verifier revision.
The catalogue imports matching reports from the previous sidecar cache on startup.
To audit while a bulk replay
runs, use a verifier checkout at the recorded revision with its own
`.lake/packages` directory. Audits against a shared directory wait for its
Lake build lock.

Run the same audit over a complete snapshot with
`uv run --locked verified-lmfdb store audit-all --database /path/to/snapshot.sqlite --verifier /path/to/pinned/verifier-checkout`.
The command skips cached audits, follows newly replayed curves, and records
errors per curve so the remaining audits can proceed. Restarting the command
reuses finished reports and retries errors.

### Publishing the catalogue on GitHub Pages

Export the first 10,000 curves in snapshot order. The exporter reads a single
committed SQLite transaction, including its saved proof audits, so it can run
while local generation and replay continue.

```bash
uv run --locked verified-lmfdb store export-pages \
  output/lmfdb-sql-10000.sqlite output/witness-catalogue.zip
shasum -a 256 output/witness-catalogue.zip
```

The ZIP contains a search directory with 100-curve chunks, on-demand curve details, exact witness JSON,
saved proof audits, and a manifest with source and verifier pins and file
digests. GitHub Pages uses the same search and witness screens as the local
browser. It fetches only the search chunks needed by the selected filters and page.
Proof disclosures show the reports saved at export time.

Attach the reviewed ZIP as `witness-catalogue.zip` to a GitHub release. On
`main`, run **Refresh certificate companion** with the release tag and the
ZIP's SHA-256. The workflow verifies the ZIP, checks the full uncompressed site
against the 1 GB Pages limit, and keeps the previous certificate catalogue at
`published.html`. Pass the same inputs on later refreshes to keep serving that
extract. Leave both inputs empty to assemble the original companion by itself.

Use the local SQLite store to save a candidate you want to replay later. Build the
checker with `make certificates`. The request file contains an integral `ainvs` array and
may contain an `inputs` object of additional exact top-level values to bind to the candidate.
The same request and knowl locate the row on subsequent calls.

```bash
uv run --locked verified-lmfdb store put ec.j_invariant witness.json \
  --request request.json --database witnesses.sqlite
uv run --locked verified-lmfdb store replay ec.j_invariant \
  --request request.json --database witnesses.sqlite
uv run --locked verified-lmfdb store reuse ec.j_invariant \
  --request request.json --database witnesses.sqlite --output replayed.json
```

`put` calls `certify_ec` before storing the original candidate bytes, their digest and the
Lean audit. An optional `--provenance` JSON object carries source or generator metadata.
`replay` and `reuse` recheck the original bytes against the current request. Both return
the validation recorded at storage and the new validation. `reuse` also publishes the
checked bytes. For grouped discriminant and bad-reduction facts, each submitted
component needs its own checked value in the typed result. Replacing a row for the same
exact request requires a successful new validation. Keep the database and the sibling
SQLite journal, WAL and shared-memory paths separate from the inputs and output.

Each validation names the verifier Git revision and the typed proof selected for that
knowl. The store asks Lake to refresh the checker under the shared build lock before
loading its modules. Replay uses the committed package manifest and checks each Lake
dependency for a clean Git checkout at the pinned revision. The validation records these
dependency revisions. The documented Lake artifact cache configuration works with these
source checks. Commit changes to the verifier and its build inputs before replay.
The audit records the proof's explicit hypotheses, its kernel axiom dependencies and
the project-specific assumptions actually used. When the checker also emits an
unconditional legacy theorem, its axiom dependencies are shown separately. For example,
a typed conductor or analytic rank proof can take an explicit arithmetic modular
realization while the corresponding unconditional declaration depends on
`ellipticModularity`. The JSON replay does not activate opt-in low-rank BSD or attach
proofs of precision hypotheses. Routes requiring those proof attachments need a
separate attachment-aware replay path.

The initial JSON replay routes include j-invariant, discriminant, minimality,
bad reduction, semistability, conductor, root number, prime and Dirichlet coefficients,
torsion order, intrinsic torsion, analytic rank and special value. The store is a local
file managed through SQLAlchemy. Shared or hosted storage is deferred.

The existing replay contract is described in
[CERTIFIED_ARTIFACTS.md](CERTIFIED_ARTIFACTS.md#verify-and-replay-a-signed-release).

## Open decisions

None. Deferred: a shared or hosted database for stored witnesses. Large-prime primality is
settled as an optional Pratt witness, with the supporting numbers below.

## Primality numbers

The primes that matter are the primes dividing the discriminant of the minimal model,
and those are exactly the primes of bad reduction, so each divides the conductor.
A conductor of at most 500,000 gives primes below 2^19, and the largest conductors in
LMFDB's rational curves are below about 2^29. I measured the snapshot: across
the 10,000 curves in `data/lmfdb/sql-10000` the largest prime factor of any `|Δ|` has 11
bits. That snapshot only covers conductors 285 to 1968, so it says nothing about the
larger range, and I did not measure that range. Primes this small need no certificate.

A Pratt certificate for a prime `p` lists a generator `a` and the prime factorization of
`p − 1`, and recursively certifies each of those primes. It has `O(log p)` entries of
`O(log p)` bits each, so `O(log² p)` bits overall. By that bound, a 64-bit prime needs
on the order of a kilobyte, and a 256-bit prime tens of kilobytes. These are estimates
from the bound, not measurements. The pinned Mathlib already has the executable checker
`Mathlib.Tactic.Primality.lucasCheck`, its soundness theorem `prime_of_lucasCheck`, and
the `LucasWitness` structure (`Mathlib/Tactic/Primality/Lucas.lean`). Checking an entry
is cheap: a few modular exponentiations.

Use `produce knowl ec.discriminant --pratt` to propose factors and primitive
roots with pinned PARI. Lean checks nodes in dependency order and certifies the
same global-minimality and discriminant Facts. The producer includes the
optional `minimality.pratt` array when a factor exceeds 4096. See the
[JSON format and CLI example](CERTIFY_EC.md#check-a-large-discriminant-prime).

The executable node check uses Mathlib's `LucasWitness`, `lucasCheck` and
`prime_of_lucasCheck` at revision
[`31ce06e`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Tactic/Primality/Lucas.lean).
The related [TauCeti Pratt tree PR](https://github.com/TauCetiProject/TauCeti/pull/48101)
develops the abstract recursive certificate and its size bound. The local
adapter checks a dependency-ordered list using the executable Mathlib route.
