# verified-lmfdb development

- Keep the mathematical implementation in Lean. Python may download data and
  orchestrate builds, benchmarks and tests; it does not certify mathematics.
  Python also hosts the witness generators, which may call C libraries such as PARI.
  Generators are untrusted: they propose JSON witnesses and the Lean checker verifies
  them, so a generator never counts as evidence for a fact. See
  [the witness generation plan](docs/WITNESS_GENERATION.md).
- Computational routines need correctness theorems against mathematical
  specifications. Reuse Mathlib and TauCeti definitions and proved APIs.
- No sorry, unapproved custom axioms, unsafe arithmetic, native_decide
  certificates, or numerical tolerances presented as exact equalities.
- Use Mathlib's `WeierstrassCurve ℤ`, base change, invariants and decidable
  primality directly. Do not restore a duplicate curve-equation type.
- Fetch targeted Mathlib cache artifacts before compiling missing dependencies.
  Use a writable MATHLIB_CACHE_DIR and one Lake build owner at a time, through
  `verified-lmfdb lean lock`.

## Assumptions and proof boundaries

- User-authorized exception (2026-11-17, clarified 2026-11-18): the temporary
  axiom `VerifiedLmfdb.Assumptions.ellipticModularity` covers every nonsingular
  elliptic curve over Q, including additive reduction, with coefficient/Fricke
  matching and the documented semistable, tame and wild arithmetic conductor
  and root-number compatibility. Geometric Tate/Ogg and Halberstadt/local
  epsilon-factor compatibility remain part of that assumption. By itself this
  does not authorize unrestricted BSD, exact vanishing, numerical-correctness
  axioms, arbitrary input compatibility, or modularity over arbitrary number
  fields. The separate narrow low-rank exception is recorded below.
- Keep one assumption family per file: `Assumptions/Modularity.lean`,
  `Assumptions/Precision.lean`, and the separately authorized
  `Assumptions/LowRankBSD.lean` and `Assumptions/LowRankFullBSD.lean`.
  `Precision.lean` supplies explicit hypothesis records, not a blanket gap axiom. Mathematical proofs belong in
  `Verification/Modularity/` and the other verification modules.
- User-authorized exception (2026-11-22): the isolated opt-in
  `Assumptions/LowRankBSD.lean` may assume only the forward analytic-to-algebraic
  rank implications for exact analytic order zero and one over Q, using the
  same nonsingular equation and explicit arithmetic modular realization. Do not
  assume either converse or activate this family in the default library.
- User-authorized exception (2026-12-05, #218): `Assumptions/LowRankFullBSD.lean`
  may assume `BirchSwinnertonDyer` and finiteness of Sha over `ℚ` when a
  continuation of the arithmetic L-series has analytic order at most one.
  This is the low-analytic-rank consequence of Theorem 1.1 in *Exact
  Birch–Swinnerton-Dyer Formula from Low Selmer Corank* (2026-10-07), via
  the forward analytic theorem and the Kummer exact sequence. Keep this
  assumption and its adapter outside the default imports and audit their
  uses separately. The assumption-free verifier checks enclosures only.
- Higher-rank upgrades require actual derivative enclosures, a specified nonzero
  gap strictly larger than the cutoff, and next nonvanishing for exact rank.
  Evaluators for derivatives two and higher are still missing.
- Arithmetic-only results and reference-data matches must not become analytic
  ranks. Never use expected LMFDB ranks to construct witnesses.
- Local reduction proofs live in `Verification/Tate/`, with executable transcript
  arithmetic in `Numerics/Tate/`. Distinguish proved arithmetic from assumed
  geometric compatibility. Keep the GPL
  attribution/license with the wild root-number table implementation.

## Certificate workflow and validation

- `certify_ec` is the sole public command interface. Component-specific
  certifiers are backend helpers; all supported input methods share the same
  optional-field witness and verification dispatch.
- `certify_ec` accepts supplied Lean or exact JSON witnesses and verifies only.
  No search by default, native verification axiom, or leaked declarations after
  rejection. Audit finite and analytic theorem dependencies separately.
- `make certificates` builds the JSON-tracked example library.
  `make test-certificates` checks the command, JSON, conditional precision,
  finite cardinalities and compiled proof reuse.
- After mathematical changes, run `make test-lean`: it builds production and
  test libraries, replays cubic source/import tests, and runs arithmetic,
  numerical, general-modularity and axiom audits. Run `make check test` for the
  Python tooling. Do not run concurrent builds against shared dependencies.
- Every newly checked fact must be accessible as typed data and its exact
  proof through `Name.certificate`. Reuse indexed records and existing
  theorems. Add the raw field to the certificate coverage inventory and test
  an imported consumer. Use optional fields for absent evidence and a
  membership or bound type for partial evidence.
- Organize checked Facts by LMFDB knowl, as specified in
  [the knowl-keyed certificate design](docs/KNOWL_KEYED_CERTIFICATE.md). Each knowl
  has one Fact structure containing its data and an aggregate `correct` proof.
  Columns sharing a knowl are fields of one Fact; columns with no knowl keep
  column-named types. Facts live in one module and the certificate has one optional field per
  knowl. Per-prime knowls hold rows with their own `correct` and exhaustive bad-prime
  coverage. Document data/proof fields and inductive constructors.
- The maintainer approved optional named proof fields on 2026-12-06. A Fact may
  carry them alongside its aggregate `correct` proof. For conjunctive
  specifications, `type_of%` can refer to the named fields' propositions when
  stating `correct`. The verification constructor can assemble `correct` from
  the same component proofs. Existing Facts may keep their current fields and
  expose individual guarantees with named projection theorems.
- Maintainer-approved constructor design (2026-12-03): parsing produces ordinary
  untrusted data. Store curves/transcripts once, establish shared prerequisite
  Facts during verification, and pass them to verification constructors. A Fact
  may have several constructors accepting different data and proved prerequisites.
  Do not require one Witness type per Fact or create value-only Witness wrappers.
  `certify_ec` chooses deterministically from supplied evidence; missing prerequisites
  leave a Fact unavailable and failed checks reject the supplied claim. Keep input
  types and opt-in proof attachments separate from default verification assumptions.
- Checked results are optional knowl fields on `EllipticCertificate`.
  Constructors and their proofs live under `Verification/`. Keep partial row
  evidence separate from a proved complete roster. Use the generated native
  field table and the catalogue audit to track every supported route.
- `VerifiedLmfdb/Certificate/` holds data and Props: structures, inductives,
  type/Prop-valued definitions, and the narrow specification terms approved in
  [#130 D1](https://github.com/khwilson/verified-lcalc/issues/130#issuecomment-7366379407).
  The exact declaration/module allowlist is checked by
  `tests/consumers/CertificateSourceBoundary.lean`: native label/reference data,
  the Serre recipe, period/Faltings formulas, abc/modified-Szpiro expressions,
  the subject center, torsion-growth polynomial and finite central expression.
  These terms contain no tactic proof blocks, record/proof-field construction or
  custom instances. Ordinary data derivations and the existing finite payload's
  derived Decidable are allowed. Checkers, general helpers, numerical algorithms,
  theorem/proof implementations, JSON readers and catalogue machinery live
  elsewhere; Verification code may depend on other Facts. The full-directory
  audit runs from fresh source as well as in the compiled test library.
- `VerifiedLmfdb/` has six folders and no loose modules: `Assumptions` (axioms and
  hypotheses a verification may assume), `Certificate` (data, Props and the
  approved specification terms),
  `Numerics` (numerical verification machinery such as derivatives, quadrature and
  dyadic arithmetic), `Tactic` (metaprograms, including JSON readers and the field
  catalogue), `Upstream` (anything intended for TauCeti or Mathlib) and
  `Verification` (theorems that construct Facts from Witnesses).
- Reuse upstream Mathlib and TauCeti mathematical objects first; add only narrowly
  justified local specifications where the upstream API lacks the required
  encoding. Keep proof-only imports ordinary `import`s, and use `public import`
  only when the imported declarations occur in the public signature or are
  intentionally re-exported by an umbrella. Maintain the compiler-backed import
  audit and consumer at `tests/consumers/CertificateContracts.lean`.
- Keep realization-dependent facts parameterized over explicit realizations.
  The aggregate itself and new finite downstream projection theorems must
  pass the standard Lean axiom audit on a mixed certificate.
- Fixed curve proofs and consumers live under `tests/VerifiedLmfdbTests/` and
  `tests/consumers/`. Production modules must not import `VerifiedLmfdbTests`.
- The registry/volunteer service, generated proof corpora, cached-key tables,
  legacy source installers and batch generators are retired. Baseline commit
  `fcdc4f2` preserves them. Generated run output is not tracked: `output/` is
  ignored, and its earlier contents live in Git history (last present at `76dd0de`).
  A local store for expensive generated certificates is future work. Do not
  recreate checked-in bulk proof blobs or advertise historical reports as an
  installed proof cache.

## Pull requests and mathematical review

- Develop one independently reviewable change per PR. A change that depends on an
  unmerged PR stacks on that PR's branch, as the work queue section describes;
  any other change is based on `main`. Sol and Luna implement the
  changes. The coordinator reviews the diff, theorem statements and CI results.
- Before adding a mathematical declaration, search the pinned Mathlib and
  TauCeti sources, current upstream and open TauCeti PRs. Cite the declarations
  and source revisions used. Record missing general theorems and their intended
  hypotheses in the local TauCeti roadmap backlog for human upstream planning.
- Follow Mathlib style and document new public declarations. Explain the
  witness semantics, prerequisites and the strongest mathematical conclusion
  each new field exports. Retain attribution when porting an upstream result.
- Complete the TauCeti quality pass in the PR description and cite the roadmap
  target for new mathematics. Review the current head against the upstream
  rubrics for correctness, reuse, scope, hypotheses, API, naming, placement,
  proof quality, documentation and attribution. Record findings on the PR and
  recheck affected rubrics after revisions.
- Submit a GitHub PR comment review using the [review template](.github/review_template.md).
  Start with `Verdict: Approve` or `Verdict: Changes Requested` and record the
  reviewed base branch on line two and its full SHA on line three. The review
  record supplies the head commit. Queue sync uses the latest trusted verdict
  and carries a pinned verdict across retargets or branch updates only when
  both reviewed Git trees still match and the merge of the reviewed commits
  matches GitHub's current merge preview. GitHub comment reviews support the
  shared author and reviewer account.
- The maintainer runs `verified-lmfdb queue sync --apply` to merge eligible
  ready PRs into `main`. It requires approval and passing GitHub branch
  protection checks. Both the Lean job with the ten-curve certificate suite
  and the Python job must succeed on the candidate. On a history-only update,
  the required workflows can verify a prior full result for the same PR and
  matching base, head, tested merge tree, and CI environment. If the run's
  receipt cannot be verified or the inputs differ, the workflows run the full
  suites.
  Queue sync rechecks the candidate before requesting the merge of its exact
  head. Check the axiom dependencies of new mathematical conclusions against
  this project's explicit assumptions above.

See the [TauCeti contributor rules](https://github.com/TauCetiProject/TauCeti/blob/main/AGENTS.md)
and [review rubrics](https://github.com/TauCetiProject/TauCetiReview/tree/main/rubrics).

## Work queue and agent coordination

- The work queue is the open GitHub issues labelled `queue`. One issue is one
  independently reviewable change. Each issue names its branch on a line
  `Branch: queue/NN-slug`, its blockers (`Blocked by: #N`) and a Done-when line. The issue body is the brief
  for whoever takes it. Keep the issues current and keep no parallel list.
- Status is a label: `status:ready`, `status:in-progress`, `status:blocked` or
  `status:in-review`. `needs-decision` and `user-action` mark items that wait on the
  maintainer. `mechanical` marks a scripted change that touches many files.
- `uv run --locked verified-lmfdb queue sync` brings the status labels in line
  with GitHub. It marks an issue `status:in-review` while an open PR closes it, `status:blocked`
  while a `Blocked by:` issue is open, and `status:ready` once they are closed, and
  it clears the labels of closed issues. Each issue ends with one status label, by
  the precedence review, progress, blocked, ready. An issue marked in review that no
  open PR closes any more returns to blocked or ready. It previews merges and
  label changes until `--apply`. `--apply` rereads what the plan was based on, including the open PRs
  that close the issue, before writing, and skips the issue if it changed.
  A label is never a claim, see the claim rule below.
- Python tooling is one Typer command line, `verified-lmfdb`, from the
  `verified_lmfdb` package in `src/` (#127), with the groups `lean`, `lmfdb`,
  `produce`, `reports`, `bench`, `queue` and `agent`. There are no loose scripts: add new
  tooling as a subcommand of the package, and its tests import the package.
  `tools/` holds only the TauCeti Lake cache configuration that CI loads through
  `LAKE_CONFIG`.
- The claim authority is the issue's comments, because GitHub orders them by comment
  ID. Replay the comments in order to find the active claim. The issue starts with no
  active claim. A comment whose first line is `Claim: <branch> <checkout>` becomes the
  active claim only if there is none. Any other `Claim:` comment is ignored. A comment
  `Release: <ID of the claim comment>` ends the active claim if it names it, and the
  issue closing ends it too. To claim an issue, post a `Claim:` comment, read the
  comments again, replay them, and start work only if your own comment is the active
  claim. Otherwise delete your comment and take another issue. To hand an issue over,
  the holder posts the `Release:` comment, and the next claimant posts a new `Claim:`
  afterwards. Compare comment IDs, not authors, because agents may share one GitHub
  account. Setting a label is not a claim. The holder sets `status:in-progress`, and
  sets `status:in-review` when the PR is open. The PR body says `Closes #N`. Every
  comment that waits on something says what it is waiting on.
- One owner and one branch per issue. An agent touches only its own branch. A PR is
  based on `main`, unless it depends on an unmerged PR: then it is based on that PR's
  branch, says so in its description, and is not merged before its base. The
  maintainer lands a base first. GitHub then retargets the dependent PR to `main`,
  because head branches are deleted on merge. If either reviewed tree changes,
  the reviewer rechecks the dependent PR against `main`. The maintainer can
  run `uv run --locked verified-lmfdb queue sync --apply --wait-seconds 300` to
  follow approved children through retargeting and fresh CI checks in one run.
  If strict protection requires updating a PR branch, sync requests the update
  only when GitHub's merge preview preserves the approved head tree. The
  update pins both preview parents and checks the current branch head. Issue
  workers and reviewers do not merge PRs, use `--admin`, or change branch
  protection or repository settings.
- One Lake build owner per writable dependency directory (the project's
  `.lake/packages` and the Mathlib cache) at a time, not per checkout. Worktrees
  that share writable dependencies share one owner. Worktrees with independent
  dependency directories each have their own. Work that needs no Lean build can use
  its own worktree. Local runs use at most 2 threads at lower priority, and CI may
  use 4. Agents run every local Lake command through the build lock:
  `uv run --locked verified-lmfdb lean lock -- lake ...`, or `make test-lean`, `lean
  check` and `lean style`, which take it themselves. It waits for the holder and
  names it; `--no-wait` refuses at once with exit code 75. See
  [the build lock](docs/BUILD.md#the-build-lock).
- Announce a mechanical change in its issue before starting and name a freeze
  window. While a mechanical issue has an active claim or is in progress or
  in review, queue sync allows only its PR and PRs closing its dependencies
  to merge.
  Record the dependencies in the issue. Commit the script so open branches
  rebase by re-running it.
- Regenerate snapshots only from a clean tree, because they record declaration line
  numbers.
- Astra reviews PRs from #119 on. Before changing anything for a finding, check the
  claim against the repository. Say a revision exists only after it is pushed, and
  then reply on the PR with its commit.
- `uv run --locked verified-lmfdb agent worker --harness claude --issue N` starts a
  coding agent as the worker of a queue issue: it follows the claim rule above
  (posts the claim, replays the comments, withdraws if it lost), refuses closed,
  blocked, `mechanical` and maintainer-labelled issues, works in its own worktree on
  the issue's `Branch:` line, gives the agent the issue body, `AGENTS.md`, the CPU
  cap and the build lock, and sets `status:in-review` once the PR is open.
  `--issue next` takes the lowest-numbered ready issue instead, and `--max-issues N`
  or `--until-idle` keep going; a loop stops when nothing is ready, at its limit or
  `--deadline`, after a failed run (unless `--keep-going`), after two lost claims in
  a row, or when `.agent-runs/STOP` exists. It stacks on an unmerged PR only when the
  issue's `Blocked by:` line names that PR or its branch. `agent review --harness
  codex --pr N` runs a reviewer on the pinned PR base and head with the diff and review rubrics;
  it posts a comment review only. Run either with `--dry-run` first. Neither passes a
  permission-bypass flag to a harness, waits for a review, or merges. See
  [the agent harness runner](docs/AGENT_HARNESS.md).

