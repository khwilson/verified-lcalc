# Build and cache

Both Lake configurations import TauCeti from its published
[`v4.37.0-rc1` tag](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c).
The lockfile pins that revision, `e0e414ce57522ba17560057ad0d7f2edab91bf0c`,
and the matching [upstream Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8).
Lake manages both source checkouts in `.lake/packages` using Lean `v4.37.0-rc1`.

Keep both Lake configurations, the manifest and the toolchain aligned when
updating a dependency. Historical reports retain their recorded dependency
revisions. A new benchmark records the actual Mathlib Git checkout selected by
its Lake configuration.

The two dependencies publish separate caches. In a Bash shell at the repository
root, load the TauCeti revision map, then fetch the Mathlib modules used by our
sources and by their TauCeti imports.

```bash
export LAKE_CONFIG="$PWD/tools/tauceti-cache.toml"
export LAKE_CACHE_DIR="$PWD/.lake/cache"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export MATHLIB_CACHE_DIR="${TMPDIR:-/tmp}/verified-lmfdb-mathlib-cache"
lock="uv run --locked verified-lmfdb lean lock --"
$lock lake cache get --package=TauCeti --service=tauceti-public \
  --repo=TauCetiProject/TauCeti --rev=e0e414ce57522ba17560057ad0d7f2edab91bf0c --mappings-only
uv run --locked verified-lmfdb lean cache-roots > .lake/mathlib-cache-roots
xargs $lock lake exe cache get < .lake/mathlib-cache-roots
$lock lake build
```

Keep those environment variables set for subsequent Lake commands so direct
Lean replays can read the restored files.

## CI dependency archives

The setup action restores a dependency cache before Mathlib hydration. It keeps
Mathlib's compressed `.ltar` archives in `MATHLIB_CACHE_DIR` and only Lake's
compressed `.lake/cache/artifacts/*.ltar` archives. The setup reloads the pinned
TauCeti mappings before restoration; raw native `.olean`/C outputs and root-package
output mappings are excluded from the dependency store. The project cache in `.lake/project-cache` remains a
separate source-validated restore. Only successful main pushes save the normal
dependency cache; pull requests only read it.

Keys include OS/architecture, the exact toolchain, manifest and both Lake
configurations, the TauCeti service configuration, and the targeted Mathlib and
reachable TauCeti module sets. Restore prefixes never cross dependency pins.
An import-identical proof edit reuses the same key; a new root can restore the
same-pin cache and download only its missing artifacts.

`verified-lmfdb lean hydrate-cache` first builds the upstream cache tool and
locally hydrates restored archives. A complete targeted restore returns immediately;
otherwise it runs targeted `cache get-` for misses and locally hydrates the new files. It uses upstream compatibility checks,
source/dependency hashes and leantar corruption detection. A corrupt local
archive is deleted by leantar and fetched once more in normal mode; failure of
the final hydration fails setup. Missing upstream artifacts still use Lake's
ordinary source-build fallback. No acceptance or mathematical axiom is added.

The thin local adapter uses `Cache.Hashing.getHashMemo`, `HashMemo.filterByRootModules` and
`Cache.IO.unpackCache` at the pinned Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching its
`Cache/Main.lean` setup. It takes explicit roots because the upstream CLI's
argument-free `unpack` defaults to the Mathlib umbrella, which need not import
every tooling module this project uses.

Each job writes `.lake/dependency-cache-metrics.json` and a step summary with
bootstrap, local hydration, missing-file fetch and final hydration wall times.
The byte counters measure restored/new archive payload sizes, not HTTP headers
or retransmissions. GitHub's restore step separately reports transfer size/time.
These artifacts are build inputs, not a generated mathematical proof store.

For a controlled cold/warm comparison, dispatch Lean verification with
`dependency_cache_benchmark=true`, or put
`<!-- dependency-cache-benchmark -->` in a test PR description before a push.
The cold job skips dependency restoration and saves only an isolated
`probe-RUN_ID-...` key after its checks pass. A second runner restores exactly
that key and uses `hydrate-cache --local-only`: no downloader is invoked and a
missing/corrupt targeted archive fails. Both jobs run the mathematical regressions
and ten-curve suite. Probe keys never match the normal cache prefix. Remove the
PR marker after collecting the comparison to avoid repeating the extra job.

GitHub caches are immutable. If a saved archive repeatedly fails hydration,
remove that affected Actions cache or bump the dependency-cache format version;
normal-mode fallback still fails closed rather than trusting a corrupt file.

## Repository-wide Lean lint

Run `uv run --locked verified-lmfdb lean lint-repository` for a non-fixing
check of tracked Lean sources, declaration documentation and cached build
warnings. The audit checks production and test modules, including files outside
the default library roots. Lake elaborates its configuration files, and the
Mathlib text checker also reads their source.

Run the same command with `--plan` to preview fixes or `--apply` to apply the
pinned Mathlib text, deprecation and unused-argument fixers. The command stages
edits to tracked sources and filters diagnostic paths before invoking the Python
fixers. Preview and apply stop if a tracked Lean source changes during linting.
Review the edits, resolve the remaining diagnostics, and rerun the
non-fixing check. All Lake invocations use the dependency-directory build lock.

## The build lock

Only one Lake run at a time may write a dependency directory: the checkout's
`.lake/packages` and, for `lake exe cache`, the Mathlib cache. Run every local Lake
command, including `lake env lean` replays, through the build lock:

```bash
uv run --locked verified-lmfdb lean lock -- lake -f lakefile.certificates.lean build CertifiedCurves
```

Every package entry point that starts Lake takes the lock itself, including
`lean check`, `lean style`, `bench certify-ec`, `produce ec-witness` and the
compiler-backed reports. The Makefile targets that run Lake (`certificates`,
`test-certificates`, `test-lmfdb-ci`) also wrap each step with `lean lock`.

- The lock belongs to the dependency directory, not the checkout. Its path is
  resolved with `realpath`, so worktrees whose `.lake/packages` is a symlink to one
  directory share one lock, and checkouts with their own directories run in parallel.
  The Mathlib cache is locked only by commands that run `lake exe cache`, because
  `lake build` does not write it and the setup above shares it between checkouts.
- The lock is an exclusive `flock` on `<directory>.build-lock`, for example
  `.lake/packages.build-lock`. Commands inherit its descriptor, so killing only
  the wrapper leaves the lock held until its command exits. The kernel releases
  it after the last inherited descriptor closes; there is no stale lock to delete.
  The holder records its pid, host,
  command, start time and checkout in `<directory>.build-lock.json`.
- A second run waits and names the holder every 30 seconds. With `--no-wait` it
  exits at once with code 75, and with `--timeout SECONDS` it waits at most that long
  and then exits with 75. `lean check` and `lean style` take the same two options.
- A run started under the lock, such as the `lean style` that `lean check` starts,
  finds the lock in `VERIFIED_LMFDB_BUILD_LOCK` and does not wait for its parent.
  It validates the inherited descriptor or the live holder record before reuse.
- All runs acquire package-directory locks before cache locks, then by path.
  A nested run refuses an extension that would reverse that order, avoiding a
  deadlock with another cache fetch.
- Commands under the lock use at most 2 Lean threads and concurrent replays,
  even when a larger `LEAN_NUM_THREADS` or `VERIFIED_LMFDB_JOBS` is inherited.
  They run under `nice -n 10`, once, even when nested.
- In CI (`CI` set) the lock and the cap do nothing: the Makefile calls Lake
  directly and `lean check` keeps its CI thread budget.
- Coding agents started by `verified-lmfdb agent worker` run with `CI` removed and
  the cap in their environment, and their brief requires `lean lock` for every Lake
  command. See [the agent harness runner](AGENT_HARNESS.md).

The [Lean CI workflow](../.github/workflows/lean.yml) verifies the procedure on Linux.
Integral curve inputs now use Mathlib's `WeierstrassCurve ℤ` directly, so the
computation core imports its canonical basic-curve definition. Keep analytic
proof imports out of standalone computation entry points where practical;
`certify_ec` itself is an elaboration-time verification command. The old
Std-only duplicate curve representation has been removed.

`make test-lean` builds the separate test library and audits theorem dependencies.
The regression tests and axiom audits form the `RegressionTests` library in
`lakefile.certificates.lean`, in the Mathlib style: a test passes when its module
compiles, and expected messages such as `#print axioms` output are pinned with
`#guard_msgs`. `lake -f lakefile.certificates.lean test` builds it, and Lake reruns a
test only when its source, its imports or a JSON input in the library's `needs` list
changes. `make test-lean` runs `verified-lmfdb lean check`, which also replays a few files in fresh processes, running them
`VERIFIED_LMFDB_JOBS` at a time (default and local maximum 2; CI uses 4). It sets
`LEAN_NUM_THREADS` from that budget or a smaller explicit value, which also bounds `lake test`, and runs
its Lean and Lake processes under `nice -n 10` outside CI.
`lake build VerifiedLmfdbTests.Fixtures.Cubic` checks and caches the saved certificate
module. `lake env lean tests/consumers/Cubic.lean` imports its compiled theorem.
`lake env lean tests/VerifiedLmfdbTests/Fixtures/Cubic.lean` performs a fresh source replay.
Neither replay uses `native_decide`. See [the certificate contract](CERTIFICATES.md)
for request identity, proof obligations, and the distinction between importing
trusted compiled artifacts and checking their source again.


For the local certificate examples use `make certificates` or
`lake -f lakefile.certificates.lean build CertifiedCurves`. The alternative
Lake configuration uses the same pinned Mathlib dependency and tracks JSON
input files for the examples and test fixtures.
