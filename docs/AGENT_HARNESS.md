# Agent harness runner

`verified-lmfdb agent` starts an issue worker or a PR reviewer using Claude Code,
Codex, a command template, or the fake test harness. It follows `AGENTS.md` and
never merges, approves, uses `--admin`, or changes repository settings.

```bash
uv run --locked verified-lmfdb agent worker --issue next --dry-run
uv run --locked verified-lmfdb agent worker --issue next --max-issues 3
uv run --locked verified-lmfdb agent worker --issue 130 --dry-run
uv run --locked verified-lmfdb agent review --pr 150 --dry-run
```

Start with `--dry-run`: it reads GitHub and Git, prints the command, worktree,
claim and brief, and writes nothing. Run logs and proposals are ignored under
`.agent-runs/`. The parent uses the caller's GitHub login for a fixed set of writes;
the harness has no GitHub login by default.

## Worker

`agent worker --issue N` reads the issue's `Branch: queue/N-slug` line and its
`Blocked by:` dependencies. Closed issues, maintainer-labelled or mechanical
issues, and open issue prerequisites refuse with exit 3 unless `--force`. An open
PR prerequisite permits stacking on that PR's branch. Only a merged PR satisfies
a closed PR dependency: an abandoned PR or a branch with no PR remains blocked.
Multiple open PR bases refuse. Use `--branch` only when the issue has no branch
line; `--base` defaults to `origin/main`.

The worker creates a worktree beside the checkout (or at `--worktree`) and claims
only after an existing path is checked as this repository's worktree root on the
claimed branch. An unrelated repository or a checkout subdirectory refuses before
any claim or harness launch. It rechecks the boundary immediately before launch.
It claims
by the issue-comment protocol: first `Claim:` wins while none is active; a
`Release: ID` ends that claim. It rereads all comments in ID order and starts only
if its own claim is active. A losing claimant deletes its comment and exits 4.
An existing claim refuses without posting; `--resume-claim ID` continues only
that exact active claim on the same branch and worktree.

After winning it sets `status:in-progress`, removing all other queue status labels,
and runs the harness under the local CPU policy and timeout. The brief includes
the issue, `AGENTS.md`, claim, worktree, base and build-lock instructions. The
harness commits its work and writes `$VERIFIED_LMFDB_AGENT_RUN/pr.md`: a title,
a blank line, and a description containing `Closes #N`. It does not push or post.

The parent then checks the active claim, repository, branch and clean worktree,
pushes the exact commit to the claimed branch without force, opens the proposed
PR against the planned base, and sets `status:in-review` as the only status label.
A missing proposal, dirty or switched checkout, lost claim or publication error
fails the run. The claim remains active while its PR is open.

### Loop mode

`--issue next` selects the lowest numbered unclaimed `queue` issue marked ready,
or blocked only on a stackable PR, with no maintainer/mechanical label and a
branch line. It skips issues already tried and issues naming files changed by
an earlier PR of this loop, unless stacked on that PR. A failed file-list read
is retried once; if still unknown, the loop makes no further picks.

By default it works one issue. `--max-issues N` caps the count; `--until-idle`
(alias `--loop`) continues until no issue qualifies. It also stops at
`--deadline SECONDS`, at `.agent-runs/STOP`, after two lost claims in succession,
or after a failed run unless `--keep-going`. A single lost claim moves on.
The deadline caps the last harness's runtime; process termination has its own
grace period. The summary lists issue, claim, branch, PR, exit, time and result.

`--branch`, `--worktree`, `--resume-claim` and `--force` need a numeric issue.
`--max-issues`, `--until-idle`, `--deadline` and `--keep-going` need `--issue next`.
The overlap check knows only paths explicitly named in issue bodies and PRs opened
by this loop. Issues run serially; the loop never waits for review or merges.

## Reviewer

`agent review --pr N` captures the base and head commits together and reads the
diff for that immutable pair. It fetches the TauCetiReview rubrics at
`--rubrics-ref` (default `main`), `_common.md` first. The brief includes those
rubrics and up to 300,000 diff characters, with the pinned local diff command
for any omitted portion.

The review checkout must belong to this repository, be detached at the exact
captured head, and be clean. Existing empty directories, other repositories,
other commits, branches and modified checkouts refuse before harness launch.
The harness writes `review.md` to its run directory, beginning with
`Verdict: Approve` or `Verdict: Changes Requested`. The parent posts a `COMMENT`
review using explicit `commit_id=HEAD` and adds the reviewed base branch and
commit plus the marker `<!-- verified-lmfdb agent review head=SHA -->`. A review
is bound to the exact pinned base and head. Only the runner's own reviews
count toward review completion. A retargeted PR can be reviewed
again at the same head. Fake harness runs publish `Simulation:` results that
cannot authorize a merge and do not block a real reviewer.

A reservation for each base and head is serialized under a file lock. Active
runs refuse, even with `--force`. Dead reservations can be reclaimed. Failed
harness runs, missing findings and failed posts release the reservation for a
normal retry. Only a confirmed review becomes a completed reservation.
`--force` can rerun a completed diff or a closed PR.

## Harnesses and credentials

Adapters reject bypass flags, including `--yolo`, `danger-full-access`, and
arguments containing `dangerously`. Flags were checked against Claude Code
2.1.335 and Codex CLI 0.172.0; recheck after upgrading.

- `claude` uses `-p --permission-mode dontAsk --permission-prompts none`, stream
  JSON output and explicit tool allow/deny lists. Workers may edit and commit,
  run package tools and builds through the lock. GitHub writes and pushes are
  denied; the parent performs them. Reviewers may read and write findings, and
  run read-only Git commands. The run directory is added to allowed directories.
- `codex` uses `exec --sandbox workspace-write --cd DIR`, JSON output, and a
  final-message file. The run directory is writable, and workers also get the
  shared Git directory for commits. Workers enable command network access for
  dependency downloads; reviewers keep it off. Refused commands return to the
  model without an interactive approval prompt.
- `command --command-template ...` accepts `{workdir}`, `{prompt_file}`,
  `{run_dir}`, `{number}`, `{role}` and `{model}`. It receives the brief on stdin.
  Its sandbox behavior depends on the supplied command.
- `fake` commits a dummy file and writes a proposal, or writes dummy findings.
  Tests use stand-in GitHub and a local bare Git remote; no real API is contacted.

The child environment removes standard GitHub tokens, SSH agent and askpass
variables. It supplies an empty `GH_CONFIG_DIR`, disables Git prompts and resets
Git credential helpers. `--token-env NAME` explicitly supplies a separately
chosen token as the child's `GH_TOKEN`; never use the maintainer's token for it.
The token value is not included in the runner's command or result logs.


### Optional GitHub App read token

The maintainer can install a GitHub App on the target repository with read
access to Contents, Pull requests and Issues. Keep its private key outside the
worktree and agent run directories. Provide a local JSON file containing the
App client ID, installation ID and path to the key.

```json
{
  "client_id": "Iv1.example",
  "installation_id": 123,
  "private_key": "/path/to/agent-app.pem"
}
```

Use `--github-app /path/to/agent-app.json` on `agent worker` or `agent review`.
The worker requests Contents, Pull requests and Issues read access. The reviewer
requests Contents and Pull requests read access. The runner confirms the token
is limited to the requested repository and scopes before passing it to the
child. It requests revocation when the run ends. The token expires after one
hour. A dry run lists the scopes without generating a token.

The parent still uses its own credentials for claim comments, Git pushes, PR
publication and review submission. GitHub requires Contents write access for
both pushes and merges, so a worker write token cannot enforce that split by
itself. Branch protections are a separate server-side control. The App key,
signed request, and installation token stay out of the runner's command, plan
and result records. A child can still print or transmit a credential it can
access, which is one reason this option grants only reads.

See the [installation token documentation](https://docs.github.com/en/apps/creating-github-apps/authenticating-with-a-github-app/generating-an-installation-access-token-for-a-github-app)
and GitHub's [permissions for merging pull requests](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request).

These changes prevent ordinary credential inheritance, not hostile code reading
credentials elsewhere on the host. Claude tool rules and Codex's workspace-write
mode do not hide every readable credential file or the macOS keychain from every
possible child. The shared Git directory is also writable by workers. A hostile
harness needs the narrow token and OS-level isolation tracked in #153; those are
not implemented here. The parent-only API design does not claim to replace that
boundary. Do not pass this runner an untrusted arbitrary command expecting isolation.

## Runtime and logs

The harness has its own process group. The parent removes `CI` and inherited
build-lock ownership and applies the local CPU cap. Every Lake command must use
`verified-lmfdb lean lock` (or a Makefile entry point that takes it).
`--timeout` defaults to four hours for workers and 45 minutes for reviewers.
On timeout the whole group receives TERM; surviving descendants receive KILL
after ten seconds even when the group leader exited during that grace period.

Each ignored run directory contains `brief.md`, `command.json`, `stdout.log`,
`stderr.log`, and `result.json`, plus the proposal/findings and empty gh config.
Worktrees remain for inspection. Exit codes are 0 success, 1 harness/publication
failure, 2 usage/Git/API error, 3 refused, 4 claim lost/already held, 124 timeout,
and 127 missing harness executable.

The parent's GitHub writes are claims (and withdrawal), status labels, PR creation
and commit-pinned comment reviews. Its Git writes create worktrees/branches,
fetch, and push the claimed branch. There is no merge, approve, force-push,
branch-protection or settings operation.
