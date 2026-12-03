# Agent harness runner

`verified-lmfdb agent` starts a coding-agent harness (Claude Code, Codex, or any
command) as a work-queue issue worker or as a pull request reviewer. It follows the
work queue rules of [`AGENTS.md`](../AGENTS.md) and never merges, approves, uses
`--admin` or changes a setting.

```bash
uv run --locked verified-lmfdb agent worker --harness claude --issue 130 --dry-run
uv run --locked verified-lmfdb agent worker --harness claude --issue 130
uv run --locked verified-lmfdb agent worker --harness claude --issue next --dry-run
uv run --locked verified-lmfdb agent worker --harness claude --issue next --max-issues 3
uv run --locked verified-lmfdb agent review --harness codex --pr 150 --dry-run
uv run --locked verified-lmfdb agent review --harness codex --pr 150
```

Always look at `--dry-run` first. It prints the exact command line, the worktree, the
claim comment and the whole brief. It reads the issue or pull request (and for a
review the diff and the rubrics) with `gh api`, and writes nothing to GitHub, Git or
the disk, and runs no harness.

## Worker

`agent worker --issue N` does the following, in order:

1. Reads the issue. It refuses (exit 3) an issue that is closed, is a pull request,
   is labelled `needs-decision`, `user-action` or `mechanical` (a mechanical change
   needs a freeze window that a person announces), has an open `Blocked by:` issue,
   or would stack on more than one open PR, unless `--force`.
2. Finds the branch on the issue body's `Branch: queue/N-slug` line, read with
   `(?m)^Branch:\s*(queue/\S+)` (trailing punctuation dropped). A branch named
   anywhere else does not count. Without the line it stops (exit 2); add the line to
   the issue or pass `--branch`.
3. Picks the worktree, by default `<checkout>-worktrees/queue-N-slug` beside the
   checkout (`--worktree` to choose another). An existing path must be a worktree on
   that branch.
4. Claims the issue. If the comments already hold an active claim, it stops with 4
   and posts nothing. Otherwise it posts `Claim: <branch> <worktree>`, rereads every
   comment and replays them in ID order as `AGENTS.md` says. If its own comment is
   not the active claim, it deletes the comment and exits with 4 without touching
   Git. To rerun on an issue it already holds (after a timeout, say), pass
   `--resume-claim ID`: that comment must be the active claim and name the same
   branch and worktree, and no new comment is posted.
5. Creates the worktree, on the existing local branch or as a new branch from
   `--base` (default `origin/main`, fetched first; see stacking below for the
   exception), and sets `status:in-progress`
   (removing `status:ready`), as the claim holder does. If Git refuses the worktree,
   it deletes the claim comment and exits with 2.
6. Runs the harness in the worktree. The brief on stdin is a short fixed preamble,
   then the issue body. The preamble points to `AGENTS.md`, names the claim comment,
   the worktree and branch, states the CPU cap, requires every Lake command to go
   through `verified-lmfdb lean lock`, tells the agent to open its PR against the
   right base with `Closes #N` and then stop without waiting for a review, and
   forbids merging, approving, `--admin`, force-pushes, label edits and settings
   changes.
7. After a run that exits with 0, looks up the open PR whose head is the branch. If
   there is one it sets `status:in-review` (dropping `status:in-progress`), as the
   holder does once the PR is open; if there is none, the run counts as failed
   (exit 1), because the agent stopped without a PR.

The worker does not release its claim at the end: the claim stays active while the
pull request is open, as `AGENTS.md` describes. It never waits for the review.

### Stacking

`AGENTS.md` bases a PR on an unmerged PR only when it depends on it. The worker
stacks only when the issue's `Blocked by:` line names an open pull request, by its
number (`Blocked by: #150`) or by its branch (`Blocked by: queue/128-build-lock`).
Then the branch starts from `origin/<that PR's branch>`, the brief tells the agent
to open its PR with `gh pr create --base <that branch>` and to say so in the
description. A `Blocked by:` issue that is still open blocks, even when its PR is
open: the issue must name the PR or branch to stack. A named branch with no open PR
has merged or gone and blocks nothing.

### Loop mode: `--issue next`

`--issue next` picks the lowest-numbered open `queue` issue that

- is labelled `status:ready`, or `status:blocked` only because it stacks on an open
  PR as above, and not `status:in-progress` or `status:in-review`;
- is not labelled `needs-decision`, `user-action` or `mechanical`;
- has no open `Blocked by:` issue and a `Branch:` line;
- has no active claim;
- has not been tried by this loop already;
- names no file in backticks (a path with a `/` or a `.lean`, `.py`, `.md`, `.toml`,
  `.yml` or `.json` file) that an open PR opened by this loop changes, unless it
  stacks on that PR.

It then claims it, works it to a PR exactly as `--issue N` does, and moves on.
Without more options it works one issue. `--max-issues N` works at most N, and
`--until-idle` (also spelled `--loop`) goes on until nothing is left. A loop stops
when:

- no issue qualifies (exit 0);
- `--max-issues` is reached (exit 0);
- `--deadline SECONDS` has passed since the loop started; the last run's time limit is
  cut to fit, so no run outlives the deadline (exit 0 unless a run failed);
- `.agent-runs/STOP` exists when the next issue would start (exit 0). Create it to
  stop a loop cleanly; it does not kill a running harness. Delete it before the next
  loop;
- it loses two claims in a row (exit 4). A single lost claim deletes the comment and
  moves on to the next issue;
- a run fails: the harness exits nonzero, hits its time limit, opens no PR, or the
  claim or worktree fails (the exit code of that run). `--keep-going` continues
  after a failed run instead; the loop then exits with the first failure's code.

At the end it prints the reason and a table of the issues it tried: issue, claim
comment, branch, PR URL, exit code, duration and result. `--dry-run` lists the issues
it skipped and why, and shows the issue it would pick as `--issue N --dry-run`
would; it claims nothing. `--branch`, `--worktree`, `--resume-claim` and `--force`
need `--issue N`; `--max-issues`, `--until-idle`, `--deadline` and `--keep-going`
need `--issue next`.

Limits of the loop:

- Two loops never take the same issue, because both follow the claim protocol; the
  loser withdraws. They may run at once, and their Lake builds take turns on the
  build lock of the shared dependency directory.
- The file-overlap check sees only the paths an issue names in its body, and only the
  PRs this loop opened. It does not know which files an issue will touch.
- The loop works issues one after another, never in parallel, and never comes back
  to an issue it tried. It does not wait for reviews, merge, or rebase earlier PRs.

## Reviewer

`agent review --pr N` reads the pull request, refuses (exit 3) a closed or merged one,
and allows one reviewer run per head: a head that already has a review starting with
the marker `<!-- verified-lmfdb agent review head=SHA -->` on GitHub, or a run
recorded in `.agent-runs/reviews/N-SHA.json`, is refused unless `--force`. The record
is created exclusively before the harness starts, so two runs never review one head.

The harness runs in a detached worktree of the head (`<checkout>-worktrees/review-N-
SHA12`; the head is fetched as `pull/N/head` if it is not local). Its brief is the
fixed preamble, the PR description, the diff (cut at 300,000 characters) and the
review rubrics of
[TauCetiProject/TauCetiReview](https://github.com/TauCetiProject/TauCetiReview/tree/main/rubrics)
at `--rubrics-ref` (default `main`): `_common.md` first, then each angle file. The
rubrics are read at run time and are not stored in this repository. The harness posts
its findings itself as one comment review, `gh pr review N --comment --body-file
FILE`, starting with the marker. Verdicts such as `block` go in the review text; a
reviewer never approves or requests changes through GitHub's review state.

## Harnesses

`--harness` chooses the adapter. Each builds the harness's non-interactive command
line, and every command line is checked before it runs: one that contains a
permission-bypass flag (`--dangerously-skip-permissions`,
`--allow-dangerously-skip-permissions`, `bypassPermissions`,
`--dangerously-bypass-approvals-and-sandbox`, `danger-full-access`, `--yolo`, or any
argument mentioning "dangerously") is refused with exit 2.

The flags were checked against Claude Code 2.1.335 (`claude --help`) and Codex CLI
0.172.0 (`codex exec --help`). Recheck them after upgrading either tool.

- `claude`: `claude -p --permission-mode dontAsk --permission-prompts none
  --output-format stream-json --verbose [--model M] --allowedTools ...
  --disallowedTools ...`, brief on stdin. In `dontAsk` mode a tool runs only when an
  allow rule names it, and with `--permission-prompts none` nothing that would prompt
  is approved. Deny rules win over allow rules.
  - A worker may read, edit and write files, run `git`, run `uv run --locked ...`,
    `uv sync --locked`, and the `make` targets `check`, `test`, `test-lean`,
    `certificates` and `test-certificates`, view issues, PRs and runs, comment on the
    issue and PRs, and open a PR with `gh pr create`. It may not run `lake` directly
    (it goes through `uv run --locked verified-lmfdb lean lock -- lake ...`),
    `gh api`, `gh repo`, `gh pr merge`, `gh pr review`, `gh issue edit/close/delete`,
    `gh secret/variable/ruleset/workflow`, anything with `--admin`, force-pushes,
    `git config` or `git worktree`. These rules limit which tools the agent calls; they
    are not an operating-system sandbox. `uv run --locked` and `make` run project code
    with the user's rights.
  - A reviewer may read files, write files (for its review body), run `git log`,
    `git diff` and `git show`, `gh pr view/diff N`, and `gh pr review N --comment
    ...`. It may not edit files, commit, push, approve, request changes, or run any
    other command.
- `codex`: `codex exec --sandbox workspace-write -c
  sandbox_workspace_write.network_access=true --cd DIR [--add-dir GIT_DIR] [--model
  M] --json --output-last-message RUN/last-message.md -`, brief on stdin. Commands run
  in Codex's sandbox: they may write only the working directory and, for a worker, the
  checkout's common Git directory (which a worktree commits to); network access is on
  so that `gh` and `git push` work. `codex exec` never asks for approval; a command
  the sandbox refuses fails and the model sees the failure. Codex has no per-command
  allow list here, so what a Codex agent runs inside the sandbox is limited by the
  brief, not by rules: it could run `gh` commands the brief forbids. Prefer `claude`
  where that matters. Codex's sandbox may block `gh`'s access to the macOS keychain;
  that has not been tried in a live run yet.
- `command --command-template '...'`: any other harness. The template is split like a
  shell command and may use `{workdir}`, `{prompt_file}`, `{run_dir}`, `{number}`,
  `{role}` and `{model}`. The brief is also on stdin. The runner cannot know that
  harness's permission model, so choose its flags with care; bypass flags are refused
  as above.
- `fake`: `python -m verified_lmfdb.agent.fake`, a stand-in used by the tests. It
  prints its brief and environment and can sleep or fail on request.

## Environment, time limit and logs

The harness runs under `nice -n 10` in a process group of its own, with
`LEAN_NUM_THREADS` and `VERIFIED_LMFDB_JOBS` set to the local CPU cap (default 2) and
`VERIFIED_LMFDB_AGENT_RUN` naming its run directory. `CI` and an inherited
`VERIFIED_LMFDB_BUILD_LOCK` are removed, so the [build lock](BUILD.md#the-build-lock)
and the cap apply to every Lake command the agent runs through `lean lock`.

`--timeout SECONDS` (default 4 hours for a worker, 45 minutes for a reviewer) kills
the whole process group: SIGTERM, then SIGKILL 10 seconds later.

Each run writes `.agent-runs/<time>-<worker|review>-<N>-<harness>-<pid>/` in the
checkout, which Git ignores: `brief.md`, `command.json` (argv, working directory,
the environment the runner set and the time limit), `stdout.log`, `stderr.log`, and
`result.json` (exit codes, whether the time limit killed it, start and end times,
the claim comment). Worktrees stay after the run; remove them with `git worktree
remove`.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | The harness ran and exited with 0 (or a dry run finished). |
| 1 | The harness exited with a nonzero code, or exited with 0 but opened no PR (see `result.json`). |
| 2 | Bad options, a refused command line, no branch, or a Git or `gh` error. |
| 3 | Refused: closed, blocked, mechanical or maintainer-labelled issue; closed PR; head already reviewed. |
| 4 | Lost the claim, or the issue is already claimed; a loop: two lost claims in a row. |
| 124 | The time limit ran out and the runner killed the harness. |
| 127 | The harness executable is not on `PATH`. |

## What the runner itself writes

On GitHub, only the worker's claim comment (and its deletion when the claim is lost
or Git fails) and the status labels `status:in-progress` and, once the PR is open,
`status:in-review`. It never merges, approves, uses
`--admin`, or changes labels other than the status, branch protection or settings;
those calls do not exist in the code. In Git, only `git fetch`, `git worktree add` and
a new branch. Everything else is the harness's own work under the limits above.
