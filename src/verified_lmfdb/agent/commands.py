"""The `verified-lmfdb agent worker` and `agent review` commands.

A worker claims a queue issue by the protocol of `AGENTS.md`, creates its own
worktree and branch, and runs a harness there with the issue body as its brief. A
reviewer runs a harness in a detached checkout of one pull request head with the diff
and the TauCeti review rubrics, and the harness posts one comment review through
`gh`. Neither command merges, approves, uses `--admin` or changes a setting, and both
tell the harness the same. Exit codes are in `verified_lmfdb.agent.run`.
"""

import json
import os
import shlex
import subprocess
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.agent import github
from verified_lmfdb.agent.github import GhError, GitHub, IssueInfo, PullInfo
from verified_lmfdb.agent.harness import (
    HARNESSES,
    BypassRefused,
    Command,
    Harness,
    Invocation,
    build,
    harness,
)
from verified_lmfdb.agent.run import (
    CLAIM_LOST,
    NOT_FOUND,
    OK,
    REFUSED,
    RUNS,
    USAGE,
    Outcome,
    available,
    execute,
    run_dir,
)
from verified_lmfdb.lean import cpu
from verified_lmfdb.paths import checkout
from verified_lmfdb.queue.sync import REPO

WORKER_TIMEOUT = 4 * 60 * 60.0
REVIEW_TIMEOUT = 45 * 60.0
MAX_DIFF = 300_000
"""Characters of the diff put in a review brief; a longer diff is cut there."""

HarnessOption = Annotated[
    str,
    typer.Option("--harness", help=f"the harness to run: {', '.join(HARNESSES)}"),
]
TemplateOption = Annotated[
    str | None,
    typer.Option(
        help="for --harness command: the command line, with {workdir}, "
        "{prompt_file}, {run_dir}, {number}, {role} and {model} placeholders; the "
        "brief is also given on stdin",
    ),
]
ModelOption = Annotated[
    str | None, typer.Option(help="the model, passed to the harness's --model")
]
RepoOption = Annotated[str, typer.Option(help="the repository as owner/name")]
DryRunOption = Annotated[
    bool,
    typer.Option(
        "--dry-run",
        help="print the command, worktree, brief and claim comment; only read GitHub",
    ),
]
RemoteOption = Annotated[str, typer.Option(help="the Git remote of the repository")]


def git(root: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args], capture_output=True, text=True, check=check
    )


def fail(message: str, code: int) -> typer.Exit:
    typer.echo(message, err=True)
    return typer.Exit(code)


def worktrees_dir(root: Path) -> Path:
    """Where the runner puts worktrees by default: beside the checkout."""
    return root.parent / f"{root.name}-worktrees"


def common_git_dir(root: Path) -> Path:
    """The Git directory a worktree of `root` writes its commits and refs to."""
    out = git(root, "rev-parse", "--path-format=absolute", "--git-common-dir")
    return Path(out.stdout.strip())


def adapter(name: str, template: str | None) -> Harness:
    try:
        return harness(name, template)
    except ValueError as error:
        raise fail(str(error), USAGE) from None


def command_for(chosen: Harness, run: Invocation) -> Command:
    try:
        return build(chosen, run)
    except (BypassRefused, ValueError) as error:
        raise fail(str(error), USAGE) from None


def show(command: Command) -> str:
    stdin = f" < {shlex.quote(str(command.stdin))}" if command.stdin else ""
    return shlex.join(cpu.niceness(command.argv)) + stdin


def duration(seconds: float) -> str:
    return f"{seconds / 60:g} minutes"


def worker_brief(
    repo: str,
    issue: IssueInfo,
    branch: str,
    worktree: Path,
    claim: str,
    timeout: float,
) -> str:
    """The fixed preamble, then the issue body: what a worker gets on stdin."""
    n = issue.number
    return f"""\
You are a work-queue worker for issue #{n} of {repo}: {issue.title}

Fixed rules from the runner. They add to AGENTS.md and never replace it.
- Read AGENTS.md in this worktree first and follow it, in particular its work
  queue and pull request sections.
- You hold the active claim on #{n}: {claim}. Do not post another Claim: comment.
  Your worktree is {worktree} on branch {branch}. Work only there and only on that
  branch.
- Local CPU cap: Lean uses LEAN_NUM_THREADS={cpu.thread_budget()} threads at lower
  priority. Run every Lake command through the build lock:
  `uv run --locked verified-lmfdb lean lock -- lake ...`. `make test-lean`,
  `verified-lmfdb lean check` and `lean style` take the lock themselves. Never run
  `lake` directly.
- When the change is ready, push with `git push -u origin {branch}` and open a pull
  request with `gh pr create`, its description saying `Closes #{n}`. A comment that
  waits on something says what it waits on.
- Never merge, approve, use `--admin`, force-push, edit labels, or change branch
  protection or repository settings. If the work needs any of that, say so in a
  comment on #{n} and stop.
- The run is killed after {duration(timeout)}. Commit in small steps.

The issue body follows. It is your brief.

---

{issue.body.rstrip()}
"""


def worker(
    issue: Annotated[int, typer.Option(help="the queue issue to work on")],
    harness_name: HarnessOption = "claude",
    branch: Annotated[
        str | None,
        typer.Option(help="the branch, if the issue body has no `Branch:` line"),
    ] = None,
    base: Annotated[
        str, typer.Option(help="where a new branch starts; `origin/...` is fetched")
    ] = "origin/main",
    worktree: Annotated[
        Path | None,
        typer.Option(help="the worktree path (default: beside the checkout)"),
    ] = None,
    timeout: Annotated[
        float, typer.Option(help="kill the harness after this many seconds")
    ] = WORKER_TIMEOUT,
    model: ModelOption = None,
    command_template: TemplateOption = None,
    repo: RepoOption = REPO,
    remote: RemoteOption = "origin",
    resume_claim: Annotated[
        int | None,
        typer.Option(
            help="continue under this existing claim comment, which must be the "
            "active claim and name the same branch and worktree",
        ),
    ] = None,
    dry_run: DryRunOption = False,
    force: Annotated[
        bool,
        typer.Option(
            "--force",
            help="take an issue that is blocked, closed or waits on the maintainer",
        ),
    ] = False,
) -> None:
    """Claim a queue issue and run a coding-agent harness on it in its own worktree.

    The worker refuses an issue that is closed, blocked by an open issue, or labelled
    `needs-decision` or `user-action`, unless `--force`. It posts `Claim: <branch>
    <worktree>`, rereads the comments and replays them as `AGENTS.md` says; it
    starts only if its comment is the active claim, and otherwise deletes it and
    exits with 4. An issue that already has an active claim is left alone (exit 4)
    unless `--resume-claim` names that claim, for example to rerun after a timeout. The winner sets `status:in-progress`, creates the worktree and
    branch, and runs the harness with a fixed preamble and the issue body on stdin,
    under the local CPU cap and the time limit. Logs go to `.agent-runs/`.

    Exit codes: 0 done, 1 harness failed, 2 usage or Git error, 3 refused, 4 claim
    lost, 124 timed out, 127 harness not found.
    """
    root = checkout()
    chosen = adapter(harness_name, command_template)
    client = GitHub(repo)
    try:
        info = client.issue(issue)
        reasons = github.refusals(info, client.open_blockers(info))
    except GhError as error:
        raise fail(str(error), USAGE) from None
    if reasons and not force:
        raise fail(
            "Refusing to work on it: " + "; ".join(reasons) + ". Pass --force to "
            "take it anyway.",
            REFUSED,
        )
    branch = branch or github.branch_of(issue, info.body)
    if branch is None:
        raise fail(
            f"Issue #{issue} names no branch: its body has no `Branch: queue/"
            f"{issue}-slug` line and no `queue/{issue}-...` name. Add one to the "
            f"issue or pass --branch.",
            USAGE,
        )
    path = (worktree or worktrees_dir(root) / branch.replace("/", "-")).absolute()
    try:
        claim = github.claim_text(branch, str(path))
    except ValueError as error:
        raise fail(str(error), USAGE) from None
    exists = path.exists()
    if exists:
        current = git(path, "rev-parse", "--abbrev-ref", "HEAD", check=False)
        if current.returncode != 0 or current.stdout.strip() != branch:
            raise fail(
                f"{path} exists and is not a worktree on {branch}; pass --worktree",
                USAGE,
            )
    has_branch = (
        git(
            root, "show-ref", "--verify", "--quiet", f"refs/heads/{branch}", check=False
        ).returncode
        == 0
    )
    run = run_dir(root, "worker", issue, chosen.name)
    invocation = Invocation(
        role="worker",
        number=issue,
        workdir=path,
        prompt_file=run / "brief.md",
        run_dir=run,
        writable=(common_git_dir(root),),
        model=model,
    )
    command = command_for(chosen, invocation)
    try:
        comments = client.comments(issue)
    except GhError as error:
        raise fail(str(error), USAGE) from None
    held = github.active_claim(comments)
    if resume_claim is not None:
        body = next((c.body for c in comments if c.id == resume_claim), "")
        if held != resume_claim or github.first_line(body) != claim:
            raise fail(
                f"--resume-claim {resume_claim} must be the active claim on #{issue} "
                f"and read `{claim}`; the active claim is {held}.",
                CLAIM_LOST,
            )
    elif held is not None:
        raise fail(
            f"#{issue} is already claimed by comment {held}. Not posting a claim. "
            f"To continue that claim's work, pass --resume-claim {held}.",
            CLAIM_LOST,
        )

    if dry_run:
        brief = worker_brief(
            repo, info, branch, path, "comment <claim comment ID>", timeout
        )
        if exists:
            where = "exists"
        elif has_branch:
            where = f"would be created on the existing branch {branch}"
        else:
            where = f"would be created with a new branch {branch} from {base}"
        typer.echo("Dry run: nothing runs, and nothing is written to GitHub or Git.")
        if reasons:
            typer.echo("Forced past: " + "; ".join(reasons))
        typer.echo(f"Issue: #{issue} {info.title}")
        typer.echo(f"Worktree: {path} ({where})")
        if resume_claim is None:
            typer.echo(f"Claim comment: {claim}")
        else:
            typer.echo(f"Claim comment: {resume_claim} (exists, active)")
        typer.echo("After winning the claim: set status:in-progress on the issue")
        typer.echo(f"Run logs: {run}")
        typer.echo(f"Time limit: {timeout:g} seconds")
        typer.echo(f"Command (in {command.cwd}):")
        typer.echo(f"  {show(command)}")
        if not available(command):
            typer.echo(f"warning: {command.argv[0]} is not on PATH")
        typer.echo("Brief:")
        typer.echo(brief)
        return

    if not available(command):
        raise fail(f"{command.argv[0]} is not on PATH", NOT_FOUND)
    if base.startswith(f"{remote}/") and not has_branch and not exists:
        fetched = git(root, "fetch", remote, check=False)
        if fetched.returncode != 0:
            raise fail(f"git fetch {remote} failed: {fetched.stderr.strip()}", USAGE)

    record: dict[str, object] = {
        "role": "worker",
        "issue": issue,
        "repo": repo,
        "harness": chosen.name,
        "branch": branch,
        "worktree": str(path),
        "forced_past": reasons,
    }
    if resume_claim is not None:
        mine = resume_claim
    else:
        try:
            mine = client.post_comment(issue, claim)
        except GhError as error:
            raise fail(f"Claiming #{issue} failed: {error}", USAGE) from None
    record["claim_comment"] = mine
    try:
        active = github.active_claim(client.comments(issue))
    except GhError as error:
        if resume_claim is None:
            client.delete_comment(mine)
        raise fail(
            f"Rereading the comments of #{issue} failed: {error}. Deleted the claim "
            f"comment {mine}.",
            USAGE,
        ) from None
    if active != mine:
        if resume_claim is not None:
            raise fail(
                f"Comment {mine} is not the active claim on #{issue} "
                f"(the active claim is {active}).",
                CLAIM_LOST,
            )
        client.delete_comment(mine)
        raise fail(
            f"Lost the claim on #{issue}: comment {active} is the active claim, so "
            f"this worker deleted its own claim comment {mine} and did not start.",
            CLAIM_LOST,
        )
    typer.echo(f"Holding the claim on #{issue} with comment {mine}.")

    if not exists:
        args = ["worktree", "add"]
        args += [str(path), branch] if has_branch else ["-b", branch, str(path), base]
        added = git(root, *args, check=False)
        if added.returncode != 0:
            client.delete_comment(mine)
            raise fail(
                f"git {' '.join(args)} failed: {added.stderr.strip()}. Deleted the "
                f"claim comment {mine}.",
                USAGE,
            )
    client.mark_in_progress(info)

    run.mkdir(parents=True)
    brief = worker_brief(repo, info, branch, path, f"comment {mine}", timeout)
    invocation.prompt_file.write_text(brief)
    typer.echo(f"Running {chosen.name} in {path}; logs in {run}.")
    finish(execute(command, run, timeout, record), run)


def review_brief(
    repo: str,
    pull: PullInfo,
    diff: str,
    rubrics: list[tuple[str, str]],
    rubrics_ref: str,
) -> str:
    """The fixed preamble, the PR, its diff and the rubrics: what a reviewer gets."""
    n = pull.number
    marker = github.REVIEW_MARKER.format(head=pull.head)
    if len(diff) > MAX_DIFF:
        diff = (
            diff[:MAX_DIFF]
            + f"\n[diff cut at {MAX_DIFF} characters; read the rest with "
            f"`gh pr diff {n}`]\n"
        )
    sections = "\n\n".join(f"### Rubric `{name}`\n\n{text}" for name, text in rubrics)
    return f"""\
You review pull request #{n} of {repo}: {pull.title}
Head {pull.head} ({pull.head_ref} into {pull.base_ref}). The working directory is a
detached checkout of that head.

Fixed rules from the runner. They add to AGENTS.md and never replace it.
- Read AGENTS.md here first: it holds the project's rules, which the change must
  follow.
- Judge the diff below against each rubric below, the TauCeti review rubrics
  ({github.RUBRICS_REPO} at {rubrics_ref}). Where a rubric asks for a verdict such as
  `block` or `request_changes`, write the verdict in the review text.
- Post your findings as exactly one comment review: write the body to a file and run
  `gh pr review {n} --comment --body-file <file>`. The body's first line must be
  exactly:
  {marker}
- Never approve, request changes through GitHub's review state, merge, push,
  commit, use `--admin`, or change labels or settings. Do not edit the PR's files.

## Description

{pull.body.rstrip()}

## Diff

```diff
{diff}
```

## Rubrics

{sections}
"""


def review(
    pr: Annotated[int, typer.Option(help="the pull request to review")],
    harness_name: HarnessOption = "codex",
    timeout: Annotated[
        float, typer.Option(help="kill the harness after this many seconds")
    ] = REVIEW_TIMEOUT,
    rubrics_ref: Annotated[
        str, typer.Option(help=f"the {github.RUBRICS_REPO} ref to read rubrics from")
    ] = "main",
    worktree: Annotated[
        Path | None,
        typer.Option(help="the detached checkout path (default: beside the checkout)"),
    ] = None,
    model: ModelOption = None,
    command_template: TemplateOption = None,
    repo: RepoOption = REPO,
    remote: RemoteOption = "origin",
    dry_run: DryRunOption = False,
    force: Annotated[
        bool,
        typer.Option(
            "--force",
            help="review a closed PR, or a head that already has an agent review",
        ),
    ] = False,
) -> None:
    """Run a coding-agent harness as a reviewer of one pull request head.

    The harness runs in a detached checkout of the head, gets the PR description,
    its diff and the TauCeti review rubrics on stdin, and posts one comment review
    through `gh pr review --comment`, marked with the head it reviewed. There is one
    reviewer run per head: a head that has a marked review on GitHub or a run
    recorded in `.agent-runs/reviews/` is refused unless `--force`.

    Exit codes: 0 done, 1 harness failed, 2 usage or Git error, 3 refused, 124
    timed out, 127 harness not found.
    """
    root = checkout()
    chosen = adapter(harness_name, command_template)
    client = GitHub(repo)
    try:
        pull = client.pull(pr)
        reviewed = client.reviewed_heads(pr)
    except GhError as error:
        raise fail(str(error), USAGE) from None
    marker_file = root / RUNS / "reviews" / f"{pr}-{pull.head}.json"
    reasons = []
    if pull.state != "open" or pull.merged:
        reasons.append(f"#{pr} is {'merged' if pull.merged else pull.state}")
    if pull.head in reviewed:
        reasons.append(f"head {pull.head} of #{pr} already has an agent review")
    if marker_file.exists():
        reasons.append(f"a review of head {pull.head} already ran ({marker_file})")
    if reasons and not force:
        raise fail(
            "Refusing to review it: " + "; ".join(reasons) + ". Pass --force to "
            "review it anyway.",
            REFUSED,
        )
    try:
        diff = client.diff(pr)
        rubrics = client.rubrics(rubrics_ref)
    except GhError as error:
        raise fail(str(error), USAGE) from None
    path = (
        worktree or worktrees_dir(root) / f"review-{pr}-{pull.head[:12]}"
    ).absolute()
    run = run_dir(root, "review", pr, chosen.name)
    invocation = Invocation(
        role="reviewer",
        number=pr,
        workdir=path,
        prompt_file=run / "brief.md",
        run_dir=run,
        model=model,
    )
    command = command_for(chosen, invocation)
    brief = review_brief(repo, pull, diff, rubrics, rubrics_ref)

    if dry_run:
        typer.echo("Dry run: nothing runs, and nothing is written to GitHub or Git.")
        if reasons:
            typer.echo("Forced past: " + "; ".join(reasons))
        typer.echo(f"Pull request: #{pr} {pull.title} at {pull.head}")
        state = "exists" if path.exists() else "would be created, detached"
        typer.echo(f"Worktree: {path} ({state})")
        typer.echo(f"Run logs: {run}")
        typer.echo(f"Time limit: {timeout:g} seconds")
        typer.echo(f"Command (in {command.cwd}):")
        typer.echo(f"  {show(command)}")
        if not available(command):
            typer.echo(f"warning: {command.argv[0]} is not on PATH")
        typer.echo("Brief:")
        typer.echo(brief)
        return

    if not available(command):
        raise fail(f"{command.argv[0]} is not on PATH", NOT_FOUND)
    if not path.exists():
        have = git(root, "cat-file", "-e", f"{pull.head}^{{commit}}", check=False)
        if have.returncode != 0:
            fetched = git(root, "fetch", remote, f"pull/{pr}/head", check=False)
            if fetched.returncode != 0:
                raise fail(
                    f"git fetch {remote} pull/{pr}/head failed: "
                    f"{fetched.stderr.strip()}",
                    USAGE,
                )
        added = git(
            root, "worktree", "add", "--detach", str(path), pull.head, check=False
        )
        if added.returncode != 0:
            raise fail(f"git worktree add failed: {added.stderr.strip()}", USAGE)
    marker_file.parent.mkdir(parents=True, exist_ok=True)
    try:
        # Created exclusively, so two reviewer runs of one head never both start.
        descriptor = os.open(marker_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    except FileExistsError:
        if not force:
            raise fail(f"a review of head {pull.head} already ran", REFUSED) from None
        descriptor = os.open(marker_file, os.O_WRONLY | os.O_TRUNC)
    with os.fdopen(descriptor, "w") as handle:
        handle.write(json.dumps({"pr": pr, "head": pull.head, "run": str(run)}) + "\n")

    run.mkdir(parents=True)
    invocation.prompt_file.write_text(brief)
    record: dict[str, object] = {
        "role": "reviewer",
        "pr": pr,
        "repo": repo,
        "head": pull.head,
        "harness": chosen.name,
        "worktree": str(path),
        "rubrics_ref": rubrics_ref,
        "forced_past": reasons,
    }
    typer.echo(f"Running {chosen.name} on #{pr} at {pull.head}; logs in {run}.")
    finish(execute(command, run, timeout, record), run)


def finish(outcome: Outcome, run: Path) -> None:
    """Report the run's outcome and exit with its code."""
    if outcome.code == OK:
        typer.echo(f"The harness finished. Logs: {run}")
        return
    if outcome.timed_out:
        message = "the time limit ran out and the runner killed the harness"
    elif outcome.harness_code is None:
        message = "the harness could not be started"
    else:
        message = f"the harness exited with {outcome.harness_code}"
    raise fail(f"{message}. Logs: {run}", outcome.code)
