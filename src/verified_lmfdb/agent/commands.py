"""The `verified-lmfdb agent review` command and helpers shared with `agent worker`.

The worker is in `verified_lmfdb.agent.worker`. A reviewer runs a harness in a detached checkout of one pull request head with the diff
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
from verified_lmfdb.agent.github import GhError, GitHub, PullInfo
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
