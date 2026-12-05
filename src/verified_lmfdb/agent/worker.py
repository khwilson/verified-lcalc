"""The `verified-lmfdb agent worker` command: one queue issue, or the next ones.

With `--issue N` the worker takes that issue. With `--issue next` it picks the
lowest-numbered open queue issue that is ready, and with `--max-issues N` or
`--until-idle` (`--loop`) it goes on to the next one after each run. Every issue is
claimed by the comment protocol of `AGENTS.md`, worked in its own worktree and
branch, and left `status:in-review` once its pull request is open. The worker never
waits for a review, never merges and never uses `--admin`.
"""

import math
import re
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.agent import github
from verified_lmfdb.agent.commands import (
    AppOption,
    DryRunOption,
    HarnessOption,
    ModelOption,
    RemoteOption,
    RepoOption,
    TemplateOption,
    TokenOption,
    adapter,
    app_from,
    command_for,
    common_git_dir,
    duration,
    fail,
    git,
    show,
    show_app,
    token_from,
    worktrees_dir,
)
from verified_lmfdb.agent.credentials import App, AppTokenError, harness_token
from verified_lmfdb.agent.github import GhError, GitHub, IssueInfo
from verified_lmfdb.agent.harness import Command, Harness, Invocation
from verified_lmfdb.agent.run import (
    CLAIM_LOST,
    HARNESS_FAILED,
    NOT_FOUND,
    OK,
    REFUSED,
    RUNS,
    USAGE,
    available,
    execute,
    run_dir,
    write_result,
)
from verified_lmfdb.lean import cpu
from verified_lmfdb.paths import checkout
from verified_lmfdb.queue.sync import BLOCKED, IN_PROGRESS, IN_REVIEW, READY, REPO

WORKER_TIMEOUT = 4 * 60 * 60.0
STOP_FILE = "STOP"
"""A file of this name in `.agent-runs/` stops a loop before its next issue."""

PATH_TOKEN = re.compile(r"`([A-Za-z0-9_.][A-Za-z0-9_./-]*)`")


class Stop(Exception):
    """One issue cannot be worked; `code` is the exit code it maps to."""

    def __init__(self, message: str, code: int) -> None:
        super().__init__(message)
        self.code = code


@dataclass(frozen=True)
class Context:
    """What every issue of one `agent worker` call shares."""

    root: Path
    chosen: Harness
    client: GitHub
    repo: str
    remote: str
    base: str
    model: str | None
    token: str | None = None
    app: App | None = None


@dataclass(frozen=True)
class Plan:
    """How one issue would be worked: branch, worktree, base and claim comment.

    `stacked_on` is the open pull request named on the issue's `Blocked by:` line
    that the new branch starts from; its PR is then based on `pr_base`.
    """

    info: IssueInfo
    branch: str
    path: Path
    claim: str
    base: str
    pr_base: str
    stacked_on: int | None
    forced: tuple[str, ...]
    exists: bool
    has_branch: bool


@dataclass
class Attempt:
    """The outcome of one issue, a row of the summary table."""

    issue: int
    branch: str
    code: int = OK
    result: str = ""
    claim: int | None = None
    pr: str = ""
    pr_number: int | None = None
    seconds: float = 0.0


def worker_brief(repo: str, plan: Plan, claim: str, timeout: float) -> str:
    """The fixed preamble, then the issue body: what a worker gets on stdin."""
    issue = plan.info
    n = issue.number
    target = f"Base: {plan.pr_base}."
    if plan.stacked_on is not None:
        target += f" Stacked on #{plan.stacked_on}; say so in the description."
    return f"""\
You are a work-queue worker for issue #{n} of {repo}: {issue.title}

Fixed rules from the runner. They add to AGENTS.md and never replace it.
- Read AGENTS.md in this worktree first and follow it, in particular its work
  queue and pull request sections.
- You hold the active claim on #{n}: {claim}. Do not post another Claim: comment.
  Your worktree is {plan.path} on branch {plan.branch}. Work only there and only on
  that branch.
- Local CPU cap: Lean uses LEAN_NUM_THREADS={cpu.thread_budget()} threads
  at lower priority. Run every Lake command through the build lock:
  `uv run --locked verified-lmfdb lean lock -- lake ...`. `make test-lean`,
  `verified-lmfdb lean check` and `lean style` take the lock themselves. Never run
  `lake` directly.
- When the change is ready, commit it and write your PR proposal to
  `$VERIFIED_LMFDB_AGENT_RUN/pr.md`: the title on the first line, a blank line,
  then the description, including `Closes #{n}`. {target}
  The runner pushes this branch and opens the PR after validating the checkout
  and your claim. You have no GitHub login by default. Do not push or write to
  GitHub yourself. Then stop without waiting for a review.
- Never merge, approve, use `--admin`, force-push, edit labels, or change branch
  protection or repository settings. If the work needs any of that, say so in a
  comment on #{n} and stop without a pull request.
- The run is killed after {duration(timeout)}. Commit in small steps.

The issue body follows. It is your brief.

---

{issue.body.rstrip()}
"""


def plan_issue(
    ctx: Context,
    info: IssueInfo,
    *,
    branch: str | None = None,
    worktree: Path | None = None,
    force: bool = False,
) -> Plan:
    """Decide how to work `info`, or raise `Stop` saying why it cannot be."""
    try:
        blocking = ctx.client.blocking(info)
    except GhError as error:
        raise Stop(str(error), USAGE) from None
    reasons = github.refusals(info, blocking)
    if reasons and not force:
        raise Stop(
            "Refusing to work on it: " + "; ".join(reasons) + ". Pass --force to "
            "take it anyway.",
            REFUSED,
        )
    branch = branch or github.branch_of(info.body)
    if branch is None:
        raise Stop(
            f"Issue #{info.number} names no branch: its body has no "
            f"`Branch: queue/{info.number}-slug` line. Add one to the issue or pass "
            f"--branch.",
            USAGE,
        )
    path = (worktree or worktrees_dir(ctx.root) / branch.replace("/", "-")).absolute()
    try:
        claim = github.claim_text(branch, str(path))
    except ValueError as error:
        raise Stop(str(error), USAGE) from None
    exists = path.exists()
    if exists:
        check_worker_worktree(ctx.root, path, branch)
    found = git(
        ctx.root, "show-ref", "--verify", "--quiet", f"refs/heads/{branch}", check=False
    )
    prefix = f"{ctx.remote}/"
    if blocking.stack:
        stacked = blocking.stack[0]
        base = prefix + stacked.head_ref
        pr_base = stacked.head_ref
        stacked_on: int | None = stacked.number
    else:
        base = ctx.base
        pr_base = base.removeprefix(prefix)
        stacked_on = None
    return Plan(
        info=info,
        branch=branch,
        path=path,
        claim=claim,
        base=base,
        pr_base=pr_base,
        stacked_on=stacked_on,
        forced=tuple(reasons),
        exists=exists,
        has_branch=found.returncode == 0,
    )


def check_worker_worktree(root: Path, path: Path, branch: str) -> None:
    """Require this repository's worktree root and claimed branch before launch."""
    where = git(path, "rev-parse", "--show-toplevel", check=False)
    common = git(
        path, "rev-parse", "--path-format=absolute", "--git-common-dir", check=False
    )
    current = git(path, "branch", "--show-current", check=False)
    if (
        where.returncode
        or common.returncode
        or Path(where.stdout.strip()).resolve() != path.resolve()
        or Path(common.stdout.strip()).resolve() != common_git_dir(root).resolve()
    ):
        raise Stop(
            f"{path} is not a worktree root of this repository; pass --worktree", USAGE
        )
    if current.returncode or current.stdout.strip() != branch:
        raise Stop(
            f"{path} exists and is not a worktree on {branch}; pass --worktree", USAGE
        )


def check_claims(ctx: Context, plan: Plan, resume_claim: int | None) -> None:
    """Stop unless the issue has no active claim, or `resume_claim` is it."""
    n = plan.info.number
    try:
        comments = ctx.client.comments(n)
    except GhError as error:
        raise Stop(str(error), USAGE) from None
    held = github.active_claim(comments)
    if resume_claim is not None:
        body = next((c.body for c in comments if c.id == resume_claim), "")
        if held != resume_claim or github.first_line(body) != plan.claim:
            raise Stop(
                f"--resume-claim {resume_claim} must be the active claim on #{n} "
                f"and read `{plan.claim}`; the active claim is {held}.",
                CLAIM_LOST,
            )
    elif held is not None:
        raise Stop(
            f"#{n} is already claimed by comment {held}. Not posting a claim. "
            f"To continue that claim's work, pass --resume-claim {held}.",
            CLAIM_LOST,
        )


def invocation(ctx: Context, plan: Plan, run: Path) -> Invocation:
    return Invocation(
        role="worker",
        number=plan.info.number,
        workdir=plan.path,
        prompt_file=run / "brief.md",
        run_dir=run,
        writable=(common_git_dir(ctx.root),),
        model=ctx.model,
        network=True,
    )


def show_plan(
    ctx: Context, plan: Plan, timeout: float, resume_claim: int | None
) -> None:
    """Print what a run of `plan` would do, for `--dry-run`."""
    run = run_dir(ctx.root, "worker", plan.info.number, ctx.chosen.name)
    command = command_for(ctx.chosen, invocation(ctx, plan, run))
    if plan.exists:
        where = "exists"
    elif plan.has_branch:
        where = f"would be created on the existing branch {plan.branch}"
    else:
        where = f"would be created with a new branch {plan.branch} from {plan.base}"
    typer.echo("Dry run: nothing runs, and nothing is written to GitHub or Git.")
    if plan.forced:
        typer.echo("Forced past: " + "; ".join(plan.forced))
    typer.echo(f"Issue: #{plan.info.number} {plan.info.title}")
    typer.echo(f"Worktree: {plan.path} ({where})")
    if plan.stacked_on is not None:
        typer.echo(f"Stacks on: #{plan.stacked_on}; its PR is based on {plan.pr_base}")
    if resume_claim is None:
        typer.echo(f"Claim comment: {plan.claim}")
    else:
        typer.echo(f"Claim comment: {resume_claim} (exists, active)")
    typer.echo("After winning the claim: set status:in-progress on the issue")
    typer.echo("After a run that opens a PR: set status:in-review on the issue")
    typer.echo(f"Run logs: {run}")
    typer.echo(f"Time limit: {timeout:g} seconds")
    show_app(ctx.app, "worker")
    typer.echo(f"Command (in {command.cwd}):")
    typer.echo(f"  {show(command)}")
    if not available(command):
        typer.echo(f"warning: {command.argv[0]} is not on PATH")
    claim = "comment <claim comment ID>"
    if resume_claim is not None:
        claim = f"comment {resume_claim}"
    typer.echo("Brief:")
    typer.echo(worker_brief(ctx.repo, plan, claim, timeout))


def claim_issue(ctx: Context, plan: Plan, resume_claim: int | None) -> int:
    """Post the claim, reread and replay the comments; return the claim's ID.

    A lost claim deletes its own comment and raises `Stop` with `CLAIM_LOST`.
    """
    n = plan.info.number
    client = ctx.client
    if resume_claim is not None:
        mine = resume_claim
    else:
        try:
            mine = client.post_comment(n, plan.claim)
        except GhError as error:
            raise Stop(f"Claiming #{n} failed: {error}", USAGE) from None
    try:
        active = github.active_claim(client.comments(n))
    except GhError as error:
        if resume_claim is None:
            client.delete_comment(mine)
        raise Stop(
            f"Rereading the comments of #{n} failed: {error}. Deleted the claim "
            f"comment {mine}.",
            USAGE,
        ) from None
    if active == mine:
        return mine
    if resume_claim is not None:
        raise Stop(
            f"Comment {mine} is not the active claim on #{n} "
            f"(the active claim is {active}).",
            CLAIM_LOST,
        )
    client.delete_comment(mine)
    raise Stop(
        f"Lost the claim on #{n}: comment {active} is the active claim, so this "
        f"worker deleted its own claim comment {mine} and did not start.",
        CLAIM_LOST,
    )


def work(
    ctx: Context, plan: Plan, timeout: float, resume_claim: int | None = None
) -> Attempt:
    """Claim the issue, create the worktree, run the harness, find its PR.

    Raises `Stop` before the harness runs; a run that ends returns an `Attempt`.
    A run that exits with 0 but leaves no open PR for the branch counts as failed.
    """
    n = plan.info.number
    start = time.monotonic()
    run = run_dir(ctx.root, "worker", n, ctx.chosen.name)
    call = invocation(ctx, plan, run)
    command: Command = command_for(ctx.chosen, call)
    if plan.exists:
        check_worker_worktree(ctx.root, plan.path, plan.branch)
    if not available(command):
        raise Stop(f"{command.argv[0]} is not on PATH", NOT_FOUND)
    if plan.base.startswith(f"{ctx.remote}/") and not plan.has_branch:
        if not plan.exists:
            fetched = git(ctx.root, "fetch", ctx.remote, check=False)
            if fetched.returncode != 0:
                raise Stop(
                    f"git fetch {ctx.remote} failed: {fetched.stderr.strip()}", USAGE
                )
    try:
        with harness_token(ctx.app, ctx.repo, "worker", ctx.token) as credential:
            # Provision the credential before changing the issue or claiming a worktree.
            mine = claim_issue(ctx, plan, resume_claim)
            typer.echo(f"Holding the claim on #{n} with comment {mine}.")
            if not plan.exists:
                args = ["worktree", "add"]
                if plan.has_branch:
                    args += [str(plan.path), plan.branch]
                else:
                    args += ["-b", plan.branch, str(plan.path), plan.base]
                added = git(ctx.root, *args, check=False)
                if added.returncode != 0:
                    if resume_claim is None:
                        ctx.client.delete_comment(mine)
                    raise Stop(
                        f"git {' '.join(args)} failed: {added.stderr.strip()}. Deleted the "
                        f"claim comment {mine}.",
                        USAGE,
                    )
            check_worker_worktree(ctx.root, plan.path, plan.branch)
            ctx.client.mark_in_progress(n)

            run.mkdir(parents=True)
            call.prompt_file.write_text(
                worker_brief(ctx.repo, plan, f"comment {mine}", timeout)
            )
            record: dict[str, object] = {
                "role": "worker",
                "issue": n,
                "repo": ctx.repo,
                "harness": ctx.chosen.name,
                "branch": plan.branch,
                "worktree": str(plan.path),
                "base": plan.base,
                "stacked_on": plan.stacked_on,
                "forced_past": list(plan.forced),
                "claim_comment": mine,
            }
            typer.echo(f"Running {ctx.chosen.name} in {plan.path}; logs in {run}.")
            outcome = execute(command, run, timeout, record, credential)
    except AppTokenError as error:
        raise Stop(str(error), HARNESS_FAILED) from None
    attempt = Attempt(n, plan.branch, outcome.code, claim=mine)
    if outcome.timed_out:
        attempt.result = "the time limit ran out and the runner killed the harness"
    elif outcome.code != OK:
        attempt.result = f"the harness exited with {outcome.harness_code}"
    else:
        try:
            pull = publish(ctx, plan, mine, run)
        except (GhError, Stop) as error:
            pull = None
            attempt.result = f"could not publish the PR: {error}"
        if pull is None:
            attempt.code = HARNESS_FAILED
            attempt.result = (
                attempt.result or "the harness wrote no pull request proposal"
            )
        else:
            attempt.pr, attempt.pr_number = pull.url, pull.number
            ctx.client.mark_in_review(n)
            attempt.result = "PR open, status:in-review"
    attempt.result += f". Logs: {run}"
    attempt.seconds = time.monotonic() - start
    record |= {"exit_code": attempt.code, "result": attempt.result, "pr": attempt.pr}
    write_result(run, record)
    return attempt


def publish(ctx: Context, plan: Plan, claim: int, run: Path) -> github.PullInfo:
    """Push only the claimed branch, then create its PR from the harness's proposal.

    The parent retains GitHub credentials. The harness supplies prose and commits,
    never an API endpoint, Git command, destination branch or review state.
    """
    try:
        proposal = (run / "pr.md").read_text().strip()
    except OSError:
        proposal = ""
    lines = proposal.splitlines()
    if len(lines) < 3 or lines[1].strip() or not lines[0].strip():
        raise Stop(
            "the harness wrote no pull request proposal (title, blank line, body)",
            HARNESS_FAILED,
        )
    body = "\n".join(lines[2:]).strip()
    if not re.search(rf"\bCloses\s+#{plan.info.number}\b", body, re.IGNORECASE):
        raise Stop(
            f"the PR proposal must say Closes #{plan.info.number}", HARNESS_FAILED
        )
    if github.active_claim(ctx.client.comments(plan.info.number)) != claim:
        raise Stop("the issue claim changed while the harness was running", CLAIM_LOST)
    where = git(plan.path, "rev-parse", "--show-toplevel", check=False)
    common = git(
        plan.path,
        "rev-parse",
        "--path-format=absolute",
        "--git-common-dir",
        check=False,
    )
    branch = git(plan.path, "branch", "--show-current", check=False)
    clean = git(plan.path, "status", "--porcelain", check=False)
    if (
        where.returncode
        or common.returncode
        or branch.returncode
        or clean.returncode
        or Path(where.stdout.strip()).resolve() != plan.path.resolve()
        or Path(common.stdout.strip()).resolve() != common_git_dir(ctx.root).resolve()
        or branch.stdout.strip() != plan.branch
        or clean.stdout.strip()
    ):
        raise Stop(
            "the harness must leave a clean checkout on its claimed branch",
            HARNESS_FAILED,
        )
    head = git(plan.path, "rev-parse", "HEAD").stdout.strip()
    pushed = git(
        ctx.root, "push", ctx.remote, f"{head}:refs/heads/{plan.branch}", check=False
    )
    if pushed.returncode:
        raise Stop(f"git push failed: {pushed.stderr.strip()}", HARNESS_FAILED)
    pull = ctx.client.open_pull_for(plan.branch)
    if pull is not None:
        if pull.base_ref != plan.pr_base:
            raise Stop(
                f"the existing PR targets {pull.base_ref}, expected {plan.pr_base}",
                HARNESS_FAILED,
            )
        return pull
    return ctx.client.create_pull(plan.branch, plan.pr_base, lines[0].strip(), body)


def mentioned_paths(body: str) -> set[str]:
    """Repository paths an issue body names in backticks, like `src/x.py` or `docs/`."""
    return {
        token.rstrip("/")
        for token in PATH_TOKEN.findall(body)
        if "/" in token or re.search(r"\.(lean|py|md|toml|ya?ml|json)$", token)
    }


def overlaps(paths: set[str], files: set[str]) -> set[str]:
    """The files of `files` that are, or lie under, one of `paths`."""
    return {f for f in files for p in paths if f == p or f.startswith(p + "/")}


def select(
    ctx: Context, attempted: set[int], opened: dict[int, set[str] | None]
) -> tuple[Plan | None, list[str]]:
    """The next issue to work, lowest number first, and why the others were skipped.

    An issue qualifies when it is open, labelled `queue` and `status:ready` (or
    `status:blocked` only by an open PR it may stack on), not `needs-decision`,
    `user-action` or `mechanical`, has no open `Blocked by:` issue, names its
    branch, has no active claim, was not tried by this loop, and names no file that an
    open PR of this loop changes, unless it stacks on that PR.
    """
    skipped: list[str] = []
    for info in ctx.client.queue_issues():
        n = info.number
        if n in attempted:
            skipped.append(f"#{n}: already tried by this loop")
            continue
        if info.labels & {IN_PROGRESS, IN_REVIEW}:
            skipped.append(f"#{n}: in progress or in review")
            continue
        if not info.labels & {READY, BLOCKED}:
            skipped.append(f"#{n}: not status:ready")
            continue
        try:
            plan = plan_issue(ctx, info)
        except Stop as stop:
            skipped.append(f"#{n}: {stop}")
            continue
        if READY not in info.labels and plan.stacked_on is None:
            skipped.append(f"#{n}: status:blocked")
            continue
        try:
            check_claims(ctx, plan, None)
        except Stop as stop:
            skipped.append(f"#{n}: {stop}")
            continue
        paths = mentioned_paths(info.body)
        unknown = next((pr for pr, files in opened.items() if files is None), None)
        if unknown is not None:
            skipped.append(f"#{n}: the files of #{unknown} of this loop are unknown")
            continue
        clash = [
            (pr, overlaps(paths, files))
            for pr, files in opened.items()
            if files is not None and pr != plan.stacked_on and overlaps(paths, files)
        ]
        if clash:
            pr, files = clash[0]
            skipped.append(
                f"#{n}: names files that #{pr} of this loop changes "
                f"({', '.join(sorted(files))})"
            )
            continue
        return plan, skipped
    return None, skipped


def clock(seconds: float) -> str:
    whole = int(seconds)
    return f"{whole // 3600}:{whole % 3600 // 60:02}:{whole % 60:02}"


def summary(attempts: list[Attempt]) -> str:
    """The table of the issues a loop tried."""
    rows = [("Issue", "Claim", "Branch", "PR", "Exit", "Time", "Result")]
    for a in attempts:
        rows.append(
            (
                f"#{a.issue}",
                str(a.claim or "-"),
                a.branch,
                a.pr or "-",
                str(a.code),
                clock(a.seconds),
                a.result,
            )
        )
    widths = [max(len(row[i]) for row in rows) for i in range(6)]
    return "\n".join(
        "  ".join(cell.ljust(width) for cell, width in zip(row, widths, strict=False))
        + "  "
        + row[6]
        for row in rows
    )


def loop(
    ctx: Context,
    *,
    limit: float,
    timeout: float,
    deadline: float | None,
    keep_going: bool,
    dry_run: bool,
) -> int:
    """Work the next ready issues until a stop condition; return the exit code."""
    stop_file = ctx.root / RUNS / STOP_FILE
    end = None if deadline is None else time.monotonic() + deadline
    attempts: list[Attempt] = []
    attempted: set[int] = set()
    opened: dict[int, set[str] | None] = {}
    worked = 0
    lost_in_a_row = 0
    code = OK
    while True:
        if worked >= limit:
            reason = f"--max-issues {limit:g} reached"
            break
        if stop_file.exists():
            reason = f"found {stop_file}"
            break
        remaining = None if end is None else end - time.monotonic()
        if remaining is not None and remaining <= 0:
            reason = "--deadline reached"
            break
        try:
            plan, skipped = select(ctx, attempted, opened)
        except GhError as error:
            typer.echo(f"Reading the queue failed: {error}", err=True)
            code = code or USAGE
            reason = "the queue could not be read"
            break
        if dry_run:
            for line in skipped:
                typer.echo(f"skip {line}")
            if plan is None:
                typer.echo("No ready issue to pick.")
            else:
                typer.echo(
                    f"Would pick #{plan.info.number}: the lowest-numbered ready "
                    f"queue issue that is unclaimed and unblocked."
                )
                show_plan(ctx, plan, timeout, None)
            return OK
        if plan is None:
            for line in skipped:
                typer.echo(f"skip {line}")
            reason = "no ready issue left"
            break
        n = plan.info.number
        attempted.add(n)
        run_timeout = timeout if remaining is None else min(timeout, remaining)
        typer.echo(f"Picked #{n} ({plan.branch}).")
        try:
            attempt = work(ctx, plan, run_timeout)
        except Stop as stop:
            attempt = Attempt(n, plan.branch, stop.code, result=str(stop))
        attempts.append(attempt)
        if attempt.code == CLAIM_LOST:
            lost_in_a_row += 1
            typer.echo(f"#{n}: {attempt.result}")
            if lost_in_a_row >= 2:
                code = code or CLAIM_LOST
                reason = "lost two claims in a row"
                break
            continue
        lost_in_a_row = 0
        worked += 1
        if attempt.pr_number is not None:
            try:
                opened[attempt.pr_number] = ctx.client.pull_files(attempt.pr_number)
            except GhError:
                try:
                    opened[attempt.pr_number] = ctx.client.pull_files(attempt.pr_number)
                except GhError:
                    opened[attempt.pr_number] = None
        if attempt.code != OK:
            code = code or attempt.code
            typer.echo(f"#{n} failed: {attempt.result}", err=True)
            if not keep_going:
                reason = f"#{n} failed (pass --keep-going to continue after a failure)"
                break
    typer.echo(f"Stopped: {reason}.")
    if attempts:
        typer.echo(summary(attempts))
    return code


def worker(
    issue: Annotated[
        str,
        typer.Option(
            help="the queue issue to work on, or `next` for the lowest ready one"
        ),
    ],
    harness_name: HarnessOption = "claude",
    branch: Annotated[
        str | None,
        typer.Option(help="the branch, if the issue body has no `Branch:` line"),
    ] = None,
    base: Annotated[
        str,
        typer.Option(help="where a new branch starts; `origin/...` is fetched"),
    ] = "origin/main",
    worktree: Annotated[
        Path | None,
        typer.Option(help="the worktree path (default: beside the checkout)"),
    ] = None,
    timeout: Annotated[
        float, typer.Option(help="kill one harness run after this many seconds")
    ] = WORKER_TIMEOUT,
    max_issues: Annotated[
        int | None,
        typer.Option(
            min=1, help="with --issue next: work at most this many issues (default 1)"
        ),
    ] = None,
    until_idle: Annotated[
        bool,
        typer.Option(
            "--until-idle",
            "--loop",
            help="with --issue next: go on until no ready issue is left",
        ),
    ] = False,
    deadline: Annotated[
        float | None,
        typer.Option(
            help="with --issue next: start no issue after this many seconds, and "
            "cut the last run's time limit to fit"
        ),
    ] = None,
    keep_going: Annotated[
        bool,
        typer.Option(
            "--keep-going", help="with --issue next: continue after a failed run"
        ),
    ] = False,
    model: ModelOption = None,
    command_template: TemplateOption = None,
    token_env: TokenOption = None,
    github_app: AppOption = None,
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
            help="take an issue that is blocked, closed, mechanical or waits on the "
            "maintainer",
        ),
    ] = False,
) -> None:
    """Claim queue issues and run a coding-agent harness on each in its own worktree.

    `--issue N` works issue N. It is refused if closed, blocked by an open issue, or
    labelled `needs-decision`, `user-action` or `mechanical`, unless `--force`; an
    issue with an active claim is left alone unless `--resume-claim` names that
    claim. The worker posts `Claim: <branch> <worktree>`, rereads and replays the
    comments as `AGENTS.md` says, and starts only if its comment is the active
    claim; otherwise it deletes it and exits with 4. The winner sets
    `status:in-progress`, creates the worktree and the branch named on the issue's
    `Branch:` line, and runs the harness with a fixed preamble and the issue body
    under the CPU cap and the time limit. The harness commits and writes
    `pr.md`; the parent pushes only the claimed branch, opens the PR and sets
    `status:in-review`. Logs go to `.agent-runs/`.

    `--issue next` picks the lowest-numbered ready issue, and `--max-issues N` or
    `--until-idle` keep going. A loop stops when no ready issue is left, at
    `--max-issues` or `--deadline`, after two lost claims in a row, after a failed
    run (unless `--keep-going`), or when `.agent-runs/STOP` exists. It prints a
    table of the issues it tried.

    Exit codes: 0 done, 1 harness or publication failed, 2 usage or Git error,
    3 refused, 4 claim lost, 124 timed out, 127 harness not found.
    """
    root = checkout()
    app = app_from(github_app, token_env)
    ctx = Context(
        root=root,
        chosen=adapter(harness_name, command_template),
        client=GitHub(repo),
        repo=repo,
        remote=remote,
        base=base,
        model=model,
        token=token_from(token_env),
        app=app,
    )
    if issue == "next":
        if branch or worktree or resume_claim is not None or force:
            raise fail(
                "--branch, --worktree, --resume-claim and --force need --issue N",
                USAGE,
            )
        if max_issues is not None:
            limit: float = max_issues
        else:
            limit = math.inf if until_idle else 1
        raise typer.Exit(
            loop(
                ctx,
                limit=limit,
                timeout=timeout,
                deadline=deadline,
                keep_going=keep_going,
                dry_run=dry_run,
            )
        )
    if not issue.isdigit():
        raise fail(f"--issue takes an issue number or `next`, not {issue!r}", USAGE)
    if max_issues is not None or until_idle or deadline is not None or keep_going:
        raise fail(
            "--max-issues, --until-idle, --deadline and --keep-going need --issue next",
            USAGE,
        )
    try:
        info = ctx.client.issue(int(issue))
    except GhError as error:
        raise fail(str(error), USAGE) from None
    try:
        plan = plan_issue(ctx, info, branch=branch, worktree=worktree, force=force)
        check_claims(ctx, plan, resume_claim)
        if dry_run:
            show_plan(ctx, plan, timeout, resume_claim)
            return
        attempt = work(ctx, plan, timeout, resume_claim)
    except Stop as stop:
        raise fail(str(stop), stop.code) from None
    if attempt.code != OK:
        raise fail(attempt.result, attempt.code)
    typer.echo(f"Done: {attempt.pr} ({attempt.result})")
