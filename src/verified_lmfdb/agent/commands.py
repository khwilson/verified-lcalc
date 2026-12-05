"""The `verified-lmfdb agent review` command and helpers shared with `agent worker`.

The worker is in `verified_lmfdb.agent.worker`. A reviewer runs a harness in a
detached checkout of one pull request head, pinned with its base when the run starts,
with the diff of that commit pair and the TauCeti review rubrics. The harness has no
GitHub login: it writes its findings to `review.md`, and the runner posts them as one
comment review on the pinned head. Neither command merges, approves, uses `--admin`
or changes a setting. Exit codes are in `verified_lmfdb.agent.run`.
"""

import fcntl
import hashlib
import json
import os
import shlex
import subprocess
from collections.abc import Generator
from contextlib import contextmanager
from pathlib import Path
from typing import Annotated

import typer

from verified_lmfdb.agent import github
from verified_lmfdb.agent.credentials import (
    App,
    AppTokenError,
    harness_token,
    permissions,
)
from verified_lmfdb.agent.github import GhError, GitHub, PullInfo
from verified_lmfdb.agent.harness import (
    HARNESSES,
    BypassRefused,
    Command,
    Harness,
    Invocation,
    Role,
    build,
    harness,
)
from verified_lmfdb.agent.run import (
    HARNESS_FAILED,
    NOT_FOUND,
    OK,
    REFUSED,
    RUNS,
    USAGE,
    Outcome,
    available,
    execute,
    run_dir,
    write_result,
)
from verified_lmfdb.lean import cpu
from verified_lmfdb.paths import checkout
from verified_lmfdb.queue.sync import APPROVE, CHANGES_REQUESTED, REPO, VERDICTS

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
TokenOption = Annotated[
    str | None,
    typer.Option(
        help="give the harness the token in this environment variable as GH_TOKEN; "
        "without it the harness has no GitHub login (see issue #153 for scoped tokens)",
    ),
]


AppOption = Annotated[
    Path | None,
    typer.Option(
        "--github-app",
        help="config file for a short-lived, repository-scoped harness read token",
    ),
]


def app_from(path: Path | None, token_env: str | None) -> App | None:
    """Load the optional GitHub App and reject conflicting credential sources."""
    if path is None:
        return None
    if token_env is not None:
        raise fail("Use either --github-app or --token-env", USAGE)
    try:
        return App.load(path)
    except AppTokenError as error:
        raise fail(str(error), USAGE) from None


def show_app(app: App | None, role: Role) -> None:
    """Print the requested GitHub App scopes without issuing a token."""
    if app is not None:
        scopes = ", ".join(
            f"{name}={level}" for name, level in permissions(role).items()
        )
        typer.echo(f"Harness GitHub App permissions: {scopes}")


def token_from(variable: str | None) -> str | None:
    """The `--token-env` token, or exit 2 when the variable is unset or empty."""
    if variable is None:
        return None
    if not (token := os.environ.get(variable)):
        raise fail(f"--token-env {variable}: the variable is not set", USAGE)
    return token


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
    findings: Path,
) -> str:
    """The fixed preamble, the PR, its diff and the rubrics: what a reviewer gets."""
    n = pull.number
    if len(diff) > MAX_DIFF:
        diff = (
            diff[:MAX_DIFF]
            + f"\n[diff cut at {MAX_DIFF} characters; the rest is in the checkout: "
            f"`git diff {pull.base_sha}...{pull.head}`]\n"
        )
    sections = "\n\n".join(f"### Rubric `{name}`\n\n{text}" for name, text in rubrics)
    return f"""\
You review pull request #{n} of {repo}: {pull.title}
Head {pull.head} ({pull.head_ref} into {pull.base_ref} at {pull.base_sha}). The
working directory is a detached checkout of that head; review that commit only.

Fixed rules from the runner. They add to AGENTS.md and never replace it.
- Read AGENTS.md here first: it holds the project's rules, which the change must
  follow.
- Judge the diff below against each rubric below, the TauCeti review rubrics
  ({github.RUBRICS_REPO} at {rubrics_ref}). Where a rubric asks for a verdict such as
  `block` or `request_changes`, write the verdict in the review text.
- Write all your findings, as Markdown, to the file
  {findings}
  Start the file with exactly `{APPROVE}` if the change is ready to merge
  once CI passes, or `{CHANGES_REQUESTED}` if anything blocks it.
  The runner posts that file as one comment review on commit {pull.head}. You have
  no GitHub login: do not try to post, comment, approve, merge, push or commit, and
  do not edit the files of the checkout.

## Description

{pull.body.rstrip()}

## Diff

```diff
{diff}
```

## Rubrics

{sections}
"""


def check_review_worktree(root: Path, path: Path, head: str) -> None:
    """Exit 2 unless `path` is a clean, detached worktree of this repository at `head`."""
    where = git(path, "rev-parse", "--show-toplevel", check=False)
    common = git(
        path, "rev-parse", "--path-format=absolute", "--git-common-dir", check=False
    )
    if (
        where.returncode != 0
        or Path(where.stdout.strip()).resolve() != path.resolve()
        or Path(common.stdout.strip()).resolve() != common_git_dir(root).resolve()
    ):
        raise fail(
            f"{path} exists but is not a worktree of this repository; remove it or "
            f"pass another --worktree",
            USAGE,
        )
    at = git(path, "rev-parse", "HEAD", check=False).stdout.strip()
    if at != head:
        raise fail(f"the worktree {path} is at {at}, not at {head}", USAGE)
    if git(path, "symbolic-ref", "-q", "HEAD", check=False).returncode != 1:
        raise fail(f"the worktree {path} is on a branch, not detached at {head}", USAGE)
    status = git(path, "status", "--porcelain", check=False)
    if status.returncode or status.stdout.strip():
        raise fail(f"the worktree {path} has local changes", USAGE)


class Reservation:
    """A reviewer run reservation for a pinned diff, in `.agent-runs/reviews/`.

    While a run is active the record says `running` with its pid; another run of the
    same diff is refused while that process lives, and takes over the record once it has
    died. A failed run removes the record. Only after the posted review is seen on
    GitHub on the pinned commit does the record say `done`.
    """

    def __init__(self, root: Path, pull: PullInfo, *, simulated: bool = False) -> None:
        binding = f"{pull.base_ref}\n{pull.base_sha}\n{simulated}".encode()
        key = hashlib.sha256(binding).hexdigest()
        filename = f"{pull.number}-{pull.head}-{key}.json"
        self.path = root / RUNS / "reviews" / filename

    def read(self) -> dict:
        try:
            data = json.loads(self.path.read_text())
        except OSError, ValueError:
            return {}
        return data if isinstance(data, dict) else {}

    def problem(self) -> tuple[str, bool] | None:
        """Why the head may not be reviewed now, and whether `--force` overrides it."""
        data = self.read()
        if not data:
            return None
        if data.get("status") == "done":
            return f"a review of this head already completed ({self.path})", True
        pid = data.get("pid")
        if data.get("status") == "running" and isinstance(pid, int) and alive(pid):
            return f"a review of this head is running as pid {pid} ({self.path})", False
        return None

    @contextmanager
    def locked(self) -> Generator[None]:
        """Serialize reservation updates, including recovery of stale records."""
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.with_suffix(".lock").open("a") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX)
            yield

    def take(self, run: Path, *, force: bool = False) -> None:
        """Record this process as the active run, unless another live run holds it."""
        record = json.dumps({"status": "running", "pid": os.getpid(), "run": str(run)})
        with self.locked():
            problem = self.problem()
            if problem is not None and (not force or not problem[1]):
                raise fail(f"Refusing to review it: {problem[0]}.", REFUSED)
            staging = self.path.with_suffix(f".{os.getpid()}.tmp")
            staging.write_text(record + "\n")
            os.replace(staging, self.path)

    def release(self) -> None:
        with self.locked():
            if self.read().get("pid") == os.getpid():
                self.path.unlink(missing_ok=True)

    def complete(self, review: int) -> None:
        with self.locked():
            self.path.write_text(
                json.dumps({"status": "done", "review": review, "pid": os.getpid()})
                + "\n"
            )


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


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
    token_env: TokenOption = None,
    github_app: AppOption = None,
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

    The head and base commits are read once and pinned. The harness runs in a
    detached checkout of the head (an existing `--worktree` must be a clean, detached
    worktree of this repository at that head), gets the PR description, the diff of
    the pinned pair and the TauCeti review rubrics on stdin, and writes its findings
    to `review.md` in its run directory. It has no GitHub login. The runner then
    posts the findings as one comment review on the pinned head, marked with it, and
    checks that GitHub shows it there. A diff with such a review, or with a live
    reviewer run, is refused; `--force` overrides only the former. A failed run
    leaves the head free for the next run.

    Exit codes: 0 done, 1 harness failed or wrote no review or the review could not
    be posted, 2 usage or Git error, 3 refused, 124 timed out, 127 harness not found.
    """
    root = checkout()
    chosen = adapter(harness_name, command_template)
    app = app_from(github_app, token_env)
    token = token_from(token_env)
    simulated = chosen.name == "fake"
    client = GitHub(repo)
    try:
        pull = client.pull(pr)
        reviewed = client.reviewed(pull, simulated=simulated)
    except GhError as error:
        raise fail(str(error), USAGE) from None
    reservation = Reservation(root, pull, simulated=simulated)
    reasons = []
    if pull.state != "open" or pull.merged:
        reasons.append(f"#{pr} is {'merged' if pull.merged else pull.state}")
    if reviewed:
        reasons.append(f"head {pull.head} of #{pr} already has an agent review")
    held = reservation.problem()
    if held is not None and not held[1]:
        raise fail(f"Refusing to review it: {held[0]}.", REFUSED)
    if held is not None:
        reasons.append(held[0])
    if reasons and not force:
        raise fail(
            "Refusing to review it: " + "; ".join(reasons) + ". Pass --force to "
            "review it anyway.",
            REFUSED,
        )
    try:
        diff = client.compare_diff(pull.base_sha, pull.head)
        rubrics = client.rubrics(rubrics_ref)
    except GhError as error:
        raise fail(str(error), USAGE) from None
    path = (
        worktree or worktrees_dir(root) / f"review-{pr}-{pull.head[:12]}"
    ).absolute()
    if path.exists():
        check_review_worktree(root, path, pull.head)
    run = run_dir(root, "review", pr, chosen.name)
    findings = run / "review.md"
    invocation = Invocation(
        role="reviewer",
        number=pr,
        workdir=path,
        prompt_file=run / "brief.md",
        run_dir=run,
        model=model,
    )
    command = command_for(chosen, invocation)
    brief = review_brief(repo, pull, diff, rubrics, rubrics_ref, findings)

    if dry_run:
        typer.echo("Dry run: nothing runs, and nothing is written to GitHub or Git.")
        if reasons:
            typer.echo("Forced past: " + "; ".join(reasons))
        typer.echo(f"Pull request: #{pr} {pull.title} at {pull.head}")
        typer.echo(f"Pinned: base {pull.base_sha}, head {pull.head}")
        state = "exists, checked" if path.exists() else "would be created, detached"
        typer.echo(f"Worktree: {path} ({state})")
        typer.echo(f"Run logs: {run}")
        typer.echo(f"Time limit: {timeout:g} seconds")
        show_app(app, "reviewer")
        typer.echo(f"Command (in {command.cwd}):")
        typer.echo(f"  {show(command)}")
        if not available(command):
            typer.echo(f"warning: {command.argv[0]} is not on PATH")
        typer.echo(
            f"Then: post {findings} as a COMMENT review on {pull.head}, with its verdict, "
            f"base and marker {github.REVIEW_MARKER.format(head=pull.head)}"
        )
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
        check_review_worktree(root, path, pull.head)
    reservation.take(run, force=force)
    try:
        run.mkdir(parents=True)
        invocation.prompt_file.write_text(brief)
        record: dict[str, object] = {
            "role": "reviewer",
            "pr": pr,
            "repo": repo,
            "head": pull.head,
            "base": pull.base_sha,
            "harness": chosen.name,
            "worktree": str(path),
            "rubrics_ref": rubrics_ref,
            "forced_past": reasons,
        }
        typer.echo(f"Running {chosen.name} on #{pr} at {pull.head}; logs in {run}.")
        try:
            with harness_token(app, repo, "reviewer", token) as credential:
                outcome = execute(command, run, timeout, record, credential)
        except AppTokenError as error:
            raise fail(str(error), HARNESS_FAILED) from None
        if outcome.code != OK:
            finish(outcome, run)
        posted = post_findings(client, pull, findings, run, simulated=simulated)
        record["review"] = posted
        write_result(run, record)
    except BaseException:
        reservation.release()
        raise
    reservation.complete(posted)
    typer.echo(f"Posted review {posted} on {pull.head}. Logs: {run}")


def post_findings(
    client: GitHub, pull: PullInfo, findings: Path, run: Path, *, simulated: bool
) -> int:
    """Post the harness's findings as the marked comment review of the pinned head.

    Exits 1 when there is no valid verdict, the post fails, or GitHub does not show the
    review on that head afterwards.
    """
    try:
        text = findings.read_text().strip()
    except OSError:
        text = ""
    if not text:
        raise fail(
            f"The harness wrote no review to {findings}. Logs: {run}", HARNESS_FAILED
        )
    lines = text.splitlines()
    verdict = lines[0]
    if verdict not in VERDICTS:
        raise fail(
            f"The review must start with {APPROVE!r} or {CHANGES_REQUESTED!r}. Logs: {run}",
            HARNESS_FAILED,
        )
    if simulated:
        verdict = verdict.replace("Verdict:", "Simulation:", 1)
    body = run / "review-body.md"
    body.write_text(
        "\n".join([verdict, *github.review_header(pull), "", *lines[1:]]) + "\n"
    )
    try:
        posted = client.post_review(pull.number, pull.head, body)
        confirmed = client.reviewed(pull, simulated=simulated)
    except GhError as error:
        raise fail(
            f"Posting the review failed: {error}. Logs: {run}", HARNESS_FAILED
        ) from None
    if not confirmed:
        raise fail(
            f"Review {posted} does not show on {pull.head}. Logs: {run}", HARNESS_FAILED
        )
    return posted


def finish(outcome: Outcome, run: Path) -> None:
    """Report a failed run and exit with its code."""
    if outcome.timed_out:
        message = "the time limit ran out and the runner killed the harness"
    elif outcome.harness_code is None:
        message = "the harness could not be started"
    else:
        message = f"the harness exited with {outcome.harness_code}"
    raise fail(f"{message}. Logs: {run}", outcome.code)
