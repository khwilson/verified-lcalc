"""The GitHub side of `verified-lmfdb agent`: issues, the claim protocol and PRs.

Everything goes through `gh api`, as `queue sync` does. The only writes are the
worker's own claim comment (and its deletion when the claim is lost) and the
`status:in-progress` label the holder sets after winning. Nothing here merges,
approves, or changes a setting.
"""

import base64
import json
import re
import subprocess
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path

from verified_lmfdb.queue.sync import (
    BLOCKED_BY,
    IN_PROGRESS,
    IN_REVIEW,
    NEEDS_DECISION,
    STATUS_LABELS,
    USER_ACTION,
    blockers,
)

Runner = Callable[[list[str]], str]

CLAIM = re.compile(r"^Claim:[ \t]+(\S+)[ \t]+(\S+)[ \t]*$")
RELEASE = re.compile(r"^Release:[ \t]+(\d+)[ \t]*$")
BRANCH_LINE = re.compile(r"(?m)^Branch:\s*(queue/\S+)")
"""The line of an issue body that names its branch, as `AGENTS.md` asks."""
BRANCH_NAME = re.compile(r"queue/[A-Za-z0-9._/-]*[A-Za-z0-9]")
REVIEW_MARKER = "<!-- verified-lmfdb agent review head={head} -->"
"""The first line of every agent review; one review per head carries it."""
MARKER = re.compile(r"^<!-- verified-lmfdb agent review head=([0-9a-f]{40}) -->$")

RUBRICS_REPO = "TauCetiProject/TauCetiReview"
RUBRICS_PATH = "rubrics"


def run_gh(args: list[str]) -> str:
    """Run `gh api` with the given arguments and return its output."""
    done = subprocess.run(
        ["gh", "api", *args], capture_output=True, text=True, check=False
    )
    if done.returncode != 0:
        raise GhError(f"gh api {' '.join(args)} failed: {done.stderr.strip()}")
    return done.stdout


class GhError(RuntimeError):
    """A `gh api` call failed."""


@dataclass(frozen=True)
class Comment:
    """An issue comment: GitHub orders comments by `id`."""

    id: int
    body: str


def first_line(body: str) -> str:
    return body.strip().splitlines()[0].strip() if body.strip() else ""


def active_claim(comments: Sequence[Comment]) -> int | None:
    """Replay the comments in ID order and return the active claim's ID, if any.

    The issue starts with no active claim. A comment whose first line is
    `Claim: <branch> <checkout>` becomes the active claim only if there is none; any
    other `Claim:` is ignored. `Release: <ID>` ends the active claim if it names it.
    """
    active: int | None = None
    for comment in sorted(comments, key=lambda c: c.id):
        line = first_line(comment.body)
        if active is None and CLAIM.match(line):
            active = comment.id
        elif (release := RELEASE.match(line)) and active == int(release.group(1)):
            active = None
    return active


def claim_text(branch: str, checkout: str) -> str:
    """The claim comment of `AGENTS.md`; the checkout path must have no spaces."""
    if any(c.isspace() for c in branch + checkout):
        raise ValueError(
            f"a claim names its branch and checkout without spaces: {branch} {checkout}"
        )
    return f"Claim: {branch} {checkout}"


def branch_of(body: str) -> str | None:
    """The branch an issue body names on its `Branch: queue/NN-slug` line, or `None`.

    Trailing punctuation such as a closing backtick or full stop is dropped.
    """
    if found := BRANCH_LINE.search(body):
        return found.group(1).rstrip("`.,;:")
    return None


def blocked_branches(body: str) -> list[str]:
    """The `queue/...` branches named on the `Blocked by:` lines of an issue body."""
    return [
        name for line in BLOCKED_BY.findall(body) for name in BRANCH_NAME.findall(line)
    ]


@dataclass(frozen=True)
class IssueInfo:
    number: int
    title: str
    state: str
    labels: frozenset[str]
    body: str
    is_pull: bool


@dataclass(frozen=True)
class PullInfo:
    number: int
    title: str
    state: str
    merged: bool
    head: str
    head_ref: str
    base_ref: str
    body: str
    url: str = ""
    base_sha: str = ""


@dataclass(frozen=True)
class Blocking:
    """What an issue's `Blocked by:` lines name that is not done yet.

    `open_issues` are issues (or unreadable references) that are not closed: they
    block. `stack` are open pull requests named by number or by branch: the issue may
    stack on one of them, with its PR based on that branch. A named PR that was closed
    without merging, or a named branch with no PR, is `unresolved` and blocks until a
    person resolves the dependency. Only a merged PR is satisfied.
    """

    open_issues: tuple[int, ...] = ()
    stack: tuple[PullInfo, ...] = ()
    unresolved: tuple[str, ...] = ()
    """Named prerequisites that were abandoned or cannot be found; they block."""


def issue_info(data: dict) -> IssueInfo:
    return IssueInfo(
        number=data["number"],
        title=data.get("title") or "",
        state=data["state"],
        labels=frozenset(label["name"] for label in data.get("labels", [])),
        body=data.get("body") or "",
        is_pull="pull_request" in data,
    )


def pull_info(data: dict) -> PullInfo:
    return PullInfo(
        number=data["number"],
        title=data.get("title") or "",
        state=data["state"],
        merged=bool(data.get("merged")),
        head=data["head"]["sha"],
        head_ref=data["head"]["ref"],
        base_ref=data["base"]["ref"],
        body=data.get("body") or "",
        url=data.get("html_url") or "",
        base_sha=data["base"].get("sha") or "",
    )


class GitHub:
    """The calls `agent worker` and `agent review` make, through `gh api`."""

    def __init__(self, repo: str, runner: Runner = run_gh) -> None:
        self.repo = repo
        self.runner = runner

    def _json(self, args: list[str]) -> object:
        return json.loads(self.runner(args))

    def issue(self, number: int) -> IssueInfo:
        data = self._json([f"repos/{self.repo}/issues/{number}"])
        assert isinstance(data, dict)
        return issue_info(data)

    def queue_issues(self) -> list[IssueInfo]:
        """The open issues labelled `queue`, by number."""
        path = f"repos/{self.repo}/issues?labels=queue&state=open&per_page=100"
        pages = self._json(["--paginate", "--slurp", path])
        assert isinstance(pages, list)
        found = [issue_info(item) for page in pages for item in page]
        return sorted(
            (i for i in found if not i.is_pull and i.state == "open"),
            key=lambda i: i.number,
        )

    def blocking(self, issue: IssueInfo) -> Blocking:
        """Read the state of everything the issue's `Blocked by:` lines name."""
        open_issues: list[int] = []
        stack: dict[int, PullInfo] = {}
        unresolved: list[str] = []

        def prerequisite(pull: PullInfo) -> None:
            if pull.state == "open":
                stack.setdefault(pull.number, pull)
            elif not pull.merged:
                unresolved.append(f"#{pull.number} was closed without merging")

        for number in blockers(issue.body):
            try:
                other = self.issue(number)
            except GhError, ValueError:
                open_issues.append(number)
                continue
            if other.is_pull:
                prerequisite(self.pull(number))
            elif other.state != "closed":
                open_issues.append(number)
        for branch in blocked_branches(issue.body):
            pull = self.latest_pull_for(branch)
            if pull is None:
                unresolved.append(f"`{branch}` has no pull request")
            else:
                prerequisite(pull)
        return Blocking(tuple(open_issues), tuple(stack.values()), tuple(unresolved))

    def _pulls_for(self, branch: str, state: str) -> list[PullInfo]:
        owner = self.repo.split("/")[0]
        path = (
            f"repos/{self.repo}/pulls?head={owner}:{branch}&state={state}&per_page=100"
        )
        data = self._json([path])
        assert isinstance(data, list)
        return sorted(map(pull_info, data), key=lambda p: -p.number)

    def open_pull_for(self, branch: str) -> PullInfo | None:
        """The open pull request whose head is `branch` in this repository, if any."""
        found = self._pulls_for(branch, "open")
        return found[0] if found else None

    def latest_pull_for(self, branch: str) -> PullInfo | None:
        """The newest pull request, in any state, whose head is `branch`."""
        found = self._pulls_for(branch, "all")
        if not found:
            return None
        # The list does not say whether a closed PR merged; the PR itself does.
        return found[0] if found[0].state == "open" else self.pull(found[0].number)

    def create_pull(self, head: str, base: str, title: str, body: str) -> PullInfo:
        """Open a pull request; the runner does this, never the harness."""
        data = self._json(
            [
                "-X",
                "POST",
                f"repos/{self.repo}/pulls",
                "-f",
                f"head={head}",
                "-f",
                f"base={base}",
                "-f",
                f"title={title}",
                "-f",
                f"body={body}",
            ]
        )
        assert isinstance(data, dict)
        return pull_info(data)

    def post_review(self, number: int, commit: str, body_file: Path) -> int:
        """Post a comment review of `commit` with the body in `body_file`.

        The review names its commit explicitly, so a push after the diff was read
        cannot attach the findings to a newer head. It is always `COMMENT`: the
        runner never approves or requests changes.
        """
        data = self._json(
            [
                "-X",
                "POST",
                f"repos/{self.repo}/pulls/{number}/reviews",
                "-f",
                f"commit_id={commit}",
                "-f",
                "event=COMMENT",
                "-F",
                f"body=@{body_file}",
            ]
        )
        assert isinstance(data, dict)
        return int(data["id"])

    def pull_files(self, number: int) -> set[str]:
        path = f"repos/{self.repo}/pulls/{number}/files?per_page=100"
        pages = self._json(["--paginate", "--slurp", path])
        assert isinstance(pages, list)
        return {item["filename"] for page in pages for item in page}

    def comments(self, number: int) -> list[Comment]:
        path = f"repos/{self.repo}/issues/{number}/comments?per_page=100"
        pages = self._json(["--paginate", "--slurp", path])
        assert isinstance(pages, list)
        return [
            Comment(item["id"], item.get("body") or "") for p in pages for item in p
        ]

    def post_comment(self, number: int, body: str) -> int:
        data = self._json(
            [
                "-X",
                "POST",
                f"repos/{self.repo}/issues/{number}/comments",
                "-f",
                f"body={body}",
            ]
        )
        assert isinstance(data, dict)
        return int(data["id"])

    def delete_comment(self, comment: int) -> None:
        self.runner(["-X", "DELETE", f"repos/{self.repo}/issues/comments/{comment}"])

    def set_status(self, number: int, status: str) -> None:
        """Leave `status` as the issue's one status label.

        It rereads the labels, adds `status` first and then removes every other
        `status:*` label, as `queue sync` orders its writes.
        """
        labels = self.issue(number).labels
        base = f"repos/{self.repo}/issues/{number}/labels"
        if status not in labels:
            self.runner(["-X", "POST", base, "-f", f"labels[]={status}"])
        for label in sorted((labels & STATUS_LABELS) - {status}):
            self.runner(["-X", "DELETE", f"{base}/{label.replace(':', '%3A')}"])

    def mark_in_progress(self, number: int) -> None:
        """The claim holder's status: `status:in-progress` alone."""
        self.set_status(number, IN_PROGRESS)

    def mark_in_review(self, number: int) -> None:
        """Once the holder's PR is open: `status:in-review` alone."""
        self.set_status(number, IN_REVIEW)

    def pull(self, number: int) -> PullInfo:
        data = self._json([f"repos/{self.repo}/pulls/{number}"])
        assert isinstance(data, dict)
        return pull_info(data)

    def compare_diff(self, base: str, head: str) -> str:
        """The diff of `head` against its merge base with `base`, as a PR shows it.

        It is read for the commit pair, so it cannot change under a later push.
        """
        return self.runner(
            [
                "-H",
                "Accept: application/vnd.github.diff",
                f"repos/{self.repo}/compare/{base}...{head}",
            ]
        )

    def reviewed_heads(self, number: int) -> set[str]:
        """The heads that carry an agent review on PR `number`.

        A review counts for a head only if its marker names that head and GitHub
        recorded the review on that same commit.
        """
        path = f"repos/{self.repo}/pulls/{number}/reviews?per_page=100"
        pages = self._json(["--paginate", "--slurp", path])
        assert isinstance(pages, list)
        heads = set()
        for page in pages:
            for review in page:
                marker = MARKER.match(first_line(review.get("body") or ""))
                if marker and marker.group(1) == review.get("commit_id"):
                    heads.add(marker.group(1))
        return heads

    def rubrics(self, ref: str) -> list[tuple[str, str]]:
        """The review rubrics as (file name, text): `_common.md` first, then by name."""
        path = f"repos/{RUBRICS_REPO}/contents/{RUBRICS_PATH}?ref={ref}"
        listing = self._json([path])
        assert isinstance(listing, list)
        names = sorted(
            item["name"]
            for item in listing
            if item.get("type") == "file"
            and item["name"].endswith(".md")
            and item["name"] != "README.md"
        )
        names.sort(key=lambda name: name != "_common.md")
        found = []
        for name in names:
            data = self._json(
                [f"repos/{RUBRICS_REPO}/contents/{RUBRICS_PATH}/{name}?ref={ref}"]
            )
            assert isinstance(data, dict)
            found.append((name, base64.b64decode(data["content"]).decode()))
        return found


MECHANICAL = "mechanical"
"""A scripted change that needs a freeze window a person announces."""


def refusals(issue: IssueInfo, blocking: Blocking) -> list[str]:
    """Why a worker should not take `issue`; empty when it may."""
    reasons = []
    if issue.is_pull:
        reasons.append(f"#{issue.number} is a pull request, not an issue")
    if issue.state != "open":
        reasons.append(f"#{issue.number} is {issue.state}")
    for label in (NEEDS_DECISION, USER_ACTION, MECHANICAL):
        if label in issue.labels:
            reasons.append(f"#{issue.number} is labelled {label}")
    if blocking.open_issues:
        named = ", ".join(f"#{n}" for n in blocking.open_issues)
        reasons.append(f"#{issue.number} is blocked by open {named}")
    for problem in blocking.unresolved:
        reasons.append(f"#{issue.number} is blocked: {problem}")
    if len(blocking.stack) > 1:
        named = ", ".join(f"#{p.number}" for p in blocking.stack)
        reasons.append(f"#{issue.number} would stack on several open PRs ({named})")
    return reasons
