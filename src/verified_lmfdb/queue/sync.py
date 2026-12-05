"""Sync queue labels and merge approved, CI-green PRs through GitHub.

The queue is the set of issues labelled `queue`. This reads them with the `gh` CLI,
decides which single `status:*` label each open issue should carry, and prints the
changes alongside eligible merges. It is a dry run unless `--apply` is given.

Labels follow claims, never the other way round: the claim authority is the active
claim found by replaying an issue's comments in order (see `AGENTS.md`). GitHub has no
compare-and-set on labels, so `--apply` rereads what the plan was based on just before
writing (the issue's state, queue and status labels, decision and action flags, and its
blockers with their states, and the open PRs that close it) and skips the issue if any
of it changed. The command adds the new label before removing the old one. An
interrupted update therefore leaves two status labels, and the next run
reduces them to one by the precedence in `STATUS_PRECEDENCE`.
"""

import json
import re
import subprocess
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Annotated
from urllib.parse import quote

import typer

from verified_lmfdb.queue.claims import Comment, active_claim
from verified_lmfdb.queue.refresh import push_refresh, reviewed_merge_tree

REPO = "khwilson/verified-lcalc"
DEFAULT_BRANCH = "main"
READY = "status:ready"
IN_PROGRESS = "status:in-progress"
BLOCKED = "status:blocked"
IN_REVIEW = "status:in-review"
# Highest precedence first. A claim (`in-progress`) beats `ready`, so two labels can
# never put a claimed issue back in the ready queue.
STATUS_PRECEDENCE = (IN_REVIEW, IN_PROGRESS, BLOCKED, READY)
STATUS_LABELS = frozenset(STATUS_PRECEDENCE)
USER_ACTION = "user-action"
NEEDS_DECISION = "needs-decision"
MECHANICAL = "mechanical"
APPROVE = "Verdict: Approve"
CHANGES_REQUESTED = "Verdict: Changes Requested"
VERDICTS = frozenset({APPROVE, CHANGES_REQUESTED})
REQUIRED_CHECKS = frozenset({"Lean certificates and lint", "python (3.15)"})
GITHUB_ACTIONS_APP = 15368

CODE = re.compile(r"```.*?```|`[^`\n]*`", re.S)
DIRECTIVE = re.compile(
    r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?):?[ \t]+#(\d+)", re.I
)
BLOCKED_BY = re.compile(r"^Blocked by:?[ \t]*(.*)$", re.I | re.M)
REFERENCE = re.compile(r"#(\d+)")
OID = re.compile(r"[0-9a-f]{40}")

PULLS_QUERY = """
query($owner: String!, $name: String!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 50, after: $after) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number baseRefName body headRefOid baseRefOid isDraft mergeStateStatus
        headRefName isCrossRepository
        closingIssuesReferences(first: 50) {
          pageInfo { hasNextPage }
          nodes { number repository { nameWithOwner } }
        }
      }
    }
  }
}
"""


@dataclass(frozen=True)
class Issue:
    """A queue issue as the planner sees it."""

    number: int
    state: str
    labels: frozenset[str]
    body: str


@dataclass(frozen=True)
class Pull:
    """An open pull request.

    `resolved` holds the issues GitHub itself will close when the PR merges. It is
    known only for PRs that target the default branch, so it is `None` for a stacked
    PR, and the planner then falls back to the directives in the body.
    """

    number: int
    base: str
    body: str
    resolved: frozenset[int] | None = None
    head: str = ""
    base_commit: str = ""
    draft: bool = False
    merge_state: str = ""
    references_complete: bool = False
    head_ref: str = ""
    same_repository: bool = False


WATCHED_LABELS = STATUS_LABELS | {"queue", USER_ACTION, NEEDS_DECISION}


@dataclass(frozen=True)
class Basis:
    """What a plan for one issue was based on, so `apply` can tell if it went stale."""

    state: str
    labels: frozenset[str]
    blockers: tuple[tuple[int, str], ...]
    pulls: tuple[int, ...] = ()


@dataclass(frozen=True)
class Change:
    """Labels to add to and remove from one issue, and the basis of the plan."""

    number: int
    add: tuple[str, ...]
    remove: tuple[str, ...]
    reason: str
    basis: Basis = Basis("", frozenset(), (), ())


@dataclass
class Plan:
    """The label changes to make and the problems worth a person's attention."""

    changes: list[Change] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)


def blockers(body: str) -> list[int]:
    """Return the issue numbers named on the `Blocked by:` lines of an issue body."""
    found: list[int] = []
    for line in BLOCKED_BY.findall(body):
        found.extend(int(number) for number in REFERENCE.findall(line))
    return found


def closing_targets(body: str) -> set[int]:
    """Return the issues a PR body closes with a directive, ignoring quoted code."""
    return {int(number) for number in DIRECTIVE.findall(CODE.sub(" ", body))}


def closes(pull: Pull) -> set[int]:
    """Return the issues an open PR closes, by GitHub's references when it has them."""
    if pull.resolved is not None:
        return set(pull.resolved)
    return closing_targets(pull.body)


def permitted_by_queue(
    pull: Pull,
    issues: list[Issue],
    lookup: Callable[[int], str | None],
    claimed: Callable[[int], bool],
) -> bool:
    """Honor linked issue blockers and active mechanical freeze dependencies."""
    by_number = {issue.number: issue for issue in issues}
    linked = closes(pull)
    for number in linked:
        if item := by_number.get(number):
            if item.labels & {USER_ACTION, NEEDS_DECISION}:
                return False
            if any(lookup(blocker) != "closed" for blocker in blockers(item.body)):
                return False

    for item in issues:
        if (
            item.state != "open"
            or MECHANICAL not in item.labels
            or (not item.labels & {IN_PROGRESS, IN_REVIEW} and not claimed(item.number))
        ):
            continue
        allowed = {item.number}
        pending = [item.number]
        while pending:
            parent = by_number.get(pending.pop())
            if parent is None:
                continue
            for number in blockers(parent.body):
                if number not in allowed:
                    allowed.add(number)
                    pending.append(number)
        if not linked or not linked <= allowed:
            return False
    return True


def effective_status(labels: frozenset[str]) -> str | None:
    """Return the one status label that wins by precedence, or `None` if there is none."""
    for label in STATUS_PRECEDENCE:
        if label in labels:
            return label
    return None


def _relabel(
    issue: Issue, target: str | None, reason: str, plan: Plan, basis: Basis
) -> None:
    current = issue.labels & STATUS_LABELS
    wanted = frozenset({target}) if target else frozenset()
    add = tuple(sorted(wanted - current))
    remove = tuple(sorted(current - wanted))
    if add or remove:
        plan.changes.append(Change(issue.number, add, remove, reason, basis))


def plan_changes(
    issues: list[Issue],
    pulls: list[Pull],
    lookup: Callable[[int], str | None] = lambda _number: None,
) -> Plan:
    """Decide the one status label of every queue issue from the issues and open PRs.

    `lookup` returns the state of an issue that is not in the queue snapshot, or
    `None` when it cannot be found. A blocker that cannot be found counts as open.
    """
    plan = Plan()
    states = {issue.number: issue.state for issue in issues}
    closed_by: dict[int, list[int]] = {}
    for pull in pulls:
        directives = closing_targets(pull.body)
        for number in sorted(closes(pull) & states.keys()):
            closed_by.setdefault(number, []).append(pull.number)
        if pull.base != DEFAULT_BRANCH:
            for number in sorted(directives & states.keys()):
                plan.warnings.append(
                    f"PR #{pull.number} closes #{number} but targets {pull.base}, "
                    f"so merging it will not close the issue"
                )

    def state_of(number: int) -> str | None:
        if number not in states:
            states[number] = lookup(number) or ""
            if not states[number]:
                plan.warnings.append(
                    f"could not look up blocker #{number}; treating it as open"
                )
        return states[number]

    for issue in sorted(issues, key=lambda item: item.number):
        labels = issue.labels & WATCHED_LABELS
        if issue.state != "open":
            _relabel(
                issue, None, "issue is closed", plan, Basis(issue.state, labels, ())
            )
            continue
        if USER_ACTION in issue.labels:
            continue
        current = effective_status(issue.labels)
        named = blockers(issue.body)
        waiting = [n for n in named if state_of(n) != "closed"]
        basis = Basis(
            issue.state,
            labels,
            tuple((n, state_of(n) or "") for n in named),
            tuple(sorted(closed_by.get(issue.number, []))),
        )
        if issue.number in closed_by:
            prs = ", ".join(f"#{n}" for n in closed_by[issue.number])
            _relabel(issue, IN_REVIEW, f"open PR {prs} closes it", plan, basis)
        elif current == IN_PROGRESS:
            _relabel(issue, IN_PROGRESS, "claimed", plan, basis)
        elif waiting:
            blocked_on = ", ".join(f"#{n}" for n in waiting)
            _relabel(issue, BLOCKED, f"blocked by open {blocked_on}", plan, basis)
        elif current in (None, BLOCKED, IN_REVIEW):
            if current == IN_REVIEW:
                plan.warnings.append(
                    f"#{issue.number} was in review but no open PR closes it"
                )
            if NEEDS_DECISION in issue.labels:
                plan.warnings.append(
                    f"#{issue.number} has no open blockers but needs a decision; "
                    f"leaving its status alone"
                )
                _relabel(issue, current, "needs a decision", plan, basis)
            else:
                _relabel(issue, READY, "no open blockers", plan, basis)
        else:
            _relabel(issue, current, "ready", plan, basis)
    return plan


Runner = Callable[[list[str]], str]


def run_gh(args: list[str]) -> str:
    """Run `gh api` with the given arguments and return its output."""
    done = subprocess.run(
        ["gh", "api", *args], capture_output=True, text=True, check=True
    )
    return done.stdout


class GhClient:
    """Read and write the queue through the GitHub API."""

    def __init__(self, repo: str, runner: Runner = run_gh) -> None:
        self.repo = repo
        self.runner = runner
        self._trees: dict[str, str] = {}
        self._reviewed_merges: dict[tuple[str, str], str] = {}

    def _pages(self, path: str) -> list[dict]:
        pages = json.loads(self.runner(["--paginate", "--slurp", path]))
        return [item for page in pages for item in page]

    def issues(self) -> list[Issue]:
        """Return every issue labelled `queue`, open or closed."""
        path = f"repos/{self.repo}/issues?labels=queue&state=all&per_page=100"
        return [
            Issue(
                number=item["number"],
                state=item["state"],
                labels=frozenset(label["name"] for label in item["labels"]),
                body=item.get("body") or "",
            )
            for item in self._pages(path)
            if "pull_request" not in item
        ]

    def pulls(self) -> list[Pull]:
        """Return the open pull requests with GitHub's closing references."""
        owner, name = self.repo.split("/")
        pulls: list[Pull] = []
        cursor = ""
        while True:
            args = ["graphql", "-f", f"query={PULLS_QUERY}"]
            args += ["-F", f"owner={owner}", "-F", f"name={name}"]
            if cursor:
                args += ["-f", f"after={cursor}"]
            data = json.loads(self.runner(args))["data"]["repository"]["pullRequests"]
            for node in data["nodes"]:
                base = node["baseRefName"]
                resolved = None
                closing = node["closingIssuesReferences"]
                if base == DEFAULT_BRANCH:
                    refs = closing["nodes"]
                    resolved = frozenset(
                        ref["number"]
                        for ref in refs
                        if ref["repository"]["nameWithOwner"].lower()
                        == self.repo.lower()
                    )
                pulls.append(
                    Pull(
                        node["number"],
                        base,
                        node["body"] or "",
                        resolved,
                        node.get("headRefOid", ""),
                        node.get("baseRefOid", ""),
                        node.get("isDraft", False),
                        node.get("mergeStateStatus", ""),
                        closing.get("pageInfo", {}).get("hasNextPage") is False,
                        node.get("headRefName") or "",
                        node.get("isCrossRepository") is False,
                    )
                )
            if not data["pageInfo"]["hasNextPage"]:
                return pulls
            cursor = data["pageInfo"]["endCursor"]

    def _issue(self, number: int) -> dict | None:
        try:
            return json.loads(self.runner([f"repos/{self.repo}/issues/{number}"]))
        except subprocess.CalledProcessError, json.JSONDecodeError:
            return None

    def issue_state(self, number: int) -> str | None:
        """Return `open` or `closed` for an issue, or `None` if it cannot be read."""
        issue = self._issue(number)
        return issue["state"] if issue else None

    def basis(self, number: int) -> Basis | None:
        """Read the issue's current basis, or `None` if it cannot be read."""
        issue = self._issue(number)
        if issue is None:
            return None
        labels = frozenset(label["name"] for label in issue["labels"])
        named = [] if issue["state"] != "open" else blockers(issue.get("body") or "")
        return Basis(
            issue["state"],
            labels & WATCHED_LABELS,
            tuple((n, self.issue_state(n) or "") for n in named),
            ()
            if issue["state"] != "open"
            else tuple(sorted(p.number for p in self.pulls() if number in closes(p))),
        )

    def apply(self, change: Change) -> bool:
        """Write one change, unless what the plan was based on has changed."""
        if self.basis(change.number) != change.basis:
            return False
        base = f"repos/{self.repo}/issues/{change.number}/labels"
        if change.add:
            args = ["-X", "POST", base]
            for label in change.add:
                args += ["-f", f"labels[]={label}"]
            self.runner(args)
        for label in change.remove:
            self.runner(["-X", "DELETE", f"{base}/{quote(label, safe='')}"])
        return True

    def has_claim(self, number: int) -> bool:
        """Tell whether an open mechanical issue still has an active claim."""
        items = self._pages(f"repos/{self.repo}/issues/{number}/comments?per_page=100")
        return (
            active_claim(
                [Comment(item["id"], item.get("body") or "") for item in items]
            )
            is not None
        )

    def _tree(self, commit: str) -> str | None:
        if not OID.fullmatch(commit):
            return None
        if commit not in self._trees:
            path = f"repos/{self.repo}/git/commits/{commit}"
            try:
                data = json.loads(self.runner([path]))
                tree = (data.get("tree") or {}).get("sha") or ""
            except subprocess.CalledProcessError, json.JSONDecodeError:
                return None
            if data.get("sha") != commit or not OID.fullmatch(tree):
                return None
            self._trees[commit] = tree
        return self._trees[commit]

    def _same_tree(self, first: str, second: str) -> bool:
        if first == second:
            return OID.fullmatch(first) is not None
        first_tree = self._tree(first)
        return first_tree is not None and first_tree == self._tree(second)

    def _approval_carries(self, pull: Pull, base: str, head: str) -> bool:
        if (base, head) == (pull.base_commit, pull.head):
            return True
        expected = self._preview_tree(pull)
        if expected is None:
            return False
        pair = (base, head)
        if pair not in self._reviewed_merges:
            tree = reviewed_merge_tree(
                f"https://github.com/{self.repo}.git", base, head
            )
            if tree is None or not OID.fullmatch(tree):
                return False
            self._reviewed_merges[pair] = tree
        return self._reviewed_merges[pair] == expected

    def latest_verdict(self, pull: Pull, *, require_pin: bool = False) -> str | None:
        """Use the newest trusted verdict if its reviewed inputs still match."""
        path = f"repos/{self.repo}/pulls/{pull.number}/reviews?per_page=100"
        for review in sorted(
            self._pages(path),
            key=lambda item: (item.get("submitted_at") or "", item["id"]),
            reverse=True,
        ):
            lines = (review.get("body") or "").splitlines()
            if (
                len(lines) < 2
                or lines[0] not in VERDICTS
                or not lines[1].startswith("Base: ")
                or not lines[1].removeprefix("Base: ").strip()
                or review.get("state") == "PENDING"
            ):
                continue
            login = (review.get("user") or {}).get("login")
            if not login:
                continue
            collaborator = (
                f"repos/{self.repo}/collaborators/{quote(login, safe='')}/permission"
            )
            permission = json.loads(self.runner([collaborator])).get("permission")
            if permission not in {"admin", "maintain", "write"}:
                continue
            # A stale trusted verdict supersedes older reviews too.
            reviewed_head = review.get("commit_id") or ""
            if len(lines) >= 3 and lines[2].startswith("Base commit:"):
                reviewed_base = lines[2].removeprefix("Base commit:").strip()
                if not (
                    self._same_tree(reviewed_head, pull.head)
                    and self._same_tree(reviewed_base, pull.base_commit)
                ):
                    return None
                if lines[0] == APPROVE and not self._approval_carries(
                    pull, reviewed_base, reviewed_head
                ):
                    return None
            elif (
                require_pin
                or reviewed_head != pull.head
                or lines[1] != f"Base: {pull.base}"
            ):
                return None
            if review.get("state") not in {"COMMENTED", "APPROVED"}:
                return CHANGES_REQUESTED
            return lines[0]
        return None

    def approved_candidate(
        self, pull: Pull, issues: list[Issue], *, require_pin: bool = False
    ) -> bool:
        """Check review and queue prerequisites common to merge and refresh."""
        return (
            pull.base == DEFAULT_BRANCH
            and bool(pull.head and pull.base_commit)
            and not pull.draft
            and pull.references_complete
            and permitted_by_queue(pull, issues, self.issue_state, self.has_claim)
            and self.latest_verdict(pull, require_pin=require_pin) == APPROVE
        )

    def can_merge(self, pull: Pull, issues: list[Issue]) -> bool:
        """Require a current approval, CI-gated GitHub readiness, and queue eligibility."""
        return (
            pull.merge_state == "CLEAN"
            and self.approved_candidate(pull, issues)
            and self.required_ci_passed(pull.head)
        )

    def _preview_tree(self, pull: Pull) -> str | None:
        owner, name = self.repo.split("/")
        query = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      baseRef { target { oid } }
      potentialMergeCommit { tree { oid } parents(first: 3) { nodes { oid } } }
    }
  }
}
"""
        data = json.loads(
            self.runner(
                [
                    "graphql",
                    "-f",
                    f"query={query}",
                    "-F",
                    f"owner={owner}",
                    "-F",
                    f"name={name}",
                    "-F",
                    f"number={pull.number}",
                ]
            )
        )
        pr = data["data"]["repository"]["pullRequest"] or {}
        live_base = ((pr.get("baseRef") or {}).get("target") or {}).get("oid")
        if live_base != pull.base_commit:
            return None
        preview = pr.get("potentialMergeCommit")
        if preview is None:
            return None
        parents = [parent["oid"] for parent in preview["parents"]["nodes"]]
        if parents != [pull.base_commit, pull.head]:
            return None
        tree = preview["tree"]["oid"]
        return tree if OID.fullmatch(tree) else None

    def can_refresh(self, pull: Pull, issues: list[Issue]) -> bool:
        """Allow a branch update only when GitHub's preview preserves the head tree."""
        if (
            pull.merge_state != "BEHIND"
            or not pull.same_repository
            or not pull.head_ref
            or pull.head_ref == DEFAULT_BRANCH
            or not self.approved_candidate(pull, issues, require_pin=True)
        ):
            return False
        preview = self._preview_tree(pull)
        return preview is not None and preview == self._tree(pull.head)

    def reviewed_children(self, parent: Pull, pulls: list[Pull]) -> dict[int, str]:
        """Find reviewed children to prioritize after landing a same-repo parent."""
        children: dict[int, str] = {}
        if not parent.same_repository or not parent.head_ref:
            return children
        for child in pulls:
            if (
                child.base != parent.head_ref
                or child.draft
                or not child.same_repository
            ):
                continue
            try:
                if self.latest_verdict(child, require_pin=True) == APPROVE:
                    children[child.number] = child.base
            except subprocess.CalledProcessError, json.JSONDecodeError:
                continue
        return children

    def _still_current(self, planned: Pull) -> bool:
        return (
            next((pull for pull in self.pulls() if pull.number == planned.number), None)
            == planned
        )

    def refresh(self, planned: Pull) -> bool:
        """Push a history-only refresh from the fixed preview and expected head."""
        if not self._still_current(planned) or not self.can_refresh(
            planned, self.issues()
        ):
            return False
        tree = self._tree(planned.head)
        if tree is None:
            return False
        push_refresh(
            f"https://github.com/{self.repo}.git",
            planned.head_ref,
            planned.head,
            planned.base_commit,
            tree,
        )
        return True

    def required_ci_passed(self, head: str) -> bool:
        """Require both configured GitHub Actions jobs to succeed on the exact head."""
        endpoint = f"repos/{self.repo}/branches/{DEFAULT_BRANCH}/protection/required_status_checks"
        protection = json.loads(self.runner([endpoint]))
        contexts = {
            check["context"]
            for check in protection.get("checks", [])
            if check.get("app_id") in {None, -1, GITHUB_ACTIONS_APP}
        }
        if protection.get("strict") is not True or not REQUIRED_CHECKS <= contexts:
            return False
        endpoint = (
            f"repos/{self.repo}/commits/{head}/check-runs?filter=latest&per_page=100"
        )
        pages = json.loads(self.runner(["--paginate", "--slurp", endpoint]))
        checks = [
            check
            for page in pages
            for check in page["check_runs"]
            if check.get("head_sha") == head
            and (check.get("app") or {}).get("id") == GITHUB_ACTIONS_APP
            and check.get("name") in REQUIRED_CHECKS
        ]
        return {check["name"] for check in checks} == REQUIRED_CHECKS and all(
            check.get("status") == "completed" and check.get("conclusion") == "success"
            for check in checks
        )

    def merge(self, planned: Pull) -> bool:
        """Recheck eligibility and ask GitHub to merge only the approved SHA."""
        if not self.can_merge(planned, self.issues()):
            return False
        if not self._still_current(planned):
            return False
        endpoint = f"repos/{self.repo}/pulls/{planned.number}/merge"
        data = json.loads(
            self.runner(
                [
                    "-X",
                    "PUT",
                    endpoint,
                    "-f",
                    f"sha={planned.head}",
                    "-f",
                    "merge_method=merge",
                ]
            )
        )
        return data.get("merged") is True


def _advance(
    client: GhClient, apply: bool, wait_seconds: int
) -> tuple[list[Issue], list[Pull]]:
    issues, pulls = client.issues(), client.pulls()
    deadline = time.monotonic() + wait_seconds
    attempted: set[Pull] = set()
    awaiting_retarget: dict[int, str] = {}
    awaiting_refresh: dict[int, str] = {}
    while True:
        pending = False
        stack = awaiting_retarget.keys() | awaiting_refresh.keys()
        for pull in sorted(
            pulls, key=lambda item: (item.number not in stack, item.number)
        ):
            try:
                if (
                    awaiting_retarget.get(pull.number) == pull.base
                    or awaiting_refresh.get(pull.number) == pull.head
                ):
                    pending = True
                    continue
                if pull in attempted:
                    continue
                if client.can_merge(pull, issues):
                    if not apply:
                        typer.echo(
                            f"PR #{pull.number}: would merge approved head {pull.head}"
                        )
                        continue
                    attempted.add(pull)
                    reviewed_children = client.reviewed_children(pull, pulls)
                    if client.merge(pull):
                        typer.echo(
                            f"PR #{pull.number}: merged approved head {pull.head}"
                        )
                        awaiting_retarget.pop(pull.number, None)
                        awaiting_refresh.pop(pull.number, None)
                        awaiting_retarget.update(reviewed_children)
                        break
                    typer.echo(
                        f"skipped PR #{pull.number}: merge prerequisites changed"
                    )
                elif client.can_refresh(pull, issues):
                    if not apply:
                        typer.echo(
                            f"PR #{pull.number}: would push unchanged-tree update"
                        )
                        continue
                    attempted.add(pull)
                    if client.refresh(pull):
                        typer.echo(f"PR #{pull.number}: pushed unchanged-tree update")
                        awaiting_refresh[pull.number] = pull.head
                        break
                    typer.echo(
                        f"skipped PR #{pull.number}: update prerequisites changed"
                    )
                elif (
                    pull.merge_state in {"BLOCKED", "CLEAN", "UNKNOWN", "UNSTABLE"}
                    and (
                        pull.number in awaiting_retarget
                        or pull.number in awaiting_refresh
                    )
                    and client.approved_candidate(pull, issues, require_pin=True)
                ):
                    pending = True
            except subprocess.SubprocessError, ValueError:
                typer.echo(f"warning: could not confirm or advance PR #{pull.number}")
        else:
            remaining = deadline - time.monotonic()
            if not pending or remaining <= 0:
                if apply and pending:
                    typer.echo(
                        "Stack updates or checks are pending. Run sync again to continue."
                    )
                return issues, pulls
            time.sleep(min(5, remaining))
        issues, pulls = client.issues(), client.pulls()


def sync(
    apply: Annotated[
        bool,
        typer.Option(
            "--apply",
            help="Merge eligible PRs and write labels. The default is a dry run.",
        ),
    ] = False,
    repo: Annotated[str, typer.Option(help="The repository as owner/name.")] = REPO,
    wait_seconds: Annotated[
        int,
        typer.Option(
            min=0,
            max=900,
            help="Wait up to this many seconds for stack retargets, updates and checks.",
        ),
    ] = 0,
) -> None:
    """Preview eligible merges and queue label changes, or perform them with --apply."""
    if wait_seconds and not apply:
        raise typer.BadParameter("--wait-seconds requires --apply")
    client = GhClient(repo)
    issues, pulls = _advance(client, apply, wait_seconds)
    plan = plan_changes(issues, pulls, client.issue_state)
    for change in plan.changes:
        parts = [f"+{label}" for label in change.add]
        parts += [f"-{label}" for label in change.remove]
        typer.echo(f"#{change.number}: {' '.join(parts)}  ({change.reason})")
        if apply and not client.apply(change):
            typer.echo(
                f"skipped #{change.number}: its status labels changed while syncing; "
                f"run again"
            )
    for warning in plan.warnings:
        typer.echo(f"warning: {warning}")
    if not plan.changes:
        typer.echo("The queue labels are up to date.")
    if not apply:
        typer.echo("Dry run. Pass --apply to make the listed changes.")
