"""Sync the work queue's status labels with the issues and pull requests on GitHub.

The queue is the set of issues labelled `queue`. This reads them with the `gh` CLI,
decides which `status:*` label each open issue should carry, and prints the changes.
It is a dry run unless `--apply` is given.
"""

import json
import re
import subprocess
from dataclasses import dataclass, field
from typing import Annotated
from urllib.parse import quote

import typer

REPO = "khwilson/verified-lcalc"
DEFAULT_BRANCH = "main"
READY = "status:ready"
IN_PROGRESS = "status:in-progress"
BLOCKED = "status:blocked"
IN_REVIEW = "status:in-review"
STATUS_LABELS = frozenset({READY, IN_PROGRESS, BLOCKED, IN_REVIEW})
USER_ACTION = "user-action"
NEEDS_DECISION = "needs-decision"

CLOSING = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s+#(\d+)", re.I)
BLOCKED_BY = re.compile(r"^Blocked by:?\s*(.+)$", re.I | re.M)
REFERENCE = re.compile(r"#(\d+)")


@dataclass(frozen=True)
class Issue:
    """A queue issue as the planner sees it."""

    number: int
    state: str
    labels: frozenset[str]
    body: str


@dataclass(frozen=True)
class Pull:
    """An open pull request."""

    number: int
    base: str
    body: str


@dataclass(frozen=True)
class Change:
    """Labels to add to and remove from one issue, with the reason."""

    number: int
    add: tuple[str, ...]
    remove: tuple[str, ...]
    reason: str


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
    """Return the issue numbers that a pull request body closes with a keyword."""
    return {int(number) for number in CLOSING.findall(body)}


def _relabel(issue: Issue, wanted: str | None, reason: str, plan: Plan) -> None:
    current = issue.labels & STATUS_LABELS
    target = frozenset({wanted}) if wanted else frozenset()
    remove = tuple(sorted(current - target))
    add = tuple(sorted(target - current))
    if add or remove:
        plan.changes.append(Change(issue.number, add, remove, reason))


def plan_changes(issues: list[Issue], pulls: list[Pull]) -> Plan:
    """Decide the status label of every queue issue from the issues and open PRs."""
    plan = Plan()
    states = {issue.number: issue.state for issue in issues}
    closed_by: dict[int, list[int]] = {}
    for pull in pulls:
        for number in sorted(closing_targets(pull.body)):
            if number in states and pull.base != DEFAULT_BRANCH:
                plan.warnings.append(
                    f"PR #{pull.number} closes #{number} but targets {pull.base}, "
                    f"so merging it will not close the issue"
                )
            closed_by.setdefault(number, []).append(pull.number)

    for issue in sorted(issues, key=lambda item: item.number):
        if issue.state != "open":
            _relabel(issue, None, "issue is closed", plan)
            continue
        if USER_ACTION in issue.labels:
            continue
        current = issue.labels & STATUS_LABELS
        waiting = [
            number for number in blockers(issue.body) if states.get(number) != "closed"
        ]
        unknown = [n for n in blockers(issue.body) if n not in states]
        if unknown:
            plan.warnings.append(
                f"#{issue.number} is blocked by {sorted(unknown)}, which are not queue "
                f"issues; treating them as open"
            )
        if issue.number in closed_by:
            prs = ", ".join(f"#{n}" for n in closed_by[issue.number])
            _relabel(issue, IN_REVIEW, f"open PR {prs} closes it", plan)
        elif IN_PROGRESS in current:
            continue
        elif waiting:
            blocked_on = ", ".join(f"#{n}" for n in waiting)
            _relabel(issue, BLOCKED, f"blocked by open {blocked_on}", plan)
        elif not current or current == {BLOCKED}:
            if NEEDS_DECISION in issue.labels:
                plan.warnings.append(
                    f"#{issue.number} has no open blockers but needs a decision; "
                    f"leaving its status alone"
                )
            else:
                _relabel(issue, READY, "no open blockers", plan)
        elif IN_REVIEW in current:
            plan.warnings.append(
                f"#{issue.number} is marked in review but no open PR closes it"
            )
    return plan


class GhClient:
    """Read and write the queue through the `gh` CLI."""

    def __init__(self, repo: str) -> None:
        self.repo = repo

    def _api(self, *args: str) -> str:
        done = subprocess.run(
            ["gh", "api", *args], capture_output=True, text=True, check=True
        )
        return done.stdout

    def _pages(self, path: str) -> list[dict]:
        pages = json.loads(self._api("--paginate", "--slurp", path))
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
        """Return the open pull requests."""
        path = f"repos/{self.repo}/pulls?state=open&per_page=100"
        return [
            Pull(item["number"], item["base"]["ref"], item.get("body") or "")
            for item in self._pages(path)
        ]

    def apply(self, change: Change) -> None:
        """Write one change to GitHub."""
        base = f"repos/{self.repo}/issues/{change.number}/labels"
        for label in change.remove:
            self._api("-X", "DELETE", f"{base}/{quote(label, safe='')}")
        if change.add:
            args = ["-X", "POST", base]
            for label in change.add:
                args += ["-f", f"labels[]={label}"]
            self._api(*args)


app = typer.Typer(help="Keep the work queue's status labels in step with GitHub.")


@app.command()
def sync(
    apply: Annotated[
        bool,
        typer.Option("--apply", help="Write the changes. The default is a dry run."),
    ] = False,
    repo: Annotated[str, typer.Option(help="The repository as owner/name.")] = REPO,
) -> None:
    """Print the label changes the queue needs, and make them with --apply."""
    client = GhClient(repo)
    plan = plan_changes(client.issues(), client.pulls())
    for change in plan.changes:
        parts = [f"+{label}" for label in change.add]
        parts += [f"-{label}" for label in change.remove]
        typer.echo(f"#{change.number}: {' '.join(parts)}  ({change.reason})")
        if apply:
            client.apply(change)
    for warning in plan.warnings:
        typer.echo(f"warning: {warning}")
    if not plan.changes:
        typer.echo("The queue labels are up to date.")
    elif not apply:
        typer.echo("Dry run. Pass --apply to write these changes.")


if __name__ == "__main__":
    app()
