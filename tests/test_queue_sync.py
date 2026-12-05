"""Tests for the work-queue label sync."""

import json
import subprocess
import unittest
from collections.abc import Callable
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import mock
from urllib.parse import unquote

from typer.testing import CliRunner

from verified_lmfdb.cli import app
from verified_lmfdb.queue import sync as queue_sync
from verified_lmfdb.queue.refresh import reviewed_merge_tree
from verified_lmfdb.queue.sync import (
    Change,
    GhClient,
    Issue,
    Pull,
    blockers,
    closing_targets,
    plan_changes,
)

REPO = "owner/repo"


def issue(number: int, labels: set[str], body: str = "", state: str = "open") -> Issue:
    return Issue(number, state, frozenset({"queue", *labels}), body)


def ref(number: int, repo: str = REPO) -> dict:
    return {"number": number, "repository": {"nameWithOwner": repo}}


def by_number(changes: list[Change]) -> dict[int, Change]:
    return {change.number: change for change in changes}


class ParsingTests(unittest.TestCase):
    def test_blockers_reads_every_reference_on_the_line(self) -> None:
        body = "Scope.\n\nBlocked by: #12, #13\n\nWorking rules: see #99."
        self.assertEqual(blockers(body), [12, 13])

    def test_blockers_ignores_references_elsewhere(self) -> None:
        self.assertEqual(blockers("See #5 and Closes #6."), [])

    def test_empty_blocked_by_line_does_not_read_the_next_line(self) -> None:
        self.assertEqual(blockers("Blocked by:\n\nNotes on #42"), [])

    def test_closing_keywords_with_and_without_a_colon(self) -> None:
        body = "Closes #1. fixes #2, Resolved #3, Fixes: #12 but not #4 or disclose #5."
        self.assertEqual(closing_targets(body), {1, 2, 3, 12})

    def test_a_directive_for_another_repository_is_not_a_target(self) -> None:
        self.assertEqual(closing_targets("Closes other/project#7"), set())

    def test_closing_keyword_inside_code_is_ignored(self) -> None:
        body = "The syntax is `Closes #12`.\n```\nFixes #13\n```\nCloses #14"
        self.assertEqual(closing_targets(body), {14})


class PlanTests(unittest.TestCase):
    def test_blocker_closed_makes_ready(self) -> None:
        issues = [
            issue(1, set(), state="closed"),
            issue(2, {"status:blocked"}, "Blocked by: #1"),
        ]
        change = by_number(plan_changes(issues, []).changes)[2]
        self.assertEqual(
            (change.add, change.remove), (("status:ready",), ("status:blocked",))
        )

    def test_open_blocker_makes_blocked(self) -> None:
        issues = [
            issue(1, {"status:ready"}),
            issue(2, {"status:ready"}, "Blocked by: #1"),
        ]
        change = by_number(plan_changes(issues, []).changes)[2]
        self.assertEqual(
            (change.add, change.remove), (("status:blocked",), ("status:ready",))
        )

    def test_open_pr_with_closing_keyword_makes_in_review(self) -> None:
        issues = [issue(7, {"status:in-progress"})]
        pulls = [Pull(20, "main", "Closes #7")]
        change = by_number(plan_changes(issues, pulls).changes)[7]
        self.assertEqual(change.add, ("status:in-review",))
        self.assertEqual(change.remove, ("status:in-progress",))

    def test_resolved_references_of_a_main_pr_decide_in_review(self) -> None:
        issues = [issue(7, {"status:in-progress"})]
        pulls = [Pull(20, "main", "No keyword here", frozenset({7}))]
        change = by_number(plan_changes(issues, pulls).changes)[7]
        self.assertEqual(change.add, ("status:in-review",))

    def test_resolved_references_replace_the_body_of_a_main_pr(self) -> None:
        issues = [issue(7, {"status:in-progress"})]
        pulls = [Pull(20, "main", "The syntax is Closes #7", frozenset())]
        self.assertEqual(plan_changes(issues, pulls).changes, [])

    def test_in_progress_is_kept_while_a_blocker_is_open(self) -> None:
        issues = [
            issue(1, {"status:ready"}),
            issue(2, {"status:in-progress"}, "Blocked by: #1"),
        ]
        self.assertEqual(plan_changes(issues, []).changes, [])

    def test_ready_and_in_progress_normalize_to_in_progress(self) -> None:
        issues = [issue(2, {"status:ready", "status:in-progress"})]
        change = by_number(plan_changes(issues, []).changes)[2]
        self.assertEqual((change.add, change.remove), ((), ("status:ready",)))

    def test_ready_and_blocked_normalize_by_the_blockers(self) -> None:
        both = {"status:ready", "status:blocked"}
        closed = [issue(1, set(), state="closed"), issue(2, both, "Blocked by: #1")]
        change = by_number(plan_changes(closed, []).changes)[2]
        self.assertEqual((change.add, change.remove), ((), ("status:blocked",)))
        opened = [issue(1, {"status:ready"}), issue(2, both, "Blocked by: #1")]
        change = by_number(plan_changes(opened, []).changes)[2]
        self.assertEqual((change.add, change.remove), ((), ("status:ready",)))

    def test_closed_issue_loses_status_labels(self) -> None:
        issues = [issue(3, {"status:in-review"}, state="closed")]
        change = by_number(plan_changes(issues, []).changes)[3]
        self.assertEqual((change.add, change.remove), ((), ("status:in-review",)))

    def test_needs_decision_is_not_made_ready(self) -> None:
        issues = [issue(4, {"status:blocked", "needs-decision"})]
        plan = plan_changes(issues, [])
        self.assertEqual(plan.changes, [])
        self.assertTrue(any("needs a decision" in w for w in plan.warnings))

    def test_user_action_issues_are_left_alone(self) -> None:
        self.assertEqual(plan_changes([issue(5, {"user-action"})], []).changes, [])

    def test_unlabelled_issue_without_blockers_becomes_ready(self) -> None:
        change = by_number(plan_changes([issue(6, set())], []).changes)[6]
        self.assertEqual(change.add, ("status:ready",))

    def test_closing_keyword_on_a_stacked_pr_warns_and_marks_in_review(self) -> None:
        issues = [issue(8, {"status:in-progress"})]
        plan = plan_changes(issues, [Pull(21, "queue/other", "Closes #8")])
        self.assertTrue(any("targets queue/other" in w for w in plan.warnings))
        self.assertEqual(by_number(plan.changes)[8].add, ("status:in-review",))

    def test_quoted_directive_on_a_stacked_pr_does_not_warn(self) -> None:
        issues = [issue(8, {"status:in-progress"})]
        plan = plan_changes(issues, [Pull(21, "queue/other", "Use `Closes #8`.")])
        self.assertEqual((plan.changes, plan.warnings), ([], []))

    def test_in_review_without_a_pr_returns_to_ready_with_a_warning(self) -> None:
        plan = plan_changes([issue(9, {"status:in-review"})], [])
        change = by_number(plan.changes)[9]
        self.assertEqual(
            (change.add, change.remove), (("status:ready",), ("status:in-review",))
        )
        self.assertTrue(any("no open PR" in w for w in plan.warnings))

    def test_in_review_without_a_pr_returns_to_blocked_when_a_blocker_is_open(
        self,
    ) -> None:
        issues = [
            issue(1, {"status:ready"}),
            issue(9, {"status:in-review"}, "Blocked by: #1"),
        ]
        change = by_number(plan_changes(issues, []).changes)[9]
        self.assertEqual(change.add, ("status:blocked",))

    def test_blocker_outside_the_queue_is_looked_up(self) -> None:
        issues = [issue(10, {"status:blocked"}, "Blocked by: #999")]
        plan = plan_changes(issues, [], lambda number: "closed")
        self.assertEqual(by_number(plan.changes)[10].add, ("status:ready",))
        self.assertEqual(plan.warnings, [])

    def test_blocker_that_cannot_be_looked_up_counts_as_open(self) -> None:
        issues = [issue(10, {"status:ready"}, "Blocked by: #999")]
        plan = plan_changes(issues, [], lambda number: None)
        self.assertEqual(by_number(plan.changes)[10].add, ("status:blocked",))
        self.assertTrue(any("could not look up" in w for w in plan.warnings))

    def test_a_correct_queue_has_no_changes(self) -> None:
        issues = [
            issue(1, {"status:ready"}),
            issue(2, {"status:blocked"}, "Blocked by: #1"),
        ]
        self.assertEqual(plan_changes(issues, []).changes, [])


class FakeGitHub:
    """An in-memory stand-in for `gh api`, used to drive the real client."""

    def __init__(self) -> None:
        self.issues: dict[int, dict] = {}
        self.pulls: list[dict] = []
        self.reviews: dict[int, list[dict]] = {}
        self.comments: dict[int, list[dict]] = {}
        self.permission: dict[str, str] = {"owner": "admin"}
        self.protection: dict = {
            "strict": True,
            "checks": [
                {"context": name, "app_id": 15368}
                for name in sorted(queue_sync.REQUIRED_CHECKS)
            ],
        }
        self.checks: list[dict] = []
        self.merges: list[list[str]] = []
        self.trees: dict[str, str] = {}
        self.previews: dict[int, dict] = {}
        self.live_bases: dict[int, str] = {}
        self.hook: Callable[[str, str], None] = lambda method, path: None

    def add(
        self, number: int, labels: set[str], body: str = "", state: str = "open"
    ) -> None:
        self.issues[number] = {
            "number": number,
            "state": state,
            "body": body,
            "labels": [{"name": name} for name in sorted({"queue", *labels})],
        }

    def labels(self, number: int) -> set[str]:
        return {label["name"] for label in self.issues[number]["labels"]}

    def __call__(self, args: list[str]) -> str:
        method = "GET"
        if "-X" in args:
            method = args[args.index("-X") + 1]
        path = next(a for a in args if a.startswith("repos/") or a == "graphql")
        self.hook(method, path)
        if path == "graphql":
            if any("potentialMergeCommit" in arg for arg in args):
                number = int(next(arg for arg in args if arg.startswith("number="))[7:])
                node = next((pr for pr in self.pulls if pr["number"] == number), {})
                live_base = self.live_bases.get(number, node.get("baseRefOid"))
                return json.dumps(
                    {
                        "data": {
                            "repository": {
                                "pullRequest": {
                                    "baseRef": {"target": {"oid": live_base}},
                                    "potentialMergeCommit": self.previews.get(number),
                                }
                            }
                        }
                    }
                )
            return json.dumps(
                {
                    "data": {
                        "repository": {
                            "pullRequests": {
                                "pageInfo": {"hasNextPage": False, "endCursor": None},
                                "nodes": self.pulls,
                            }
                        }
                    }
                }
            )
        if "/git/commits/" in path:
            sha = path.rsplit("/", 1)[-1]
            if sha not in self.trees:
                raise subprocess.CalledProcessError(1, ["gh", "api", path])
            return json.dumps({"sha": sha, "tree": {"sha": self.trees[sha]}})
        if "/collaborators/" in path:
            login = path.split("/")[-2]
            return json.dumps({"permission": self.permission.get(login, "read")})
        if path.endswith("/required_status_checks"):
            return json.dumps(self.protection)
        if "/check-runs?" in path:
            return json.dumps([{"check_runs": self.checks}])
        if "/pulls/" in path:
            number = int(path.split("/pulls/")[1].split("/")[0])
            if method == "PUT":
                self.merges.append(args)
                pull = next(item for item in self.pulls if item["number"] == number)
                for closed in pull["closingIssuesReferences"]["nodes"]:
                    self.issues[closed["number"]]["state"] = "closed"
                self.pulls.remove(pull)
                return '{"merged": true}'
            return json.dumps([self.reviews.get(number, [])])
        if "/comments?" in path:
            number = int(path.split("/issues/")[1].split("/")[0])
            return json.dumps([self.comments.get(number, [])])
        if "--slurp" in args:
            return json.dumps([list(self.issues.values())])
        number = int(path.split("/issues/")[1].split("/")[0])
        if number not in self.issues:
            raise subprocess.CalledProcessError(1, ["gh", "api", path])
        if method == "POST":
            for arg in args:
                if arg.startswith("labels[]="):
                    name = arg.removeprefix("labels[]=")
                    if name not in self.labels(number):
                        self.issues[number]["labels"].append({"name": name})
            return "[]"
        if method == "DELETE":
            name = unquote(path.rsplit("/", 1)[1])
            self.issues[number]["labels"] = [
                label
                for label in self.issues[number]["labels"]
                if label["name"] != name
            ]
            return "[]"
        return json.dumps(self.issues[number])


class ClientTests(unittest.TestCase):
    def setUp(self) -> None:
        self.api = FakeGitHub()
        self.client = GhClient(REPO, self.api)

    def run_sync(self) -> list[bool]:
        plan = plan_changes(
            self.client.issues(), self.client.pulls(), self.client.issue_state
        )
        return [self.client.apply(change) for change in plan.changes]

    def test_apply_writes_a_blocked_to_ready_change(self) -> None:
        self.api.add(1, set(), state="closed")
        self.api.add(2, {"status:blocked"}, "Blocked by: #1")
        self.assertEqual(self.run_sync(), [True])
        self.assertEqual(self.api.labels(2), {"queue", "status:ready"})

    def test_concurrent_claim_is_not_overwritten(self) -> None:
        self.api.add(2, {"status:blocked"})
        plan = plan_changes(self.client.issues(), self.client.pulls())
        self.api.issues[2]["labels"].append({"name": "status:in-progress"})
        results = [self.client.apply(change) for change in plan.changes]
        self.assertEqual(results, [False])
        self.assertIn("status:in-progress", self.api.labels(2))
        self.assertIn("status:blocked", self.api.labels(2))

    def test_interrupted_update_converges_on_the_next_run(self) -> None:
        self.api.add(2, {"status:blocked"})
        calls: list[str] = []

        def fail_first_delete(method: str, path: str) -> None:
            if method == "DELETE" and not calls:
                calls.append(path)
                raise subprocess.CalledProcessError(1, ["gh", "api", path])

        self.api.hook = fail_first_delete
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_sync()
        self.assertEqual(
            self.api.labels(2) & queue_sync.STATUS_LABELS,
            {"status:ready", "status:blocked"},
        )
        self.api.hook = lambda method, path: None
        self.assertEqual(self.run_sync(), [True])
        self.assertEqual(self.api.labels(2), {"queue", "status:ready"})
        self.assertEqual(self.run_sync(), [])

    def test_unreadable_issue_is_skipped_not_written(self) -> None:
        self.api.add(2, {"status:blocked"})
        plan = plan_changes(self.client.issues(), self.client.pulls())
        del self.api.issues[2]
        results = [self.client.apply(change) for change in plan.changes]
        self.assertEqual(results, [False])

    def test_pulls_use_closing_references_only_for_the_default_branch(self) -> None:
        self.api.add(7, {"status:in-progress"})
        self.api.pulls = [
            {
                "number": 20,
                "baseRefName": "main",
                "body": None,
                "closingIssuesReferences": {"nodes": [ref(7)]},
            },
            {
                "number": 21,
                "baseRefName": "queue/x",
                "body": "Closes #7",
                "closingIssuesReferences": {"nodes": []},
            },
        ]
        pulls = self.client.pulls()
        self.assertEqual(pulls[0].resolved, frozenset({7}))
        self.assertIsNone(pulls[1].resolved)

    def test_closing_reference_in_another_repository_is_not_this_issue(self) -> None:
        self.api.add(7, {"status:in-progress"})
        self.api.pulls = [
            {
                "number": 20,
                "baseRefName": "main",
                "body": "Closes other/project#7",
                "closingIssuesReferences": {"nodes": [ref(7, "other/project")]},
            }
        ]
        self.assertEqual(self.client.pulls()[0].resolved, frozenset())
        self.assertEqual(self.run_sync(), [])
        self.assertNotIn("status:in-review", self.api.labels(7))

    def test_a_plan_goes_stale_when_its_basis_changes(self) -> None:
        def close(api: FakeGitHub) -> None:
            api.issues[2]["state"] = "closed"

        def unqueue(api: FakeGitHub) -> None:
            api.issues[2]["labels"] = [
                x for x in api.issues[2]["labels"] if x["name"] != "queue"
            ]

        def flag(name: str) -> Callable[[FakeGitHub], None]:
            def add(api: FakeGitHub) -> None:
                api.issues[2]["labels"].append({"name": name})

            return add

        def new_blocker(api: FakeGitHub) -> None:
            api.add(3, set())
            api.issues[2]["body"] = "Blocked by: #1, #3"

        def blocker_reopens(api: FakeGitHub) -> None:
            api.issues[1]["state"] = "open"

        cases = {
            "closed": close,
            "dequeued": unqueue,
            "needs-decision": flag("needs-decision"),
            "user-action": flag("user-action"),
            "new blocker": new_blocker,
            "blocker reopens": blocker_reopens,
        }
        for name, change_issue in cases.items():
            with self.subTest(name):
                self.api = FakeGitHub()
                self.client = GhClient(REPO, self.api)
                self.api.add(1, set(), state="closed")
                self.api.add(2, {"status:blocked"}, "Blocked by: #1")
                plan = plan_changes(
                    self.client.issues(), self.client.pulls(), self.client.issue_state
                )
                self.assertEqual([c.number for c in plan.changes], [2])
                before = self.api.labels(2)
                change_issue(self.api)
                labels_after_change = self.api.labels(2)
                results = [self.client.apply(c) for c in plan.changes]
                self.assertEqual(results, [False])
                self.assertEqual(self.api.labels(2), labels_after_change)
                self.assertNotIn("status:ready", self.api.labels(2))
                self.assertIn("status:blocked", before)

    def test_a_pull_request_that_goes_away_before_apply_is_not_trusted(self) -> None:
        def pull(links: list[dict]) -> dict:
            return {
                "number": 20,
                "baseRefName": "main",
                "body": "Closes #7",
                "closingIssuesReferences": {"nodes": links},
            }

        cases = {
            "pull request closed": lambda: setattr(self.api, "pulls", []),
            "closing link dropped": lambda: setattr(self.api, "pulls", [pull([])]),
        }
        for name, change_pulls in cases.items():
            with self.subTest(name):
                self.api = FakeGitHub()
                self.client = GhClient(REPO, self.api)
                self.api.add(7, {"status:ready"})
                self.api.pulls = [pull([ref(7)])]
                plan = plan_changes(
                    self.client.issues(), self.client.pulls(), self.client.issue_state
                )
                self.assertEqual(by_number(plan.changes)[7].add, ("status:in-review",))
                change_pulls()
                results = [self.client.apply(c) for c in plan.changes]
                self.assertEqual(results, [False])
                self.assertEqual(
                    self.api.labels(7) & queue_sync.STATUS_LABELS, {"status:ready"}
                )

    def test_a_new_pull_request_before_apply_is_not_missed(self) -> None:
        self.api.add(7, {"status:in-progress"})
        plan = plan_changes(self.client.issues(), self.client.pulls())
        self.assertEqual(plan.changes, [])
        self.api.add(8, {"status:blocked"})
        plan = plan_changes(self.client.issues(), self.client.pulls())
        self.api.pulls = [
            {
                "number": 21,
                "baseRefName": "main",
                "body": "Closes #8",
                "closingIssuesReferences": {"nodes": [ref(8)]},
            }
        ]
        results = [self.client.apply(c) for c in plan.changes]
        self.assertEqual(results, [False])
        self.assertIn("status:blocked", self.api.labels(8))

    def test_pull_requests_are_not_read_as_issues(self) -> None:
        self.api.add(1, set())
        self.api.add(2, set())
        self.api.issues[2]["pull_request"] = {"url": "x"}
        self.assertEqual([i.number for i in self.client.issues()], [1])


class MergeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.api = FakeGitHub()
        self.client = GhClient(REPO, self.api)
        self.api.add(7, {"status:in-review"}, "")
        self.node: dict = {
            "number": 20,
            "baseRefName": "main",
            "body": "Closes #7",
            "headRefOid": "a" * 40,
            "baseRefOid": "b" * 40,
            "isDraft": False,
            "mergeStateStatus": "CLEAN",
            "closingIssuesReferences": {
                "nodes": [ref(7)],
                "pageInfo": {"hasNextPage": False},
            },
        }
        self.api.pulls = [self.node]
        self.api.checks = [
            {
                "name": name,
                "status": "completed",
                "conclusion": "success",
                "head_sha": self.node["headRefOid"],
                "app": {"id": 15368},
            }
            for name in sorted(queue_sync.REQUIRED_CHECKS)
        ]
        self.review = {
            "id": 1,
            "state": "COMMENTED",
            "body": "Verdict: Approve\nBase: main\n\nReviewed.",
            "commit_id": self.node["headRefOid"],
            "user": {"login": "owner"},
        }
        self.api.reviews[20] = [self.review]
        push_patch = mock.patch.object(queue_sync, "push_refresh")
        self.push = push_patch.start()
        self.addCleanup(push_patch.stop)

        merge_tree_patch = mock.patch.object(queue_sync, "reviewed_merge_tree")
        self.reviewed_merge_tree = merge_tree_patch.start()
        self.addCleanup(merge_tree_patch.stop)

    def eligible(self) -> bool:
        return self.client.can_merge(self.client.pulls()[0], self.client.issues())

    def test_dry_run_and_apply_merge_exact_approved_head_then_sync_labels(self) -> None:
        with mock.patch.object(queue_sync, "GhClient", return_value=self.client):
            dry = CliRunner().invoke(app, ["queue", "sync"])
            self.assertEqual(dry.exit_code, 0, dry.output)
            self.assertIn("would merge approved head", dry.output)
            self.assertEqual(self.api.merges, [])
            result = CliRunner().invoke(app, ["queue", "sync", "--apply"])
        self.assertEqual(result.exit_code, 0, result.output)
        self.assertIn("merged approved head", result.output)
        self.assertEqual(len(self.api.merges), 1)
        self.assertIn(f"sha={self.node['headRefOid']}", self.api.merges[0])
        self.assertEqual(self.api.labels(7), {"queue"})

    def test_changes_requested_supersedes_approval_until_reapproved(self) -> None:
        verdict = dict(self.review, id=2, body="Verdict: Changes Requested\nBase: main")
        self.api.reviews[20].insert(0, verdict)
        self.assertFalse(self.eligible())
        self.api.reviews[20].append(dict(self.review, id=3))
        self.assertTrue(self.eligible())

    def test_stale_latest_harness_verdict_cannot_revive_a_manual_approval(self) -> None:
        initial_base = self.node["baseRefOid"]
        self.api.reviews[20].append(
            dict(
                self.review,
                id=2,
                body=f"Verdict: Changes Requested\nBase: main\nBase commit: {initial_base}",
            )
        )
        self.assertEqual(
            self.client.latest_verdict(self.client.pulls()[0]),
            queue_sync.CHANGES_REQUESTED,
        )
        self.node["baseRefOid"] = "c" * 40
        self.assertIsNone(self.client.latest_verdict(self.client.pulls()[0]))
        self.assertFalse(self.eligible())
        self.api.reviews[20].append(dict(self.review, id=3))
        self.assertTrue(self.eligible())

    def test_review_requires_trusted_current_explicit_verdict(self) -> None:
        cases = [
            {"state": "PENDING"},
            {"state": "DISMISSED"},
            {"commit_id": "old"},
            {"body": "Verdict: Approve / Changes Requested\nBase: main"},
            {"body": "Notes\nVerdict: Approve\nBase: main"},
            {"body": "Verdict: Approve\nBase: queue/base"},
            {"body": "Verdict: Approve\nBase: main\nBase commit: old"},
            {"body": "Simulation: Approve\nBase: main"},
            {"user": {"login": "outsider"}},
        ]
        for overrides in cases:
            with self.subTest(overrides=overrides):
                self.api.reviews[20] = [dict(self.review, **overrides)]
                self.assertFalse(self.eligible())

    def test_pinned_verdict_follows_matching_trees_across_retarget_and_refresh(
        self,
    ) -> None:
        old_head, new_head = self.node["headRefOid"], "c" * 40
        old_base, new_base = "d" * 40, self.node["baseRefOid"]
        self.review["body"] = (
            f"Verdict: Approve\nBase: queue/base\nBase commit: {old_base}"
        )
        self.node["headRefOid"] = new_head
        self.api.trees = {
            old_head: "1" * 40,
            new_head: "1" * 40,
            old_base: "2" * 40,
            new_base: "2" * 40,
        }
        self.reviewed_merge_tree.return_value = "4" * 40
        self.api.previews[20] = {
            "tree": {"oid": "4" * 40},
            "parents": {"nodes": [{"oid": new_base}, {"oid": new_head}]},
        }
        for check in self.api.checks:
            check["head_sha"] = new_head
        for changed in (None, new_head, new_base):
            with self.subTest(changed=changed):
                trees = self.api.trees.copy()
                if changed:
                    self.api.trees[changed] = "3" * 40
                self.client = GhClient(REPO, self.api)
                self.assertEqual(self.eligible(), changed is None)
                self.api.trees = trees

        self.client = GhClient(REPO, self.api)
        self.api.trees.pop(old_base)
        self.assertFalse(self.eligible())
        self.api.trees[old_base] = "2" * 40
        self.api.reviews[20].append(
            dict(
                self.review,
                id=2,
                body=f"Verdict: Changes Requested\nBase: main\nBase commit: {new_base}",
                commit_id=new_head,
            )
        )
        self.assertFalse(self.eligible())

    def test_same_tip_tree_can_hide_a_changed_merge_result(self) -> None:
        with TemporaryDirectory() as directory:
            self.check_merge_results(directory)

    def check_merge_results(self, directory: str) -> None:
        def git(*args: str) -> str:
            return subprocess.run(
                ["git", *args],
                cwd=directory,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip()

        git("init", "--initial-branch=main")
        git("config", "user.email", "queue@example.test")
        git("config", "user.name", "Queue tests")
        base_file = Path(directory) / "base.txt"
        base_file.write_text("original")
        git("add", "base.txt")
        git("commit", "-m", "initial")
        git("switch", "-c", "reviewed")
        (Path(directory) / "feature.txt").write_text("reviewed feature")
        git("add", "feature.txt")
        git("commit", "-m", "feature")
        reviewed = git("rev-parse", "HEAD")
        reviewed_tree = git("rev-parse", "HEAD^{tree}")
        git("switch", "main")
        base_file.write_text("new base content")
        git("commit", "-am", "main moved")
        base = git("rev-parse", "HEAD")

        history_only = git(
            "commit-tree", reviewed_tree, "-p", reviewed, "-m", "same content"
        )
        duplicate_tree = git(
            "commit-tree",
            reviewed_tree,
            "-p",
            reviewed,
            "-p",
            base,
            "-m",
            "revert base content",
        )
        expected = git("merge-tree", "--write-tree", base, reviewed)
        self.assertNotEqual(expected, reviewed_tree)
        self.assertEqual(
            git("merge-tree", "--write-tree", base, duplicate_tree), reviewed_tree
        )
        self.review.update(
            body=f"Verdict: Approve\nBase: main\nBase commit: {base}",
            commit_id=reviewed,
        )
        self.api.trees = {
            reviewed: reviewed_tree,
            history_only: reviewed_tree,
            duplicate_tree: reviewed_tree,
        }
        self.reviewed_merge_tree.side_effect = lambda _remote, old_base, old_head: (
            reviewed_merge_tree(directory, old_base, old_head)
        )
        for head, approves in [(history_only, True), (duplicate_tree, False)]:
            with self.subTest(head=head):
                self.node.update(headRefOid=head, baseRefOid=base)
                self.api.previews[20] = {
                    "tree": {"oid": git("merge-tree", "--write-tree", base, head)},
                    "parents": {"nodes": [{"oid": base}, {"oid": head}]},
                }
                verdict = self.client.latest_verdict(self.client.pulls()[0])
                self.assertEqual(verdict, queue_sync.APPROVE if approves else None)

    def test_refresh_requires_pinned_review_and_tree_preserving_preview(self) -> None:
        head, base = self.node["headRefOid"], self.node["baseRefOid"]
        self.node.update(
            isCrossRepository=False, mergeStateStatus="BEHIND", headRefName="queue/pr"
        )
        self.api.trees[head] = "1" * 40
        self.api.previews[20] = {
            "tree": {"oid": "1" * 40},
            "parents": {"nodes": [{"oid": base}, {"oid": head}]},
        }
        self.assertFalse(self.client.refresh(self.client.pulls()[0]))
        self.review["body"] = f"Verdict: Approve\nBase: main\nBase commit: {base}"
        for tree in ("2" * 40, "1" * 40):
            self.api.previews[20]["tree"]["oid"] = tree
            self.assertEqual(
                self.client.refresh(self.client.pulls()[0]), tree == "1" * 40
            )
        self.push.assert_called_once_with(
            f"https://github.com/{REPO}.git", "queue/pr", head, base, "1" * 40
        )
        self.api.previews[20]["parents"]["nodes"][0]["oid"] = "c" * 40
        self.assertFalse(self.client.refresh(self.client.pulls()[0]))
        self.assertEqual(self.push.call_count, 1)

    def test_refresh_rechecks_live_base_with_matching_stale_preview(self) -> None:
        head, base = self.node["headRefOid"], self.node["baseRefOid"]
        self.node.update(
            isCrossRepository=False, mergeStateStatus="BEHIND", headRefName="queue/pr"
        )
        self.api.trees[head] = "1" * 40
        self.api.previews[20] = {
            "tree": {"oid": "1" * 40},
            "parents": {"nodes": [{"oid": base}, {"oid": head}]},
        }
        self.review["body"] = f"Verdict: Approve\nBase: main\nBase commit: {base}"
        planned = self.client.pulls()[0]
        self.assertTrue(self.client.can_refresh(planned, self.client.issues()))

        # GitHub advances the branch without updating the PR snapshot or preview.
        self.api.live_bases[20] = "c" * 40
        self.assertEqual(self.client.pulls()[0], planned)
        self.assertFalse(self.client.refresh(planned))
        self.push.assert_not_called()

    def test_sync_follows_retarget_and_waits_for_checks_on_the_refresh_sha(
        self,
    ) -> None:
        self.api.add(8, {"status:in-review"}, "Blocked by: #7")
        self.node.update(headRefName="queue/parent", isCrossRepository=False)
        parent_head, old_head, new_head, new_base = (
            self.node["headRefOid"],
            "c" * 40,
            "d" * 40,
            "e" * 40,
        )
        child = {
            **self.node,
            "number": 19,
            "baseRefName": "queue/parent",
            "baseRefOid": parent_head,
            "headRefName": "queue/child",
            "headRefOid": old_head,
            "body": "Closes #8",
            "closingIssuesReferences": {
                "nodes": [ref(8)],
                "pageInfo": {"hasNextPage": False},
            },
        }
        self.api.pulls.append(child)
        reviewed_head = "f" * 40
        self.api.trees = {
            parent_head: "1" * 40,
            new_base: "1" * 40,
            old_head: "2" * 40,
            new_head: "2" * 40,
            reviewed_head: "2" * 40,
        }
        self.api.reviews[19] = [
            dict(
                self.review,
                body=f"Verdict: Approve\nBase: queue/parent\nBase commit: {parent_head}",
                commit_id=reviewed_head,
            )
        ]
        self.api.previews[19] = {
            "tree": {"oid": "2" * 40},
            "parents": {"nodes": [{"oid": parent_head}, {"oid": old_head}]},
        }
        self.reviewed_merge_tree.return_value = "2" * 40

        def advance_live_base(method: str, path: str) -> None:
            if method == "PUT" and path == f"repos/{REPO}/pulls/20/merge":
                # Retargeting changes the live ref before GitHub's PR list catches up.
                self.api.live_bases[19] = new_base

        self.api.hook = advance_live_base
        before_merge = self.client.pulls()
        self.assertEqual(
            self.client.reviewed_children(before_merge[0], before_merge),
            {
                19: "queue/parent",
            },
        )
        ticks = 0

        def tick(_delay: float) -> None:
            nonlocal ticks
            ticks += 1
            if ticks == 1:
                child.update(
                    baseRefName="main", baseRefOid=new_base, mergeStateStatus="BEHIND"
                )
                self.api.previews[19]["parents"]["nodes"][0]["oid"] = new_base
            elif ticks == 2:
                child.update(headRefOid=new_head, mergeStateStatus="CLEAN")
                self.api.previews[19]["parents"]["nodes"][1]["oid"] = new_head
            elif ticks == 3:
                for check in self.api.checks:
                    check["head_sha"] = new_head
            else:
                self.fail("kept waiting after current checks passed")

        with (
            mock.patch.object(queue_sync, "GhClient", return_value=self.client),
            mock.patch.object(queue_sync.time, "sleep", side_effect=tick),
        ):
            result = CliRunner().invoke(
                app, ["queue", "sync", "--apply", "--wait-seconds", "20"]
            )
        self.assertEqual(result.exit_code, 0, result.output)
        self.assertEqual(ticks, 3)
        self.assertEqual(len(self.api.merges), 2)
        self.assertIn(f"sha={parent_head}", self.api.merges[0])
        self.assertIn(f"sha={new_head}", self.api.merges[1])
        self.assertEqual(self.push.call_count, 1)
        self.assertEqual(self.api.labels(8), {"queue"})

    def test_pending_child_does_not_block_an_independent_approved_pr(self) -> None:
        self.node.update(headRefName="queue/parent", isCrossRepository=False)
        head = self.node["headRefOid"]
        for draft in (True, False):
            with self.subTest(draft=draft):
                self.api.add(7, {"status:in-review"})
                self.api.pulls = [
                    self.node,
                    dict(
                        self.node,
                        number=21,
                        headRefName="queue/child",
                        baseRefName="queue/parent",
                        baseRefOid=head,
                        isDraft=draft,
                    ),
                    dict(
                        self.node,
                        number=22,
                        headRefName="queue/independent",
                        body="",
                        closingIssuesReferences={
                            "nodes": [],
                            "pageInfo": {"hasNextPage": False},
                        },
                    ),
                ]
                self.api.reviews[21] = [
                    dict(
                        self.review,
                        body=f"Verdict: Approve\nBase: queue/parent\nBase commit: {head}",
                    )
                ]
                self.api.reviews[22] = [self.review]
                self.api.merges.clear()

                with mock.patch.object(
                    queue_sync, "GhClient", return_value=self.client
                ):
                    result = CliRunner().invoke(app, ["queue", "sync", "--apply"])
                self.assertEqual(result.exit_code, 0, result.output)
                self.assertIn(f"repos/{REPO}/pulls/20/merge", self.api.merges[0])
                self.assertIn(f"repos/{REPO}/pulls/22/merge", self.api.merges[1])
                self.assertEqual(len(self.api.merges), 2)

    def test_requires_ready_main_pr_and_active_ci_protection(self) -> None:
        for key, values in {
            "isDraft": [True],
            "baseRefName": ["queue/base"],
            "mergeStateStatus": ["BLOCKED", "BEHIND", "UNSTABLE", "UNKNOWN"],
        }.items():
            original = self.node[key]
            for value in values:
                with self.subTest(value=value):
                    self.node[key] = value
                    self.assertFalse(self.eligible())
            self.node[key] = original
        self.api.protection["checks"] = []
        self.assertFalse(self.eligible())

    def test_requires_both_protected_checks_and_current_success(self) -> None:
        protection = self.api.protection["checks"]
        self.api.protection["checks"] = protection[1:]
        self.assertFalse(self.eligible())
        self.api.protection["checks"] = protection
        checks = self.api.checks.copy()
        self.api.checks = checks[1:]
        self.assertFalse(self.eligible())
        for overrides in (
            {"conclusion": "skipped"},
            {"conclusion": "neutral"},
            {"head_sha": "old"},
            {"app": {"id": 99}},
        ):
            with self.subTest(overrides=overrides):
                self.api.checks = [dict(checks[0], **overrides), checks[1]]
                self.assertFalse(self.eligible())

    def test_incomplete_closing_reference_connection_never_merges(self) -> None:
        self.node["closingIssuesReferences"] = {
            "nodes": [ref(7)],
            "pageInfo": {"hasNextPage": True},
        }
        self.assertFalse(self.eligible())
        self.assertEqual(self.api.merges, [])

    def test_mechanical_freeze_allows_only_its_pr_or_open_blocker_prs(self) -> None:
        self.api.add(15, {"status:in-progress", "mechanical"}, "Blocked by: #8")
        self.assertFalse(self.eligible())
        self.api.add(8, {"status:in-review"}, "Blocked by: #7")
        self.assertTrue(self.eligible())
        self.node["closingIssuesReferences"] = {
            "nodes": [ref(15)],
            "pageInfo": {"hasNextPage": False},
        }
        self.assertFalse(self.eligible())
        self.api.issues[8]["state"] = "closed"
        self.assertTrue(self.eligible())

    def test_an_active_claim_keeps_a_blocked_mechanical_issue_frozen(self) -> None:
        self.api.add(15, {"status:blocked", "mechanical"})
        self.api.comments[15] = [{"id": 1, "body": "Claim: queue/15-move /tmp/15"}]
        self.assertFalse(self.eligible())
        self.api.comments[15].append({"id": 2, "body": "Release: 1"})
        self.assertTrue(self.eligible())

    def test_apply_rechecks_the_head_and_the_latest_review(self) -> None:
        planned = self.client.pulls()[0]
        self.node["headRefOid"] = "c" * 40
        self.assertFalse(self.client.merge(planned))
        self.node["headRefOid"] = planned.head
        self.review["body"] = "Verdict: Changes Requested\nBase: main"
        self.assertFalse(self.client.merge(planned))
        self.assertEqual(self.api.merges, [])


class FakeClient:
    applied: list[Change] = []

    def __init__(self, repo: str) -> None:
        self.repo = repo

    def issues(self) -> list[Issue]:
        return [
            issue(1, set(), state="closed"),
            issue(2, {"status:blocked"}, "Blocked by: #1"),
        ]

    def pulls(self) -> list[Pull]:
        return []

    def issue_state(self, number: int) -> str | None:
        return None

    def apply(self, change: Change) -> bool:
        FakeClient.applied.append(change)
        return True


class CommandTests(unittest.TestCase):
    def setUp(self) -> None:
        FakeClient.applied = []
        patcher = mock.patch.object(queue_sync, "GhClient", FakeClient)
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_dry_run_prints_and_writes_nothing(self) -> None:
        result = CliRunner().invoke(app, ["queue", "sync"])
        self.assertEqual(result.exit_code, 0, result.output)
        self.assertIn("#2: +status:ready -status:blocked", result.output)
        self.assertIn("Dry run", result.output)
        self.assertEqual(FakeClient.applied, [])

    def test_apply_writes_the_changes(self) -> None:
        result = CliRunner().invoke(app, ["queue", "sync", "--apply"])
        self.assertEqual(result.exit_code, 0, result.output)
        self.assertEqual([c.number for c in FakeClient.applied], [2])

    def test_apply_reports_a_skipped_issue(self) -> None:
        with mock.patch.object(FakeClient, "apply", return_value=False):
            result = CliRunner().invoke(app, ["queue", "sync", "--apply"])
        self.assertIn("skipped #2", result.output)


if __name__ == "__main__":
    unittest.main()
