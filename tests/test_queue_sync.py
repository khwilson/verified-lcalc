"""Tests for the work-queue label sync."""

import sys
import unittest
from pathlib import Path
from unittest import mock

from typer.testing import CliRunner

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import queue_sync  # noqa: E402
from scripts.queue_sync import (  # noqa: E402
    Change,
    Issue,
    Pull,
    blockers,
    closing_targets,
    plan_changes,
)


def issue(number: int, labels: set[str], body: str = "", state: str = "open") -> Issue:
    return Issue(number, state, frozenset({"queue", *labels}), body)


def by_number(changes: list[Change]) -> dict[int, Change]:
    return {change.number: change for change in changes}


class ParsingTests(unittest.TestCase):
    def test_blockers_reads_every_reference_on_the_line(self) -> None:
        body = "Scope.\n\nBlocked by: #12, #13\n\nWorking rules: see #99."
        self.assertEqual(blockers(body), [12, 13])

    def test_blockers_ignores_references_elsewhere(self) -> None:
        self.assertEqual(blockers("See #5 and Closes #6."), [])

    def test_closing_keywords(self) -> None:
        body = "Closes #1. fixes #2, Resolved #3 but not #4 or 'disclose #5'."
        self.assertEqual(closing_targets(body), {1, 2, 3})


class PlanTests(unittest.TestCase):
    def test_blocker_closed_makes_ready(self) -> None:
        issues = [
            issue(1, set(), state="closed"),
            issue(2, {"status:blocked"}, "Blocked by: #1"),
        ]
        plan = plan_changes(issues, [])
        change = by_number(plan.changes)[2]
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

    def test_in_progress_is_kept_while_a_blocker_is_open(self) -> None:
        issues = [
            issue(1, {"status:ready"}),
            issue(2, {"status:in-progress"}, "Blocked by: #1"),
        ]
        self.assertEqual(plan_changes(issues, []).changes, [])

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

    def test_closing_keyword_on_a_stacked_pr_warns(self) -> None:
        issues = [issue(8, {"status:in-progress"})]
        plan = plan_changes(issues, [Pull(21, "queue/other", "Closes #8")])
        self.assertTrue(any("targets queue/other" in w for w in plan.warnings))

    def test_in_review_without_a_pr_warns_but_keeps_the_label(self) -> None:
        plan = plan_changes([issue(9, {"status:in-review"})], [])
        self.assertEqual(plan.changes, [])
        self.assertTrue(any("no open PR" in w for w in plan.warnings))

    def test_blocker_that_is_not_a_queue_issue_is_treated_as_open(self) -> None:
        plan = plan_changes([issue(10, {"status:ready"}, "Blocked by: #999")], [])
        self.assertEqual(by_number(plan.changes)[10].add, ("status:blocked",))
        self.assertTrue(any("not queue issues" in w for w in plan.warnings))

    def test_a_correct_queue_has_no_changes(self) -> None:
        issues = [
            issue(1, {"status:ready"}),
            issue(2, {"status:blocked"}, "Blocked by: #1"),
        ]
        self.assertEqual(plan_changes(issues, []).changes, [])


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

    def apply(self, change: Change) -> None:
        FakeClient.applied.append(change)


class CommandTests(unittest.TestCase):
    def setUp(self) -> None:
        FakeClient.applied = []
        patcher = mock.patch.object(queue_sync, "GhClient", FakeClient)
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_dry_run_prints_and_writes_nothing(self) -> None:
        result = CliRunner().invoke(queue_sync.app, [])
        self.assertEqual(result.exit_code, 0, result.output)
        self.assertIn("#2: +status:ready -status:blocked", result.output)
        self.assertIn("Dry run", result.output)
        self.assertEqual(FakeClient.applied, [])

    def test_apply_writes_the_changes(self) -> None:
        result = CliRunner().invoke(queue_sync.app, ["--apply"])
        self.assertEqual(result.exit_code, 0, result.output)
        self.assertEqual([c.number for c in FakeClient.applied], [2])


if __name__ == "__main__":
    unittest.main()
