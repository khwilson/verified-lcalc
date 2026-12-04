"""Check the GitHub Actions reuse decision with real trees and fixture evidence."""

import hashlib
import io
import json
import subprocess
from dataclasses import replace
from pathlib import Path
from urllib.parse import parse_qs
from zipfile import ZipFile

import pytest

from verified_lmfdb.queue import ci_reuse as ci


class Evidence(ci.GitHub):
    def __init__(self, old: ci.Check, new: ci.Check) -> None:
        self.old = old
        self.new = new
        filename, self.job_name, self.steps = ci.WORKFLOWS[old.workflow]
        self.run = {
            "id": old.run_id,
            "run_attempt": old.attempt,
            "event": "pull_request",
            "status": "completed",
            "conclusion": "success",
            "head_sha": old.head,
            "head_commit": {"tree_id": old.inputs["head_tree"]},
            "path": f".github/workflows/{filename}",
            "repository": {"id": old.repository_id},
            "head_repository": {"id": old.repository_id},
            # GitHub associates the previous run with the current PR refs.
            "pull_requests": [
                {
                    "number": old.pull,
                    "head": {"repo": {"id": old.repository_id}, "sha": new.head},
                    "base": {"repo": {"id": old.repository_id}, "sha": new.base},
                }
            ],
        }
        self.receipt = old.receipt()
        self.digest_ok = True
        self.commits = {
            old.base: {
                "sha": old.base,
                "tree": {"sha": old.inputs["base_tree"]},
                "parents": [],
            },
            old.checkout: {
                "sha": old.checkout,
                "tree": {"sha": old.inputs["checkout_tree"]},
                "parents": [{"sha": old.base}, {"sha": old.head}],
            },
        }

    def archive(self) -> bytes:
        buf = io.BytesIO()
        with ZipFile(buf, "w") as zipped:
            zipped.writestr(ci.RECEIPT, json.dumps(self.receipt))
        return buf.getvalue()

    def json(self, path: str) -> dict:
        endpoint, _, query = path.partition("?")
        if endpoint.startswith("git/commits/"):
            return self.commits[endpoint.rsplit("/", 1)[-1]]
        if endpoint.startswith("actions/workflows/"):
            head = parse_qs(query)["head_sha"][0]
            return {"workflow_runs": [self.run] if head == self.old.head else []}
        if endpoint == f"actions/runs/{self.old.run_id}/artifacts":
            archive = self.archive()
            digest = hashlib.sha256(archive).hexdigest() if self.digest_ok else "bad"
            return {
                "artifacts": [
                    {
                        "id": 35,
                        "name": f"full-ci-{self.old.workflow}-{self.old.attempt}",
                        "size_in_bytes": len(archive),
                        "digest": f"sha256:{digest}",
                        "expired": False,
                    }
                ]
            }
        assert (
            endpoint
            == f"actions/runs/{self.old.run_id}/attempts/{self.old.attempt}/jobs"
        )
        return {
            "jobs": [
                {
                    "name": self.job_name,
                    "conclusion": "success",
                    "steps": [
                        {"name": name, "conclusion": "success"} for name in self.steps
                    ],
                }
            ]
        }

    def read(self, path: str, limit: int) -> bytes:
        assert path == "actions/artifacts/35/zip"
        archive = self.archive()
        assert len(archive) <= limit
        return archive


@pytest.fixture
def evidence(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Evidence:
    monkeypatch.chdir(tmp_path)

    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], text=True).strip()

    git("init", "-q")
    git("config", "user.email", "queue@example.test")
    git("config", "user.name", "Queue")
    (tmp_path / "base").write_text("base content")
    git("add", ".")
    git("commit", "-qm", "original base")
    base = git("rev-parse", "HEAD")
    base_tree = ci.tree(base)
    new_base = git("commit-tree", base_tree, "-p", base, "-m", "main advanced")
    (tmp_path / "feature").write_text("feature content")
    git("add", ".")
    git("commit", "-qm", "feature")
    head = git("rev-parse", "HEAD")
    head_tree = ci.tree(head)
    new_head = git(
        "commit-tree", head_tree, "-p", head, "-p", new_base, "-m", "refresh"
    )
    merge = git("commit-tree", head_tree, "-p", base, "-p", head, "-m", "original test")
    new_merge = git(
        "commit-tree", head_tree, "-p", new_base, "-p", new_head, "-m", "new test"
    )
    git("checkout", "-q", new_merge)

    inputs: dict[str, str | int] = {
        "base_tree": base_tree,
        "head_tree": head_tree,
        "checkout_tree": head_tree,
        "image_version": "ci-image",
        "python": "Python 3.15.2",
    }
    old = ci.Check("lean", "example/repo", 5, 3, head, base, merge, 16, 2, inputs)
    new = replace(old, head=new_head, base=new_base, checkout=new_merge, run_id=17)
    return Evidence(old, new)


def test_reuses_full_run_from_first_parent_on_same_pr(evidence: Evidence) -> None:
    assert evidence.new.prior_heads() == [evidence.new.head, evidence.old.head]
    assert ci.reusable_run(evidence, evidence.new) == evidence.old.run_id


@pytest.mark.parametrize(
    "changed", ["base_tree", "checkout_tree", "image_version", "python"]
)
def test_changed_ci_inputs_require_full_run(evidence: Evidence, changed: str) -> None:
    inputs = {**evidence.new.inputs, changed: "different"}
    assert ci.reusable_run(evidence, replace(evidence.new, inputs=inputs)) is None


def test_reuse_needs_authentic_full_job_and_exact_git_objects(
    evidence: Evidence,
) -> None:
    evidence.steps = {"Look for an equivalent successful full run"}
    assert ci.reusable_run(evidence, evidence.new) is None
    evidence.steps = ci.WORKFLOWS["lean"][2]
    evidence.digest_ok = False
    assert ci.reusable_run(evidence, evidence.new) is None
    evidence.digest_ok = True
    evidence.commits[evidence.old.checkout]["parents"] = [
        {"sha": evidence.old.head},
        {"sha": evidence.old.base},
    ]
    assert ci.reusable_run(evidence, evidence.new) is None


def test_cannot_use_another_pr_or_current_run(evidence: Evidence) -> None:
    assert ci.reusable_run(evidence, replace(evidence.new, pull=4)) is None
    assert (
        ci.reusable_run(evidence, replace(evidence.new, run_id=evidence.old.run_id))
        is None
    )


def test_probe_api_failure_preserves_normal_checks(
    evidence: Evidence, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def unreachable(_repository: str) -> ci.GitHub:
        raise TimeoutError

    monkeypatch.setattr(ci.Check, "from_environment", lambda _workflow: evidence.new)
    monkeypatch.setattr(ci, "GitHub", unreachable)
    github_output = tmp_path / "github-output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(github_output))
    ci.main("probe", evidence.new.workflow)
    assert not github_output.exists()


def test_snapshot_uses_the_synthetic_merge_and_ordinary_same_repo_event(
    evidence: Evidence, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    check = evidence.new
    event = {
        "repository": {"id": check.repository_id},
        "pull_request": {
            "number": check.pull,
            "base": {"repo": {"id": check.repository_id}, "sha": check.base},
            "head": {"repo": {"id": check.repository_id}, "sha": check.head},
        },
    }
    event_path = tmp_path / "event.json"
    event_path.write_text(json.dumps(event))
    for name, value in {
        "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_EVENT_PATH": str(event_path),
        "GITHUB_SHA": check.checkout,
        "GITHUB_REPOSITORY": check.repository,
        "GITHUB_RUN_ID": str(check.run_id),
        "GITHUB_RUN_ATTEMPT": str(check.attempt),
        "CACHE_BENCHMARK": "false",
        "ImageOS": "ubuntu24",
        "ImageVersion": "test-image",
        "RUNNER_ARCH": "X64",
    }.items():
        monkeypatch.setenv(name, value)
    actual_output = ci.output

    def output(*args: str) -> str:
        if args[0] == "git":
            return actual_output(*args)
        if args[:3] == ("uv", "python", "find"):
            return "/test/python"
        return "test-version"

    monkeypatch.setattr(ci, "output", output)
    snapshot = ci.Check.from_environment("lean")
    assert snapshot is not None
    assert snapshot.checkout == check.checkout
    for key in ("base_tree", "head_tree", "checkout_tree"):
        assert snapshot.inputs[key] == check.inputs[key]
    monkeypatch.setenv("CACHE_BENCHMARK", "true")
    assert ci.Check.from_environment("lean") is None
    monkeypatch.setenv("CACHE_BENCHMARK", "false")
    monkeypatch.setenv("GITHUB_SHA", check.head)
    assert ci.Check.from_environment("lean") is None
    monkeypatch.setenv("GITHUB_SHA", check.checkout)
    event["pull_request"]["head"]["repo"]["id"] = check.repository_id + 1
    event_path.write_text(json.dumps(event))
    assert ci.Check.from_environment("lean") is None
