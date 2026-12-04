"""Verify and record full PR checks for history-only GitHub Actions updates.

This hosted-runner bootstrap uses the standard library so the check can run
before project dependencies or Lean are installed.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import BadZipFile, ZipFile

WORKFLOWS = {
    "lean": (
        "lean.yml",
        "Lean certificates and lint",
        {
            "Check Mathlib style and Lean declaration docstrings",
            "Verify mathematical regressions",
            "Verify ten LMFDB curve certificates",
            "Stage project Lean artifacts",
        },
    ),
    "python": (
        "python-quality.yml",
        "python (3.15)",
        {
            "Install Python tooling",
            "Check Python tooling",
            "Test Python tooling",
            "Test Pages tooling",
        },
    ),
}
RECEIPT = "ci-receipt.json"
MAX_ARCHIVE = 65_536
OID = re.compile(r"[0-9a-f]{40}")
PARENTS_LIMIT = 5
RUNS_PER_HEAD = 5


def output(*args: str) -> str:
    return subprocess.check_output(args, text=True, timeout=15).strip()


def tree(commit: str) -> str:
    if not OID.fullmatch(commit):
        raise ValueError("expected a full Git commit ID")
    return output("git", "rev-parse", f"{commit}^{{tree}}")


@dataclass(frozen=True)
class Check:
    """The exact checkout and runner inputs for one required GitHub job."""

    workflow: str
    repository: str
    repository_id: int
    pull: int
    head: str
    base: str
    checkout: str
    run_id: int
    attempt: int
    inputs: dict[str, str | int]

    @classmethod
    def from_environment(cls, workflow: str) -> Check | None:
        """Read the runner inputs for an ordinary same-repository PR."""
        if os.environ["GITHUB_EVENT_NAME"] != "pull_request":
            return None
        if workflow == "lean" and os.environ["CACHE_BENCHMARK"] != "false":
            return None

        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        pull = event["pull_request"]
        repository_id = event["repository"]["id"]
        if any(
            (pull[side]["repo"] or {}).get("id") != repository_id
            for side in ("base", "head")
        ):
            return None

        base, head = pull["base"]["sha"], pull["head"]["sha"]
        checkout = os.environ["GITHUB_SHA"]
        actual = output("git", "rev-list", "--parents", "-n", "1", "HEAD").split()
        if actual != [checkout, base, head]:
            print("The tested checkout does not match the PR event's base and head.")
            return None

        inputs = {
            "schema": 1,
            "workflow": workflow,
            "repository": repository_id,
            "pull": pull["number"],
            "checkout_tree": tree(checkout),
            "head_tree": tree(head),
            "base_tree": tree(base),
            "image_os": os.environ["ImageOS"],
            "image_version": os.environ["ImageVersion"],
            "runner_arch": os.environ["RUNNER_ARCH"],
            "git": output("git", "--version"),
            "node": output("node", "--version"),
            "uv": output("uv", "--version"),
            "python": output(
                output("uv", "python", "find", "--no-project", "3.15"), "--version"
            ),
        }
        if not all(inputs.values()):
            return None
        return cls(
            workflow,
            os.environ["GITHUB_REPOSITORY"],
            repository_id,
            pull["number"],
            head,
            base,
            checkout,
            int(os.environ["GITHUB_RUN_ID"]),
            int(os.environ["GITHUB_RUN_ATTEMPT"]),
            inputs,
        )

    def receipt(self) -> dict:
        """Bind these inputs to one earlier workflow run attempt and PR head."""
        return {
            "head": self.head,
            "base": self.base,
            "checkout": self.checkout,
            "run_id": self.run_id,
            "attempt": self.attempt,
            "inputs": self.inputs,
        }

    def prior_heads(self) -> list[str]:
        """Only consider this head and its short, tree-identical first-parent prefix."""
        history = output(
            "git",
            "rev-list",
            "--first-parent",
            f"--max-count={PARENTS_LIMIT}",
            self.head,
        )
        heads = []
        for head in history.splitlines():
            if tree(head) != self.inputs["head_tree"]:
                break
            heads.append(head)
        return heads


class GitHub:
    """Read Actions metadata and artifacts using the job's read-only token."""

    def __init__(self, repository: str) -> None:
        self.root = f"{os.environ['GITHUB_API_URL']}/repos/{repository}"
        self.token = os.environ["GH_TOKEN"]
        self.deadline = time.monotonic() + 30

    def read(self, path: str, limit: int) -> bytes:
        """Read a bounded response without forwarding the token to blob storage."""
        request = Request(
            f"{self.root}/{path}",
            headers={"Accept": "application/vnd.github+json"},
        )
        request.add_unredirected_header("Authorization", f"Bearer {self.token}")
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("CI reuse lookup deadline exceeded")
        with urlopen(request, timeout=min(8, remaining)) as response:
            data = response.read(limit + 1)
        if len(data) > limit:
            raise ValueError("oversized GitHub response")
        return data

    def json(self, path: str) -> dict:
        """Read a GitHub REST result."""
        return json.loads(self.read(path, 1_048_576))


def artifact_name(workflow: str, attempt: int) -> str:
    """Use separate artifact names for each workflow run attempt."""
    return f"full-ci-{workflow}-{attempt}"


def matching_run(run: dict, check: Check, head: str, filename: str) -> bool:
    """Require GitHub to associate the full success with this repository and PR."""
    return (
        type(run.get("id")) is int
        and type(run.get("run_attempt")) is int
        and run["id"] != check.run_id
        and run.get("event") == "pull_request"
        and run.get("status") == "completed"
        and run.get("conclusion") == "success"
        and run.get("head_sha") == head
        and (run.get("head_commit") or {}).get("tree_id") == check.inputs["head_tree"]
        and run.get("path") == f".github/workflows/{filename}"
        and all(
            (run.get(repo_key) or {}).get("id") == check.repository_id
            for repo_key in ("repository", "head_repository")
        )
        and any(
            pr.get("number") == check.pull
            and all(
                pr[side]["repo"]["id"] == check.repository_id
                for side in ("base", "head")
            )
            for pr in run.get("pull_requests", [])
        )
    )


def read_receipt(api: GitHub, name: str, run: dict) -> dict | None:
    """Download the immutable receipt and verify the GitHub archive digest."""
    query = urlencode({"name": name, "per_page": 2})
    matches = api.json(f"actions/runs/{run['id']}/artifacts?{query}")["artifacts"]
    if len(matches) != 1:
        return None
    item = matches[0]
    if (
        item.get("name") != name
        or item.get("expired") is not False
        or type(item.get("id")) is not int
        or not 0 < item["size_in_bytes"] <= MAX_ARCHIVE
    ):
        return None
    archive = api.read(f"actions/artifacts/{item['id']}/zip", MAX_ARCHIVE)
    if item.get("digest") != f"sha256:{hashlib.sha256(archive).hexdigest()}":
        return None
    with ZipFile(io.BytesIO(archive)) as zipped:
        files = zipped.infolist()
        if len(files) != 1 or files[0].filename != RECEIPT or files[0].file_size > 4096:
            return None
        return json.loads(zipped.read(files[0]))


def matching_receipt(
    api: GitHub, receipt: dict, check: Check, head: str, run: dict
) -> bool:
    """Authenticate the recorded trees against the immutable Git objects."""
    if (
        receipt.get("head") != head
        or receipt.get("run_id") != run["id"]
        or receipt.get("attempt") != run["run_attempt"]
        or receipt.get("inputs") != check.inputs
    ):
        return False
    base, merge = receipt["base"], receipt["checkout"]
    if not (OID.fullmatch(base) and OID.fullmatch(merge)):
        return False
    checkout = api.json(f"git/commits/{merge}")
    if (
        checkout.get("sha") != merge
        or checkout["tree"]["sha"] != check.inputs["checkout_tree"]
        or [parent["sha"] for parent in checkout["parents"]] != [base, head]
    ):
        return False
    base_commit = api.json(f"git/commits/{base}")
    return (
        base_commit.get("sha") == base
        and base_commit["tree"]["sha"] == check.inputs["base_tree"]
    )


def reusable_run(api: GitHub, check: Check) -> int | None:
    """Find a prior exact full success. Fast jobs cannot issue another receipt."""
    filename, job_name, full_steps = WORKFLOWS[check.workflow]
    for head in check.prior_heads():
        query = urlencode(
            {
                "head_sha": head,
                "event": "pull_request",
                "status": "success",
                "per_page": RUNS_PER_HEAD,
            }
        )
        runs = api.json(f"actions/workflows/{filename}/runs?{query}")["workflow_runs"]
        for run in runs:
            if not matching_run(run, check, head, filename):
                continue
            run_id, attempt = run["id"], run["run_attempt"]
            receipt = read_receipt(api, artifact_name(check.workflow, attempt), run)
            if receipt is None or not matching_receipt(api, receipt, check, head, run):
                continue
            path = f"actions/runs/{run_id}/attempts/{attempt}/jobs"
            for job in api.json(path)["jobs"]:
                if job.get("name") != job_name or job.get("conclusion") != "success":
                    continue
                passed = {
                    step["name"]
                    for step in job["steps"]
                    if step.get("conclusion") == "success"
                }
                if full_steps <= passed:
                    return run_id
    return None


def main(mode: str, workflow: str) -> None:
    """Write the fast-path decision or prepare a receipt after the full checks."""
    if mode not in {"probe", "record"} or workflow not in WORKFLOWS:
        raise ValueError("expected probe or record and a required workflow")
    try:
        check = Check.from_environment(workflow)
        if check is None:
            return
        if mode == "record":
            receipt_path = Path(os.environ["RUNNER_TEMP"]) / RECEIPT
            receipt = check.receipt()
            receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
            result = f"receipt={receipt_path}"
        else:
            run_id = reusable_run(GitHub(check.repository), check)
            if run_id is None:
                return
            print(f"Reusing full required checks from GitHub Actions run {run_id}.")
            result = "reused=true"
        with Path(os.environ["GITHUB_OUTPUT"]).open("a", encoding="utf-8") as stream:
            print(result, file=stream)
    except (
        OSError,
        KeyError,
        TypeError,
        ValueError,
        BadZipFile,
        subprocess.SubprocessError,
    ):
        print("Full CI reuse evidence was unavailable.")


if __name__ == "__main__":
    main(*sys.argv[1:])
