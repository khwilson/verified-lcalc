"""`verified-lmfdb agent`: the claim protocol, refusals, dry runs, time limit and logs.

The end-to-end tests run the command line in subprocesses from a scratch Git
checkout, with the `fake` harness and a stand-in `gh` first on `PATH`. The stand-in
serves issues, comments, pull requests and rubrics from a JSON state file, applies
the writes to it, and logs every call, so nothing reaches GitHub.
"""

from __future__ import annotations

import json
import os
import shlex
import subprocess
import sys
import time
from pathlib import Path

import pytest

from verified_lmfdb.agent import github, harness
from verified_lmfdb.agent.github import Comment, active_claim, branch_of
from verified_lmfdb.agent.harness import BypassRefused, Invocation, Role, build
from verified_lmfdb.paths import MARKERS

REPO = "owner/repo"

# A stand-in for `gh api`. FAKE_GH_STATE holds the repository; FAKE_GH_LOG gets one
# JSON line per call. A `race` entry is posted just before the next comment, as if
# another agent had claimed first.
FAKE_GH = f"""#!{sys.executable}
import base64, json, os, sys
from urllib.parse import unquote
state_path = os.environ["FAKE_GH_STATE"]
state = json.load(open(state_path))
args = sys.argv[1:]
with open(os.environ["FAKE_GH_LOG"], "a") as log:
    log.write(json.dumps(args) + "\\n")
assert args[0] == "api", args
args = args[1:]
method, fields, headers, path, slurp = "GET", {{}}, [], None, False
i = 0
while i < len(args):
    a = args[i]
    if a == "-X": method = args[i + 1]; i += 2; continue
    if a == "-f": k, v = args[i + 1].split("=", 1); fields[k] = v; i += 2; continue
    if a == "-H": headers.append(args[i + 1]); i += 2; continue
    if a == "--paginate": i += 1; continue
    if a == "--slurp": slurp = True; i += 1; continue
    path = a; i += 1
path = path.split("?")[0]
parts = path.split("/")
def save():
    json.dump(state, open(state_path, "w"))
def out(value):
    print(json.dumps([value] if slurp else value))
def issue(n):
    item = state["issues"].get(str(n))
    if item is None:
        print("HTTP 404", file=sys.stderr); sys.exit(1)
    return item
repo = parts[1] + "/" + parts[2]
rest = parts[3:]
if repo == "TauCetiProject/TauCetiReview":
    name = "/".join(rest[1:])
    if name == "rubrics":
        out([{{"name": n, "type": "file"}} for n in state["rubrics"]]
            + [{{"name": "references", "type": "dir"}}])
    else:
        text = state["rubrics"][name.split("/")[-1]]
        out({{"content": base64.b64encode(text.encode()).decode()}})
elif rest[0] == "issues" and rest[1] == "comments" and method == "DELETE":
    cid = int(rest[2])
    for item in state["issues"].values():
        item["comments"] = [c for c in item["comments"] if c["id"] != cid]
    save()
elif rest[0] == "issues" and len(rest) == 2:
    item = issue(rest[1])
    out({{k: v for k, v in item.items() if k != "comments"}})
elif rest[0] == "issues" and rest[2] == "comments" and method == "POST":
    item = issue(rest[1])
    for body in state.pop("race", []):
        state["next_id"] += 1
        item["comments"].append({{"id": state["next_id"], "body": body}})
    state["next_id"] += 1
    comment = {{"id": state["next_id"], "body": fields["body"]}}
    item["comments"].append(comment)
    save()
    out(comment)
elif rest[0] == "issues" and rest[2] == "comments":
    out(issue(rest[1])["comments"])
elif rest[0] == "issues" and rest[2] == "labels" and method == "POST":
    item = issue(rest[1])
    item["labels"].append({{"name": fields["labels[]"]}})
    save(); out([])
elif rest[0] == "issues" and rest[2] == "labels" and method == "DELETE":
    item = issue(rest[1])
    name = unquote(rest[3])
    item["labels"] = [l for l in item["labels"] if l["name"] != name]
    save(); out([])
elif rest[0] == "pulls" and len(rest) == 2:
    pull = state["pulls"][rest[1]]
    if any("diff" in h for h in headers):
        print(pull["diff"], end="")
    else:
        out({{k: v for k, v in pull.items() if k not in ("diff", "reviews")}})
elif rest[0] == "pulls" and rest[2] == "reviews":
    out(state["pulls"][rest[1]]["reviews"])
else:
    print("unexpected call " + " ".join(sys.argv), file=sys.stderr); sys.exit(1)
"""


def issue_data(number: int, body: str, state: str = "open", labels: tuple = ()) -> dict:
    return {
        "number": number,
        "title": f"Issue {number}",
        "state": state,
        "labels": [{"name": name} for name in ("queue", *labels)],
        "body": body,
        "comments": [],
    }


BODY = "Do the thing.\n\nBranch: queue/7-the-thing\n\nDone when: done.\n"


class Sandbox:
    """A scratch checkout, a stand-in `gh`, and a way to run `verified-lmfdb`."""

    def __init__(self, tmp_path: Path) -> None:
        self.tmp = tmp_path
        self.root = tmp_path / "checkout"
        self.root.mkdir()
        for marker in MARKERS:
            (self.root / marker).write_text("")
        (self.root / "AGENTS.md").write_text("rules\n")
        self.git("init", "-q", "-b", "main")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "start")
        self.head = self.git("rev-parse", "HEAD").strip()
        bin_dir = tmp_path / "bin"
        bin_dir.mkdir()
        (bin_dir / "gh").write_text(FAKE_GH)
        (bin_dir / "gh").chmod(0o755)
        self.state_path = tmp_path / "gh-state.json"
        self.log_path = tmp_path / "gh-log.jsonl"
        self.state: dict = {
            "issues": {
                "7": issue_data(7, BODY, labels=("status:ready",)),
                "5": issue_data(5, "", state="closed"),
            },
            "pulls": {},
            "rubrics": {
                "_common.md": "COMMON PROTOCOL",
                "correctness.md": "CORRECTNESS RUBRIC",
                "README.md": "not a rubric",
            },
            "next_id": 1000,
        }
        self.save()
        self.environment = {
            key: value
            for key, value in os.environ.items()
            if not key.startswith("VERIFIED_LMFDB_")
        }
        self.environment |= {
            "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            "FAKE_GH_STATE": str(self.state_path),
            "FAKE_GH_LOG": str(self.log_path),
            "GIT_AUTHOR_NAME": "t",
            "GIT_AUTHOR_EMAIL": "t@example.com",
            "GIT_COMMITTER_NAME": "t",
            "GIT_COMMITTER_EMAIL": "t@example.com",
            "CI": "1",
        }

    def git(self, *args: str) -> str:
        return subprocess.run(
            ["git", "-C", str(self.root), *args],
            capture_output=True,
            text=True,
            check=True,
            env={
                **os.environ,
                "GIT_AUTHOR_NAME": "t",
                "GIT_AUTHOR_EMAIL": "t@example.com",
                "GIT_COMMITTER_NAME": "t",
                "GIT_COMMITTER_EMAIL": "t@example.com",
            },
        ).stdout

    def save(self) -> None:
        self.state_path.write_text(json.dumps(self.state))

    def load(self) -> dict:
        return json.loads(self.state_path.read_text())

    def calls(self) -> list[list[str]]:
        if not self.log_path.exists():
            return []
        return [json.loads(line) for line in self.log_path.read_text().splitlines()]

    def writes(self) -> list[list[str]]:
        return [call for call in self.calls() if "-X" in call]

    def run(
        self, *args: str, environment: dict[str, str] | None = None
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-m", "verified_lmfdb", "agent", *args, "--repo", REPO],
            cwd=self.root,
            env=self.environment | (environment or {}),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )

    def runs(self) -> list[Path]:
        directory = self.root / ".agent-runs"
        if not directory.exists():
            return []
        return sorted(p for p in directory.iterdir() if p.name != "reviews")

    def worktree(self, branch: str = "queue/7-the-thing") -> Path:
        return self.root.parent / "checkout-worktrees" / branch.replace("/", "-")


@pytest.fixture
def box(tmp_path: Path) -> Sandbox:
    return Sandbox(tmp_path)


# The claim protocol.


def test_replay_takes_the_first_claim_and_ignores_later_ones() -> None:
    comments = [
        Comment(3, "Claim: queue/1-b /b"),
        Comment(2, "Claim: queue/1-a /a"),
        Comment(4, "Some note"),
    ]
    assert active_claim(comments) == 2


def test_release_ends_only_the_claim_it_names() -> None:
    comments = [
        Comment(1, "Claim: queue/1-a /a"),
        Comment(2, "Release: 99"),
        Comment(3, "Claim: queue/1-b /b"),
        Comment(4, "Release: 1"),
        Comment(5, "Claim: queue/1-c /c\nwith a note"),
    ]
    assert active_claim(comments) == 5


def test_a_claim_needs_branch_and_checkout_on_its_first_line() -> None:
    assert active_claim([Comment(1, "Claim: queue/1-a"), Comment(2, "x")]) is None
    assert active_claim([Comment(1, "Note\nClaim: queue/1-a /a")]) is None


def test_branch_line_and_fallback() -> None:
    assert branch_of(7, "Branch: `queue/7-x-y`\n") == "queue/7-x-y"
    assert branch_of(7, "Work on queue/7-x-y please.") == "queue/7-x-y"
    assert branch_of(7, "See queue/8-other.") is None


# Command lines, checked against `claude --help` 2.1.335 and `codex exec --help`
# 0.172.0.


def invocation(
    tmp_path: Path, role: Role = "worker", model: str | None = None
) -> Invocation:
    return Invocation(
        role=role,
        number=12,
        workdir=tmp_path / "wt",
        prompt_file=tmp_path / "run" / "brief.md",
        run_dir=tmp_path / "run",
        writable=(tmp_path / "git",),
        model=model,
    )


def test_claude_worker_command(tmp_path: Path) -> None:
    command = build(harness.Claude(), invocation(tmp_path, model="opus"))
    argv = command.argv
    assert argv[:9] == [
        "claude",
        "-p",
        "--permission-mode",
        "dontAsk",
        "--permission-prompts",
        "none",
        "--output-format",
        "stream-json",
        "--verbose",
    ]
    assert argv[9:11] == ["--model", "opus"]
    allow = argv[argv.index("--allowedTools") + 1 : argv.index("--disallowedTools")]
    deny = argv[argv.index("--disallowedTools") + 1 :]
    assert "Bash(uv run --locked *)" in allow and "Edit" in allow
    for rule in ("Bash(gh pr merge *)", "Bash(* --admin*)", "Bash(lake *)"):
        assert rule in deny
    assert "Bash(gh pr review *)" in deny
    assert command.cwd == tmp_path / "wt"
    assert command.stdin == tmp_path / "run" / "brief.md"


def test_claude_reviewer_may_only_post_a_comment_review(tmp_path: Path) -> None:
    argv = build(harness.Claude(), invocation(tmp_path, role="reviewer")).argv
    allow = argv[argv.index("--allowedTools") + 1 : argv.index("--disallowedTools")]
    deny = argv[argv.index("--disallowedTools") + 1 :]
    assert "Bash(gh pr review 12 --comment *)" in allow
    assert "Edit" not in allow and "Edit" in deny
    assert not any(rule.startswith("Bash(uv") for rule in allow)
    assert "Bash(gh pr review * --approve*)" in deny
    assert "Bash(git push *)" in deny


def test_codex_command(tmp_path: Path) -> None:
    command = build(harness.Codex(), invocation(tmp_path, model="gpt-x"))
    assert command.argv == [
        "codex",
        "exec",
        "--sandbox",
        "workspace-write",
        "-c",
        "sandbox_workspace_write.network_access=true",
        "--cd",
        str(tmp_path / "wt"),
        "--add-dir",
        str(tmp_path / "git"),
        "--model",
        "gpt-x",
        "--json",
        "--output-last-message",
        str(tmp_path / "run" / "last-message.md"),
        "-",
    ]
    assert command.stdin == tmp_path / "run" / "brief.md"


def test_command_template(tmp_path: Path) -> None:
    template = harness.Template("tool --cd {workdir} --brief={prompt_file} #{number}")
    argv = build(template, invocation(tmp_path)).argv
    assert argv == [
        "tool",
        "--cd",
        str(tmp_path / "wt"),
        f"--brief={tmp_path / 'run' / 'brief.md'}",
        "#12",
    ]
    with pytest.raises(ValueError, match="placeholders"):
        build(harness.Template("tool {nope}"), invocation(tmp_path))


@pytest.mark.parametrize("name", ["claude", "codex", "fake"])
@pytest.mark.parametrize("role", ["worker", "reviewer"])
def test_no_adapter_produces_a_bypass_flag(
    tmp_path: Path, name: str, role: Role
) -> None:
    for model in (None, "m"):
        argv = build(harness.harness(name), invocation(tmp_path, role, model)).argv
        joined = " ".join(argv)
        assert "dangerously" not in joined.lower()
        assert not any(flag in joined for flag in harness.BYPASS_FLAGS)


@pytest.mark.parametrize(
    "template",
    [
        "claude -p --dangerously-skip-permissions",
        "claude -p --allow-dangerously-skip-permissions",
        "claude -p --permission-mode bypassPermissions",
        "claude -p --permission-mode=bypassPermissions",
        "codex exec --dangerously-bypass-approvals-and-sandbox",
        "codex exec -s danger-full-access",
        "codex exec -c sandbox_mode=danger-full-access",
        "codex --yolo exec",
    ],
)
def test_a_template_with_a_bypass_flag_is_refused(
    tmp_path: Path, template: str
) -> None:
    with pytest.raises(BypassRefused):
        build(harness.Template(template), invocation(tmp_path))


def test_the_command_harness_refuses_a_bypass_flag_on_the_command_line(
    box: Sandbox,
) -> None:
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "command",
        "--command-template",
        "claude -p --dangerously-skip-permissions",
        "--dry-run",
    )
    assert result.returncode == 2
    assert "never turns off" in result.stderr


# Worker runs.


def test_worker_dry_run_prints_everything_and_writes_nothing(box: Sandbox) -> None:
    result = box.run("worker", "--issue", "7", "--harness", "claude", "--dry-run")
    assert result.returncode == 0, result.stderr
    out = result.stdout
    path = box.worktree()
    assert f"Worktree: {path} (would be created with a new branch" in out
    assert f"Claim comment: Claim: queue/7-the-thing {path}" in out
    assert "claude -p --permission-mode dontAsk" in out
    assert "Do the thing." in out
    assert "verified-lmfdb lean lock -- lake" in out
    assert "Never merge" in out
    assert box.writes() == []
    assert not path.exists()
    assert box.runs() == []
    assert "queue/7-the-thing" not in box.git("branch")


def test_worker_claims_creates_the_worktree_and_runs(box: Sandbox) -> None:
    result = box.run("worker", "--issue", "7", "--harness", "fake", "--base", "main")
    assert result.returncode == 0, result.stderr
    state = box.load()["issues"]["7"]
    claim = state["comments"][-1]
    assert claim["body"] == f"Claim: queue/7-the-thing {box.worktree()}"
    labels = {label["name"] for label in state["labels"]}
    assert "status:in-progress" in labels and "status:ready" not in labels
    assert box.git("-C", str(box.worktree()), "branch", "--show-current").strip() == (
        "queue/7-the-thing"
    )
    (run,) = box.runs()
    stdout = (run / "stdout.log").read_text()
    assert f"cwd: {box.worktree().resolve()}" in stdout or (
        f"cwd: {box.worktree()}" in stdout
    )
    assert "Do the thing." in stdout
    assert f"active claim on #7: comment {claim['id']}" in stdout
    # The lock and the CPU cap apply inside the harness even though CI was set.
    assert "LEAN_NUM_THREADS: 2" in stdout and "CI: None" in stdout
    assert (run / "stderr.log").read_text() == "fake agent stderr\n"
    assert (run / "brief.md").read_text().endswith(BODY)
    command = json.loads((run / "command.json").read_text())
    assert command["env_set"]["LEAN_NUM_THREADS"] == "2"
    record = json.loads((run / "result.json").read_text())
    assert record["exit_code"] == 0 and record["claim_comment"] == claim["id"]
    assert not record["timed_out"]
    # Nothing but the claim and the status label was written.
    for call in box.writes():
        assert "comments" in " ".join(call) or "labels" in " ".join(call)


def test_a_lost_claim_withdraws(box: Sandbox) -> None:
    box.state["race"] = ["Claim: queue/7-other /elsewhere"]
    box.save()
    result = box.run("worker", "--issue", "7", "--harness", "fake", "--base", "main")
    assert result.returncode == 4, result.stderr
    assert "Lost the claim on #7: comment 1001" in result.stderr
    comments = box.load()["issues"]["7"]["comments"]
    assert [c["body"] for c in comments] == ["Claim: queue/7-other /elsewhere"]
    assert any(call[1:3] == ["-X", "DELETE"] for call in box.calls())
    assert not box.worktree().exists()
    assert box.runs() == []
    labels = {label["name"] for label in box.load()["issues"]["7"]["labels"]}
    assert "status:in-progress" not in labels


def test_an_issue_with_an_active_claim_is_left_alone(box: Sandbox) -> None:
    box.state["issues"]["7"]["comments"] = [{"id": 10, "body": "Claim: queue/7-a /a"}]
    box.save()
    for extra in ((), ("--dry-run",)):
        result = box.run("worker", "--issue", "7", "--harness", "fake", *extra)
        assert result.returncode == 4
        assert "already claimed by comment 10" in result.stderr
    assert box.writes() == []


def test_resume_claim_continues_under_the_active_claim(box: Sandbox) -> None:
    claim = f"Claim: queue/7-the-thing {box.worktree()}"
    box.state["issues"]["7"]["comments"] = [{"id": 10, "body": claim}]
    box.save()
    wrong = box.run(
        "worker", "--issue", "7", "--harness", "fake", "--resume-claim", "11"
    )
    assert wrong.returncode == 4
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        "--resume-claim",
        "10",
    )
    assert result.returncode == 0, result.stderr
    assert box.load()["issues"]["7"]["comments"] == [{"id": 10, "body": claim}]
    (run,) = box.runs()
    assert "active claim on #7: comment 10" in (run / "stdout.log").read_text()


def test_a_released_claim_lets_a_new_claim_win(box: Sandbox) -> None:
    box.state["issues"]["7"]["comments"] = [
        {"id": 10, "body": "Claim: queue/7-old /old"},
        {"id": 11, "body": "Release: 10"},
    ]
    box.save()
    result = box.run("worker", "--issue", "7", "--harness", "fake", "--base", "main")
    assert result.returncode == 0, result.stderr


@pytest.mark.parametrize(
    ("change", "reason"),
    [
        ({"state": "closed"}, "#7 is closed"),
        ({"body": BODY + "Blocked by: #8\n"}, "blocked by open #8"),
        ({"labels": [{"name": "needs-decision"}]}, "labelled needs-decision"),
        ({"labels": [{"name": "user-action"}]}, "labelled user-action"),
    ],
)
def test_refusals(box: Sandbox, change: dict, reason: str) -> None:
    box.state["issues"]["7"] |= change
    box.state["issues"]["8"] = issue_data(8, "")
    box.save()
    result = box.run("worker", "--issue", "7", "--harness", "fake", "--base", "main")
    assert result.returncode == 3
    assert reason in result.stderr and "--force" in result.stderr
    assert box.writes() == []
    forced = box.run(
        "worker", "--issue", "7", "--harness", "fake", "--dry-run", "--force"
    )
    assert forced.returncode == 0, forced.stderr
    assert f"Forced past: {reason}" in forced.stdout or reason in forced.stdout


def test_a_closed_blocker_does_not_block(box: Sandbox) -> None:
    box.state["issues"]["7"]["body"] = BODY + "Blocked by: #5\n"
    box.save()
    result = box.run("worker", "--issue", "7", "--harness", "fake", "--dry-run")
    assert result.returncode == 0, result.stderr


def test_an_issue_without_a_branch_is_an_error(box: Sandbox) -> None:
    box.state["issues"]["7"]["body"] = "No branch here."
    box.save()
    result = box.run("worker", "--issue", "7", "--harness", "fake", "--dry-run")
    assert result.returncode == 2
    assert "names no branch" in result.stderr and "--branch" in result.stderr
    ok = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--dry-run",
        "--branch",
        "queue/7-given",
    )
    assert ok.returncode == 0 and "queue/7-given" in ok.stdout


def test_the_time_limit_kills_the_harness(box: Sandbox) -> None:
    start = time.monotonic()
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        "--timeout",
        "1",
        environment={"VERIFIED_LMFDB_FAKE_AGENT_SECONDS": "60"},
    )
    assert result.returncode == 124, result.stderr
    assert time.monotonic() - start < 30
    assert "time limit" in result.stderr
    (run,) = box.runs()
    record = json.loads((run / "result.json").read_text())
    assert record["timed_out"] and record["exit_code"] == 124
    assert "fake agent for #7" in (run / "stdout.log").read_text()


def test_a_failing_harness_exits_with_1(box: Sandbox) -> None:
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        environment={"VERIFIED_LMFDB_FAKE_AGENT_EXIT": "9"},
    )
    assert result.returncode == 1
    assert "exited with 9" in result.stderr
    (run,) = box.runs()
    assert json.loads((run / "result.json").read_text())["harness_exit_code"] == 9


def test_a_missing_harness_exits_with_127_before_claiming(box: Sandbox) -> None:
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "command",
        "--command-template",
        "no-such-harness-anywhere {workdir}",
        "--base",
        "main",
    )
    assert result.returncode == 127
    assert box.writes() == []


# Reviewer runs.


def add_pull(box: Sandbox, reviews: list | None = None, state: str = "open") -> None:
    box.state["pulls"]["9"] = {
        "number": 9,
        "title": "A change",
        "state": state,
        "merged": False,
        "head": {"sha": box.head, "ref": "queue/7-the-thing"},
        "base": {"ref": "main"},
        "body": "Closes #7.",
        "diff": "diff --git a/x b/x\n+added line\n",
        "reviews": reviews or [],
    }
    box.save()


def test_review_dry_run(box: Sandbox) -> None:
    add_pull(box)
    result = box.run("review", "--pr", "9", "--harness", "codex", "--dry-run")
    assert result.returncode == 0, result.stderr
    out = result.stdout
    assert "codex exec --sandbox workspace-write" in out
    assert "+added line" in out
    assert "COMMON PROTOCOL" in out and "CORRECTNESS RUBRIC" in out
    assert out.index("COMMON PROTOCOL") < out.index("CORRECTNESS RUBRIC")
    assert "not a rubric" not in out
    assert "gh pr review 9 --comment --body-file" in out
    assert github.REVIEW_MARKER.format(head=box.head) in out
    assert "Never approve" in out
    assert box.writes() == []
    assert box.runs() == []


def test_review_runs_once_per_head(box: Sandbox) -> None:
    add_pull(box)
    result = box.run("review", "--pr", "9", "--harness", "fake")
    assert result.returncode == 0, result.stderr
    (run,) = box.runs()
    stdout = (run / "stdout.log").read_text()
    assert "+added line" in stdout and "CORRECTNESS RUBRIC" in stdout
    assert box.writes() == []
    worktree = box.root.parent / "checkout-worktrees" / f"review-9-{box.head[:12]}"
    assert box.git("-C", str(worktree), "rev-parse", "HEAD").strip() == box.head
    again = box.run("review", "--pr", "9", "--harness", "fake")
    assert again.returncode == 3
    assert "already ran" in again.stderr


def test_a_head_with_an_agent_review_on_github_is_refused(box: Sandbox) -> None:
    marker = github.REVIEW_MARKER.format(head=box.head)
    add_pull(box, reviews=[{"commit_id": box.head, "body": marker + "\nFine."}])
    result = box.run("review", "--pr", "9", "--harness", "fake", "--dry-run")
    assert result.returncode == 3
    assert "already has an agent review" in result.stderr


def test_a_closed_pull_request_is_refused(box: Sandbox) -> None:
    add_pull(box, state="closed")
    result = box.run("review", "--pr", "9", "--harness", "fake", "--dry-run")
    assert result.returncode == 3


def test_the_runner_never_calls_merge_or_admin(box: Sandbox) -> None:
    add_pull(box)
    box.run("worker", "--issue", "7", "--harness", "fake", "--base", "main")
    box.run("review", "--pr", "9", "--harness", "fake")
    for call in box.calls():
        joined = shlex.join(call)
        assert "merge" not in joined and "--admin" not in joined
        assert "/reviews" not in joined or "-X" not in call
