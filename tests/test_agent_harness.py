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
import typer

from verified_lmfdb.agent import github, harness
from verified_lmfdb.agent.github import Comment, active_claim, branch_of
from verified_lmfdb.agent.harness import BypassRefused, Invocation, Role, build
from verified_lmfdb.paths import MARKERS

REPO = "owner/repo"

# A stand-in for `gh api`. FAKE_GH_STATE holds the repository; FAKE_GH_LOG gets one
# JSON line per call, FAKE_GH_ENV_LOG the credentials the caller could see. Like the
# real `gh`, it refuses to run unless GH_TOKEN, GITHUB_TOKEN or a `hosts.yml` in
# GH_CONFIG_DIR authenticates it. `race` maps an issue to comments posted just before
# the next comment on it, as if another agent had claimed first. `pr_files` maps a
# branch to the files of its PR, and `fail_files` makes that many file listings fail.
# `push_after_diff` maps a PR to a head that replaces its head once its diff is read.
FAKE_GH = f"""#!{sys.executable}
import base64, json, os, sys
from urllib.parse import parse_qs, unquote
state_path = os.environ["FAKE_GH_STATE"]
state = json.load(open(state_path))
args = sys.argv[1:]
config = os.environ.get("GH_CONFIG_DIR", "")
token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
authenticated = bool(token) or os.path.exists(os.path.join(config, "hosts.yml"))
with open(os.environ["FAKE_GH_LOG"], "a") as log:
    log.write(json.dumps(args) + "\\n")
with open(os.environ["FAKE_GH_ENV_LOG"], "a") as log:
    log.write(json.dumps({{
        "args": args, "GH_TOKEN": os.environ.get("GH_TOKEN"),
        "GITHUB_TOKEN": os.environ.get("GITHUB_TOKEN"), "GH_CONFIG_DIR": config,
        "authenticated": authenticated,
    }}) + "\\n")
if not authenticated:
    print("To get started with GitHub CLI, please run:  gh auth login", file=sys.stderr)
    sys.exit(4)
assert args[0] == "api", args
args = args[1:]
method, fields, headers, path, slurp = "GET", {{}}, [], None, False
i = 0
while i < len(args):
    a = args[i]
    if a == "-X": method = args[i + 1]; i += 2; continue
    if a in ("-f", "-F"):
        k, v = args[i + 1].split("=", 1)
        if a == "-F" and v.startswith("@"):
            v = open(v[1:]).read()
        fields[k] = v; i += 2; continue
    if a == "-H": headers.append(args[i + 1]); i += 2; continue
    if a == "--paginate": i += 1; continue
    if a == "--slurp": slurp = True; i += 1; continue
    path = a; i += 1
path, _, query = path.partition("?")
query = {{k: v[0] for k, v in parse_qs(query).items()}}
parts = path.split("/")
def save():
    json.dump(state, open(state_path, "w"))
def out(value):
    print(json.dumps([value] if slurp else value))
def fail(message):
    print(message, file=sys.stderr); sys.exit(1)
def issue(n):
    item = state["issues"].get(str(n))
    if item is None:
        fail("HTTP 404")
    return item
def public(pull):
    return {{k: v for k, v in pull.items() if k not in ("diff", "reviews", "files")}}
if path == "user":
    out({{"id": 502, "login": "me"}})
    sys.exit(0)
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
elif rest[0] == "issues" and rest[1:2] == ["comments"] and method == "DELETE":
    cid = int(rest[2])
    for item in state["issues"].values():
        item["comments"] = [c for c in item["comments"] if c["id"] != cid]
    save()
elif rest[0] == "issues" and len(rest) == 1:
    out([
        {{k: v for k, v in item.items() if k != "comments"}}
        for item in state["issues"].values()
        if item["state"] == "open"
        and query["labels"] in [l["name"] for l in item["labels"]]
    ])
elif rest[0] == "issues" and len(rest) == 2:
    item = issue(rest[1])
    out({{k: v for k, v in item.items() if k != "comments"}})
elif rest[0] == "issues" and rest[2] == "comments" and method == "POST":
    item = issue(rest[1])
    for body in state.get("race", {{}}).pop(rest[1], []):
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
elif rest[0] == "compare":
    base, head = rest[1].split("...")
    pulls = [p for p in state["pulls"].values() if p["head"]["sha"] == head]
    if not pulls:
        fail("HTTP 404 no such commit pair")
    pull = pulls[0]
    print(pull["diff"], end="")
    newer = state.get("push_after_diff", {{}}).pop(str(pull["number"]), None)
    if newer:
        pull["head"]["sha"] = newer
        save()
elif rest[0] == "pulls" and len(rest) == 1 and method == "POST":
    state["next_pr"] = state.get("next_pr", 100) + 1
    number = state["next_pr"]
    pull = {{
        "number": number, "title": fields["title"], "state": "open",
        "merged": False, "head": {{"sha": "0" * 40, "ref": fields["head"]}},
        "base": {{"ref": fields["base"], "sha": "1" * 40}}, "body": fields["body"],
        "html_url": f"https://github.com/{{repo}}/pull/{{number}}",
        "diff": "", "reviews": [],
        "files": state.get("pr_files", {{}}).get(fields["head"], []),
    }}
    state["pulls"][str(number)] = pull
    save(); out(public(pull))
elif rest[0] == "pulls" and len(rest) == 1:
    branch = query["head"].split(":", 1)[1]
    wanted = query.get("state", "open")
    found = [
        public(p) for p in state["pulls"].values()
        if p["head"]["ref"] == branch and (wanted == "all" or p["state"] == wanted)
    ]
    out(sorted(found, key=lambda p: -p["number"]))
elif rest[0] == "pulls" and rest[2:] == ["files"]:
    if state.get("fail_files", 0) > 0:
        state["fail_files"] -= 1
        save()
        fail("HTTP 502")
    out([{{"filename": f}} for f in state["pulls"][rest[1]].get("files", [])])
elif rest[0] == "pulls" and len(rest) == 2:
    pull = state["pulls"][rest[1]]
    if any("diff" in h for h in headers):
        print(pull["diff"], end="")
    else:
        out(public(pull))
elif rest[0] == "pulls" and rest[2] == "reviews" and method == "POST":
    pull = state["pulls"][rest[1]]
    state["next_id"] += 1
    review = {{
        "id": state["next_id"], "commit_id": fields["commit_id"],
        "body": fields["body"], "state": "COMMENTED", "event": fields["event"],
        "user": {{"id": 502, "login": "me"}},
    }}
    pull["reviews"].append(review)
    save(); out(review)
elif rest[0] == "pulls" and rest[2] == "reviews":
    out(state["pulls"][rest[1]]["reviews"])
else:
    fail("unexpected call " + " ".join(sys.argv))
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
        tmp_path.mkdir(parents=True, exist_ok=True)
        self.root = tmp_path / "checkout"
        self.root.mkdir()
        for marker in MARKERS:
            (self.root / marker).write_text("")
        (self.root / "AGENTS.md").write_text("rules\n")
        self.git("init", "-q", "-b", "main")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "start")
        self.head = self.git("rev-parse", "HEAD").strip()
        # A local stand-in for the GitHub remote, which the runner pushes to.
        self.origin = tmp_path / "origin.git"
        subprocess.run(["git", "init", "-q", "--bare", str(self.origin)], check=True)
        self.git("remote", "add", "origin", str(self.origin))
        self.git("push", "-q", "origin", "main")
        # The caller's own GitHub login: a token and a gh config with a host.
        self.caller_config = tmp_path / "caller-gh"
        self.caller_config.mkdir()
        (self.caller_config / "hosts.yml").write_text("github.com:\n  user: me\n")
        bin_dir = tmp_path / "bin"
        bin_dir.mkdir()
        (bin_dir / "gh").write_text(FAKE_GH)
        (bin_dir / "gh").chmod(0o755)
        self.state_path = tmp_path / "gh-state.json"
        self.log_path = tmp_path / "gh-log.jsonl"
        self.env_log_path = tmp_path / "gh-env.jsonl"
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
            "FAKE_GH_ENV_LOG": str(self.env_log_path),
            "GH_TOKEN": "caller-secret",
            "GITHUB_TOKEN": "caller-secret-2",
            "GH_CONFIG_DIR": str(self.caller_config),
            "GIT_AUTHOR_NAME": "t",
            "GIT_AUTHOR_EMAIL": "t@example.com",
            "GIT_COMMITTER_NAME": "t",
            "GIT_COMMITTER_EMAIL": "t@example.com",
            "CI": "1",
            "VERIFIED_LMFDB_FAKE_AGENT_GH_REPO": REPO,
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

    def child_gh(self) -> list[dict]:
        """The `gh` calls the fake agent made, with the credentials it could see."""
        if not self.env_log_path.exists():
            return []
        entries = [json.loads(x) for x in self.env_log_path.read_text().splitlines()]
        return [e for e in entries if any("from=fake-agent" in a for a in e["args"])]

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
        return sorted(
            p for p in directory.iterdir() if p.is_dir() and p.name != "reviews"
        )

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


def test_the_branch_comes_from_the_branch_line() -> None:
    body = "Scope.\n\nBranch: queue/130-move-code\n\nBlocked by: #126\n"
    assert branch_of(body) == "queue/130-move-code"
    assert branch_of("Branch: `queue/7-x-y`.\n") is None
    assert branch_of("Branch:queue/7-x-y.\n") == "queue/7-x-y"
    # A branch named elsewhere in the body is not the issue's branch.
    assert branch_of("Work on queue/7-x-y please.\nBlocked by: queue/6-a") is None
    assert branch_of("Text. Branch: queue/7-x-y") is None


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
        network=role == "worker",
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


def test_claude_reviewer_writes_findings_without_github_writes(tmp_path: Path) -> None:
    argv = build(harness.Claude(), invocation(tmp_path, role="reviewer")).argv
    allow = argv[argv.index("--allowedTools") + 1 : argv.index("--disallowedTools")]
    deny = argv[argv.index("--disallowedTools") + 1 :]
    assert not any("gh pr review" in rule for rule in allow)
    assert "Edit" not in allow and "Edit" in deny
    assert not any(rule.startswith("Bash(uv") for rule in allow)
    assert "Bash(gh pr review *)" in deny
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
        "--add-dir",
        str(tmp_path / "run"),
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
    # The run opened a PR, so the issue is left in review.
    assert "status:in-review" in labels
    assert not labels & {"status:ready", "status:in-progress"}
    assert "https://github.com/owner/repo/pull/101" in result.stdout
    assert box.git("-C", str(box.worktree()), "branch", "--show-current").strip() == (
        "queue/7-the-thing"
    )
    assert box.git("ls-remote", "origin", "refs/heads/main").split()[0] == box.head
    assert box.git("ls-remote", "origin", "refs/heads/queue/7-the-thing").split()[
        0
    ] == (box.git("-C", str(box.worktree()), "rev-parse", "HEAD").strip())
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
    # The parent wrote the claim, status labels and PR; the harness had no login.
    for call in box.writes():
        joined = " ".join(call)
        assert "comments" in joined or "labels" in joined or "pulls -f head=" in joined


def test_a_lost_claim_withdraws(box: Sandbox) -> None:
    box.state["race"] = {"7": ["Claim: queue/7-other /elsewhere"]}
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
        ({"labels": [{"name": "mechanical"}]}, "labelled mechanical"),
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
    # A branch named anywhere but on a `Branch:` line does not count.
    box.state["issues"]["7"]["body"] = "Work on queue/7-the-thing.\nNo branch line."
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
        "base": {"ref": "main", "sha": box.head},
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
    assert f"COMMENT review on {box.head}" in out
    assert github.REVIEW_MARKER.format(head=box.head) in out
    assert "do not try to post, comment, approve, merge" in out
    assert box.writes() == []
    assert box.runs() == []


def test_review_runs_once_per_head(box: Sandbox) -> None:
    add_pull(box)
    result = box.run("review", "--pr", "9", "--harness", "fake")
    assert result.returncode == 0, result.stderr
    (run,) = box.runs()
    stdout = (run / "stdout.log").read_text()
    assert "+added line" in stdout and "CORRECTNESS RUBRIC" in stdout
    writes = box.writes()
    assert len(writes) == 1
    assert "/reviews" in " ".join(writes[0])
    assert "event=COMMENT" in writes[0]
    assert f"commit_id={box.head}" in writes[0]
    worktree = box.root.parent / "checkout-worktrees" / f"review-9-{box.head[:12]}"
    assert box.git("-C", str(worktree), "rev-parse", "HEAD").strip() == box.head
    again = box.run("review", "--pr", "9", "--harness", "fake")
    assert again.returncode == 3
    assert "already has an agent review" in again.stderr


def test_same_head_can_be_reviewed_again_after_retargeting(box: Sandbox) -> None:
    add_pull(box)
    box.state["pulls"]["9"]["base"]["ref"] = "queue/base"
    box.save()
    first = box.run("review", "--pr", "9", "--harness", "fake")
    assert first.returncode == 0, first.stderr
    state = box.load()
    state["pulls"]["9"]["base"]["ref"] = "main"
    box.state = state
    box.save()
    second = box.run("review", "--pr", "9", "--harness", "fake")
    assert second.returncode == 0, second.stderr
    reviews = box.load()["pulls"]["9"]["reviews"]
    assert [entry["body"].splitlines()[1] for entry in reviews] == [
        "Base: queue/base",
        "Base: main",
    ]


def test_fake_harness_review_does_not_block_a_real_reviewer(box: Sandbox) -> None:
    add_pull(box)
    result = box.run("review", "--pr", "9", "--harness", "fake")
    assert result.returncode == 0, result.stderr
    [review] = box.load()["pulls"]["9"]["reviews"]
    assert review["body"].splitlines()[0] == "Simulation: Approve"
    real = box.run("review", "--pr", "9", "--harness", "codex", "--dry-run")
    assert real.returncode == 0, real.stderr


def test_a_head_with_an_agent_review_on_github_is_refused(box: Sandbox) -> None:
    marker = github.REVIEW_MARKER.format(head=box.head)
    body = f"Simulation: Approve\nBase: main\nBase commit: {box.head}\n{marker}\nFine."
    add_pull(box, reviews=[{"commit_id": box.head, "body": body, "user": {"id": 502}}])
    result = box.run("review", "--pr", "9", "--harness", "fake", "--dry-run")
    assert result.returncode == 3
    assert "already has an agent review" in result.stderr


def test_matching_review_from_another_account_does_not_block_the_runner(
    box: Sandbox,
) -> None:
    marker = github.REVIEW_MARKER.format(head=box.head)
    body = f"Verdict: Approve\nBase: main\nBase commit: {box.head}\n{marker}\nCopied."
    add_pull(box, reviews=[{"commit_id": box.head, "body": body, "user": {"id": 503}}])
    result = box.run("review", "--pr", "9", "--harness", "codex", "--dry-run")
    assert result.returncode == 0, result.stderr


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
        if "/reviews" in joined and "-X" in call:
            assert "event=COMMENT" in call
            assert f"commit_id={box.head}" in call


# Loop mode: `--issue next`.


def ready(n: int, *labels: str, extra: str = "") -> dict:
    """An open queue issue with a `Branch:` line, ready unless `labels` say otherwise."""
    body = f"Work {n}.\n\nBranch: queue/{n}-w\n{extra}"
    return issue_data(n, body, labels=labels or ("status:ready",))


def next_run(
    box: Sandbox, *args: str, **environment: str
) -> subprocess.CompletedProcess[str]:
    return box.run(
        "worker",
        "--issue",
        "next",
        "--harness",
        "fake",
        "--base",
        "main",
        *args,
        environment=environment,
    )


def worked(box: Sandbox) -> list[int]:
    """The issues whose claim the runner kept, in order."""
    found = []
    for number, item in box.load()["issues"].items():
        for comment in item["comments"]:
            if comment["body"].startswith(f"Claim: queue/{number}-w "):
                found.append((comment["id"], int(number)))
    return [number for _, number in sorted(found)]


def test_next_picks_the_lowest_ready_issue_and_skips_the_rest(box: Sandbox) -> None:
    box.state["issues"] = {
        "1": ready(1, "status:blocked", extra="Blocked by: #9\n"),
        "2": ready(2, "status:ready", "needs-decision"),
        "3": ready(3, "status:ready", "mechanical"),
        "4": ready(4, "status:ready", "user-action"),
        "5": ready(5, extra="Blocked by: #9\n"),
        "6": ready(6, "status:in-progress"),
        "7": ready(7),
        "8": ready(8),
        "9": issue_data(9, "", labels=("status:in-review",)),
    }
    box.save()
    dry = next_run(box, "--dry-run")
    assert dry.returncode == 0, dry.stderr
    out = dry.stdout
    assert "Would pick #7" in out and "Claim comment: Claim: queue/7-w " in out
    for skip in (
        "skip #1: Refusing to work on it: #1 is blocked by open #9",
        "skip #2: Refusing to work on it: #2 is labelled needs-decision",
        "skip #3: Refusing to work on it: #3 is labelled mechanical",
        "skip #4: Refusing to work on it: #4 is labelled user-action",
        "skip #5: Refusing to work on it: #5 is blocked by open #9",
        "skip #6: in progress or in review",
    ):
        assert skip in out
    assert box.writes() == []
    result = next_run(box)
    assert result.returncode == 0, result.stderr
    assert worked(box) == [7]
    assert "Stopped: --max-issues 1 reached." in result.stdout
    assert "https://github.com/owner/repo/pull/101" in result.stdout


def test_until_idle_works_every_ready_issue_then_stops(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3), "7": ready(7)}
    box.save()
    result = next_run(box, "--until-idle")
    assert result.returncode == 0, result.stderr
    assert worked(box) == [3, 7]
    assert "Stopped: no ready issue left." in result.stdout
    table = result.stdout.split("Stopped:")[1]
    assert "#3" in table and "#7" in table and "pull/102" in table
    labels = {
        n: {label["name"] for label in item["labels"]}
        for n, item in box.load()["issues"].items()
    }
    assert all("status:in-review" in names for names in labels.values())


def test_max_issues_is_honoured(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3), "7": ready(7), "8": ready(8)}
    box.save()
    result = next_run(box, "--max-issues", "2")
    assert result.returncode == 0, result.stderr
    assert worked(box) == [3, 7]
    assert "--max-issues 2 reached" in result.stdout


def test_the_stop_file_stops_the_loop_before_the_next_issue(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3), "7": ready(7)}
    box.save()
    stop = box.root / ".agent-runs" / "STOP"
    result = next_run(box, "--until-idle", VERIFIED_LMFDB_FAKE_AGENT_TOUCH=str(stop))
    assert result.returncode == 0, result.stderr
    assert worked(box) == [3]
    assert f"Stopped: found {stop}." in result.stdout


def test_a_failed_run_stops_the_loop_unless_keep_going(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3), "7": ready(7)}
    box.save()
    result = next_run(box, "--until-idle", VERIFIED_LMFDB_FAKE_AGENT_EXIT="5")
    assert result.returncode == 1
    assert worked(box) == [3]
    assert "#3 failed" in result.stdout and "--keep-going" in result.stdout
    assert "exited with 5" in result.stdout
    again = Sandbox(box.tmp / "again")
    again.state["issues"] = {"3": ready(3), "7": ready(7)}
    again.save()
    kept = next_run(
        again, "--until-idle", "--keep-going", VERIFIED_LMFDB_FAKE_AGENT_EXIT="5"
    )
    assert kept.returncode == 1
    assert worked(again) == [3, 7]


def test_a_run_without_a_pull_request_counts_as_failed(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3), "7": ready(7)}
    box.save()
    result = next_run(box, "--until-idle", VERIFIED_LMFDB_FAKE_AGENT_NO_PR="1")
    assert result.returncode == 1
    assert "wrote no pull request proposal" in result.stdout
    assert worked(box) == [3]


def test_a_lost_claim_moves_on_and_two_in_a_row_stop(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3), "7": ready(7)}
    box.state["race"] = {"3": ["Claim: queue/3-other /elsewhere"]}
    box.save()
    result = next_run(box, "--until-idle")
    assert result.returncode == 0, result.stderr
    assert worked(box) == [7]
    assert "Lost the claim on #3" in result.stdout
    again = Sandbox(box.tmp / "again")
    again.state["issues"] = {"3": ready(3), "7": ready(7), "8": ready(8)}
    again.state["race"] = {
        "3": ["Claim: queue/3-other /elsewhere"],
        "7": ["Claim: queue/7-other /elsewhere"],
    }
    again.save()
    stopped = next_run(again, "--until-idle")
    assert stopped.returncode == 4
    assert "Stopped: lost two claims in a row." in stopped.stdout
    assert worked(again) == []


def test_an_issue_naming_files_of_an_open_pr_of_the_loop_waits(box: Sandbox) -> None:
    box.state["issues"] = {
        "3": ready(3, extra="Touches `src/pkg/a.py`.\n"),
        "7": ready(7, extra="Also edits `src/pkg/`.\n"),
        "8": ready(8, extra="Edits `docs/other.md`.\n"),
    }
    box.state["pr_files"] = {"queue/3-w": ["src/pkg/a.py"]}
    box.save()
    result = next_run(box, "--until-idle")
    assert result.returncode == 0, result.stderr
    assert worked(box) == [3, 8]
    assert "skip #7: names files that #101 of this loop changes (src/pkg/a.py)" in (
        result.stdout
    )


def test_an_issue_stacks_only_on_a_pr_its_blocked_by_line_names(box: Sandbox) -> None:
    box.state["issues"] = {
        "3": ready(3, "status:blocked", extra="Blocked by: #20\n"),
        "20": issue_data(20, "", labels=()) | {"pull_request": {}},
    }
    box.state["pulls"]["20"] = {
        "number": 20,
        "title": "Base",
        "state": "open",
        "merged": False,
        "head": {"sha": box.head, "ref": "queue/2-base"},
        "base": {"ref": "main"},
        "body": "",
        "html_url": "https://github.com/owner/repo/pull/20",
    }
    box.save()
    dry = next_run(box, "--dry-run")
    assert dry.returncode == 0, dry.stderr
    assert "Would pick #3" in dry.stdout
    assert "Stacks on: #20; its PR is based on queue/2-base" in dry.stdout
    assert "new branch queue/3-w from origin/queue/2-base" in dry.stdout
    assert "Base: queue/2-base. Stacked on #20" in dry.stdout
    # Blocked by an issue (whose PR is open) is not a stack: it waits.
    box.state["issues"]["3"]["body"] = "Work 3.\n\nBranch: queue/3-w\nBlocked by: #9\n"
    box.state["issues"]["9"] = issue_data(9, "", labels=("status:in-review",))
    box.save()
    waiting = next_run(box, "--dry-run")
    assert "No ready issue to pick." in waiting.stdout


@pytest.mark.parametrize(
    "args",
    [
        ("--issue", "next", "--branch", "queue/1-x"),
        ("--issue", "next", "--force"),
        ("--issue", "7", "--max-issues", "2"),
        ("--issue", "7", "--until-idle"),
        ("--issue", "seven"),
    ],
)
def test_loop_and_single_issue_options_do_not_mix(
    box: Sandbox, args: tuple[str, ...]
) -> None:
    result = box.run("worker", *args, "--harness", "fake", "--dry-run")
    assert result.returncode == 2, result.stdout
    assert box.writes() == []


# Regression tests for the review of 06b0606.


def test_worker_rejects_an_unrelated_repository_on_the_same_branch(
    box: Sandbox,
) -> None:
    other = Sandbox(box.tmp / "unrelated")
    other.git("checkout", "-q", "-b", "queue/7-the-thing")
    before = other.git("rev-parse", "HEAD")
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        "--worktree",
        str(other.root),
    )
    assert result.returncode == 2, result.stderr
    assert "not a worktree root of this repository" in result.stderr
    assert other.git("rev-parse", "HEAD") == before
    assert not (other.root / "fake-7.txt").exists()
    assert box.writes() == [] and box.runs() == []


def test_worker_rejects_a_subdirectory_of_its_checkout(box: Sandbox) -> None:
    path = box.worktree()
    box.git("worktree", "add", "-q", "-b", "queue/7-the-thing", str(path), "main")
    nested = path / "nested"
    nested.mkdir()
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        "--worktree",
        str(nested),
    )
    assert result.returncode == 2, result.stderr
    assert "not a worktree root of this repository" in result.stderr
    assert box.writes() == [] and box.runs() == []
    assert box.git("-C", str(path), "rev-parse", "HEAD").strip() == box.head
    assert not (nested / "fake-7.txt").exists()


def test_worker_reuses_its_own_worktree_root(box: Sandbox) -> None:
    path = box.worktree()
    box.git("worktree", "add", "-q", "-b", "queue/7-the-thing", str(path), "main")
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        "--worktree",
        str(path),
    )
    assert result.returncode == 0, result.stderr
    assert (path / "fake-7.txt").exists()


def review_worktree(box: Sandbox) -> Path:
    return box.root.parent / "checkout-worktrees" / f"review-9-{box.head[:12]}"


def test_review_refuses_a_reused_path_that_is_not_the_head_checkout(
    box: Sandbox,
) -> None:
    add_pull(box)
    empty = box.tmp / "empty"
    empty.mkdir()
    result = box.run(
        "review", "--pr", "9", "--harness", "fake", "--worktree", str(empty)
    )
    assert result.returncode == 2, result.stdout
    assert "not a worktree of this repository" in result.stderr
    # A worktree of this repository at another revision.
    (box.root / "later.txt").write_text("later\n")
    box.git("add", "later.txt")
    box.git("commit", "-q", "-m", "later")
    other = box.tmp / "other"
    box.git("worktree", "add", "-q", "--detach", str(other), "HEAD")
    result = box.run(
        "review", "--pr", "9", "--harness", "fake", "--worktree", str(other)
    )
    assert result.returncode == 2
    assert f"not at {box.head}" in result.stderr
    # The right revision, but on a branch or with local changes.
    box.git("-C", str(other), "checkout", "-q", "--detach", box.head)
    (other / "AGENTS.md").write_text("changed\n")
    result = box.run(
        "review", "--pr", "9", "--harness", "fake", "--worktree", str(other)
    )
    assert result.returncode == 2
    assert "local changes" in result.stderr
    box.git("-C", str(other), "checkout", "-q", "--", "AGENTS.md")
    box.git("-C", str(other), "checkout", "-q", "-b", "some-branch")
    result = box.run(
        "review", "--pr", "9", "--harness", "fake", "--worktree", str(other)
    )
    assert result.returncode == 2
    assert "not detached" in result.stderr
    box.git("-C", str(other), "checkout", "-q", "--detach", box.head)
    result = box.run(
        "review", "--pr", "9", "--harness", "fake", "--worktree", str(other)
    )
    assert result.returncode == 0, result.stderr
    assert box.runs()


def test_the_review_is_pinned_to_the_captured_head(box: Sandbox) -> None:
    add_pull(box)
    pushed = "f" * 40
    box.state["push_after_diff"] = {"9": pushed}
    box.save()
    result = box.run("review", "--pr", "9", "--harness", "fake")
    assert result.returncode == 0, result.stderr
    pull = box.load()["pulls"]["9"]
    assert pull["head"]["sha"] == pushed
    (review,) = pull["reviews"]
    assert review["commit_id"] == box.head and review["event"] == "COMMENT"
    assert review["body"].splitlines()[:4] == [
        "Simulation: Approve",
        "Base: main",
        f"Base commit: {box.head}",
        github.REVIEW_MARKER.format(head=box.head),
    ]
    assert "Fake findings: none." in review["body"]
    # The diff came from the captured pair, not the moving PR.
    assert any(
        call[-1].startswith(f"repos/{REPO}/compare/") and call[-1].endswith(box.head)
        for call in box.calls()
    )
    # The new head has no review yet, so a reviewer runs for it.
    dry = box.run("review", "--pr", "9", "--harness", "fake", "--dry-run")
    assert dry.returncode == 0, dry.stderr
    assert f"at {pushed}" in dry.stdout


def test_a_marker_for_another_head_does_not_count(box: Sandbox) -> None:
    old = "e" * 40
    marker = github.REVIEW_MARKER.format(head=old)
    body = f"Simulation: Approve\nBase: main\nBase commit: {box.head}\n{marker}\nOld."
    add_pull(box, reviews=[{"commit_id": box.head, "body": body}])
    result = box.run("review", "--pr", "9", "--harness", "fake", "--dry-run")
    assert result.returncode == 0, result.stderr


@pytest.mark.parametrize("role", ["worker", "review"])
def test_the_harness_gets_no_github_credentials(box: Sandbox, role: str) -> None:
    add_pull(box)
    if role == "worker":
        result = box.run(
            "worker", "--issue", "7", "--harness", "fake", "--base", "main"
        )
    else:
        result = box.run("review", "--pr", "9", "--harness", "fake")
    assert result.returncode == 0, result.stderr
    (call,) = box.child_gh()
    assert not call["authenticated"]
    assert call["GH_TOKEN"] is None and call["GITHUB_TOKEN"] is None
    assert call["GH_CONFIG_DIR"] != str(box.caller_config)
    (run,) = box.runs()
    stdout = (run / "stdout.log").read_text()
    assert "caller-secret" not in stdout
    assert "gh as the agent: exit 4" in stdout


def test_token_env_passes_only_the_named_token(box: Sandbox) -> None:
    result = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--base",
        "main",
        "--token-env",
        "WORKER_TOKEN",
        environment={"WORKER_TOKEN": "role-token"},
    )
    assert result.returncode == 0, result.stderr
    (call,) = box.child_gh()
    assert call["GH_TOKEN"] == "role-token" and call["GITHUB_TOKEN"] is None
    missing = box.run(
        "worker",
        "--issue",
        "7",
        "--harness",
        "fake",
        "--token-env",
        "NOPE",
        "--dry-run",
    )
    assert missing.returncode == 2


def test_the_child_environment_has_no_credentials(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from verified_lmfdb.agent import run as agent_run

    for name in ("GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "SSH_AUTH_SOCK"):
        monkeypatch.setenv(name, "secret")
    monkeypatch.setenv("GH_CONFIG_DIR", "/caller/gh")
    env = agent_run.environment(tmp_path)
    assert not {"GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "SSH_AUTH_SOCK"} & (
        env.keys()
    )
    assert env["GH_CONFIG_DIR"] == str(tmp_path / "gh-config")
    assert "secret" not in json.dumps(env)
    # Git's credential helpers are reset, so a push cannot use the keychain.
    count = int(env["GIT_CONFIG_COUNT"])
    pairs = {
        env[f"GIT_CONFIG_KEY_{i}"]: env[f"GIT_CONFIG_VALUE_{i}"] for i in range(count)
    }
    assert pairs["credential.helper"] == ""
    assert env["GIT_TERMINAL_PROMPT"] == "0"


def closed_pull(box: Sandbox, number: int, merged: bool) -> None:
    box.state["issues"][str(number)] = issue_data(number, "", state="closed") | {
        "pull_request": {}
    }
    box.state["pulls"][str(number)] = {
        "number": number,
        "title": "Prerequisite",
        "state": "closed",
        "merged": merged,
        "head": {"sha": box.head, "ref": f"queue/{number}-pre"},
        "base": {"ref": "main", "sha": box.head},
        "body": "",
        "html_url": f"https://github.com/owner/repo/pull/{number}",
    }


def test_a_closed_unmerged_prerequisite_blocks(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3, extra="Blocked by: #20\n")}
    closed_pull(box, 20, merged=False)
    box.save()
    dry = next_run(box, "--dry-run")
    assert "No ready issue to pick." in dry.stdout
    assert "#20 was closed without merging" in dry.stdout
    single = box.run("worker", "--issue", "3", "--harness", "fake", "--dry-run")
    assert single.returncode == 3
    assert "#20 was closed without merging" in single.stderr
    # By branch name too.
    box.state["issues"]["3"]["body"] = (
        "Work 3.\n\nBranch: queue/3-w\nBlocked by: queue/20-pre\n"
    )
    box.save()
    single = box.run("worker", "--issue", "3", "--harness", "fake", "--dry-run")
    assert single.returncode == 3
    assert "#20 was closed without merging" in single.stderr


def test_a_merged_prerequisite_does_not_block(box: Sandbox) -> None:
    box.state["issues"] = {"3": ready(3, extra="Blocked by: #20, queue/20-pre\n")}
    closed_pull(box, 20, merged=True)
    box.save()
    dry = next_run(box, "--dry-run")
    assert "Would pick #3" in dry.stdout
    assert "new branch queue/3-w from main" in dry.stdout


def test_a_failed_review_can_be_retried(box: Sandbox) -> None:
    add_pull(box)
    failed = box.run(
        "review",
        "--pr",
        "9",
        "--harness",
        "fake",
        environment={"VERIFIED_LMFDB_FAKE_AGENT_EXIT": "1"},
    )
    assert failed.returncode == 1
    assert box.load()["pulls"]["9"]["reviews"] == []
    again = box.run("review", "--pr", "9", "--harness", "fake")
    assert again.returncode == 0, again.stderr
    assert len(box.load()["pulls"]["9"]["reviews"]) == 1
    # Once the review exists on the head, the head is done.
    third = box.run("review", "--pr", "9", "--harness", "fake")
    assert third.returncode == 3


def test_a_review_that_writes_no_findings_posts_nothing_and_can_retry(
    box: Sandbox,
) -> None:
    add_pull(box)
    result = box.run(
        "review",
        "--pr",
        "9",
        "--harness",
        "fake",
        environment={"VERIFIED_LMFDB_FAKE_AGENT_NO_REVIEW": "1"},
    )
    assert result.returncode == 1
    assert "wrote no review" in result.stderr
    assert box.load()["pulls"]["9"]["reviews"] == []
    assert box.run("review", "--pr", "9", "--harness", "fake").returncode == 0


def test_a_reservation_of_a_dead_run_is_recovered(box: Sandbox) -> None:
    add_pull(box)
    from verified_lmfdb.agent.commands import Reservation

    pull = github.pull_info(box.state["pulls"]["9"])
    reservation = Reservation(box.root, pull, simulated=True).path
    reservation.parent.mkdir(parents=True)
    reservation.write_text(json.dumps({"status": "running", "pid": 999999}))
    result = box.run("review", "--pr", "9", "--harness", "fake")
    assert result.returncode == 0, result.stderr
    live = box.run("review", "--pr", "9", "--harness", "fake", "--force", "--dry-run")
    assert live.returncode == 0
    reservation.write_text(json.dumps({"status": "running", "pid": os.getpid()}))
    busy = box.run("review", "--pr", "9", "--harness", "fake", "--force")
    assert busy.returncode == 3
    assert "is running" in busy.stderr


def test_review_reservation_rechecks_ownership_after_preflight(box: Sandbox) -> None:
    from verified_lmfdb.agent.commands import Reservation

    add_pull(box)
    pull = github.pull_info(box.state["pulls"]["9"])
    first = Reservation(box.root, pull)
    second = Reservation(box.root, pull)
    assert first.problem() is None and second.problem() is None
    first.take(box.tmp / "first")
    # Both passed preflight, but only the first may reserve the head. Even
    # --force must not displace an active run.
    with pytest.raises(typer.Exit) as refused:
        second.take(box.tmp / "second", force=True)
    assert refused.value.exit_code == 3
    first.release()
    second.take(box.tmp / "second")
    second.complete(123)
    with pytest.raises(typer.Exit):
        first.take(box.tmp / "first")
    first.take(box.tmp / "first", force=True)
    first.release()


def test_the_time_limit_kills_children_that_outlive_the_leader(box: Sandbox) -> None:
    pidfile = box.tmp / "child.pid"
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
        environment={
            "VERIFIED_LMFDB_FAKE_AGENT_SECONDS": "60",
            "VERIFIED_LMFDB_FAKE_AGENT_CHILD": str(pidfile),
            "VERIFIED_LMFDB_AGENT_KILL_GRACE": "1",
        },
    )
    assert result.returncode == 124, result.stderr
    child = int(pidfile.read_text())
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        try:
            os.kill(child, 0)
        except ProcessLookupError:
            break
        time.sleep(0.05)
    else:
        os.kill(child, 9)
        pytest.fail("the child outlived the time limit")


def test_unknown_files_of_an_open_pr_count_as_overlapping(box: Sandbox) -> None:
    box.state["issues"] = {
        "3": ready(3, extra="Touches `src/pkg/a.py`.\n"),
        "7": ready(7, extra="Edits `docs/other.md`.\n"),
    }
    box.state["fail_files"] = 10
    box.save()
    result = next_run(box, "--until-idle")
    assert result.returncode == 0, result.stderr
    assert worked(box) == [3]
    assert "skip #7: the files of #101 of this loop are unknown" in result.stdout


def test_a_failed_file_listing_is_retried(box: Sandbox) -> None:
    box.state["issues"] = {
        "3": ready(3, extra="Touches `src/pkg/a.py`.\n"),
        "7": ready(7, extra="Edits `docs/other.md`.\n"),
    }
    box.state["fail_files"] = 1
    box.save()
    result = next_run(box, "--until-idle")
    assert result.returncode == 0, result.stderr
    assert worked(box) == [3, 7]


def push_branch(box: Sandbox, branch: str) -> None:
    box.git("push", "-q", "origin", f"main:refs/heads/{branch}")


def test_a_stacked_run_ends_with_one_status_label(box: Sandbox) -> None:
    push_branch(box, "queue/2-base")
    box.state["issues"] = {
        "3": ready(3, "status:blocked", extra="Blocked by: #20\n"),
        "20": issue_data(20, "", labels=()) | {"pull_request": {}},
    }
    box.state["pulls"]["20"] = {
        "number": 20,
        "title": "Base",
        "state": "open",
        "merged": False,
        "head": {"sha": box.head, "ref": "queue/2-base"},
        "base": {"ref": "main", "sha": box.head},
        "body": "",
        "html_url": "https://github.com/owner/repo/pull/20",
    }
    box.save()
    result = next_run(box)
    assert result.returncode == 0, result.stderr
    labels = {label["name"] for label in box.load()["issues"]["3"]["labels"]}
    assert labels == {"queue", "status:in-review"}
    pull = box.load()["pulls"]["101"]
    assert pull["base"]["ref"] == "queue/2-base"
    assert pull["head"]["ref"] == "queue/3-w"


def test_github_app_dry_run_prints_read_scopes_without_signing(box: Sandbox) -> None:
    add_pull(box)
    path = box.tmp / "github-app.json"
    path.write_text(
        json.dumps(
            {
                "client_id": "Iv1.example",
                "installation_id": 123,
                "private_key": "absent.pem",
            }
        )
    )
    for role, target in (("worker", ["--issue", "7"]), ("review", ["--pr", "9"])):
        result = box.run(role, *target, "--github-app", str(path), "--dry-run")
        assert result.returncode == 0, result.stderr
        assert (
            "Harness GitHub App permissions: contents=read, pull_requests=read"
            in result.stdout
        )
        assert ("issues=read" in result.stdout) == (role == "worker")
        assert "absent.pem" not in result.stdout
    assert box.writes() == []


@pytest.mark.parametrize("resume", [False, True])
def test_worker_credential_failure_preserves_claim_and_labels(
    box: Sandbox, resume: bool
) -> None:
    issue = box.state["issues"]["7"]
    args = ("--issue", "next")
    if resume:
        issue["comments"] = [
            {"id": 10, "body": f"Claim: queue/7-the-thing {box.worktree()}"}
        ]
        issue["labels"] = [{"name": "queue"}, {"name": "status:in-progress"}]
        args = ("--issue", "7", "--resume-claim", "10")
    box.save()
    expected = box.load()["issues"]["7"]

    path = box.tmp / "github-app.json"
    path.write_text(
        json.dumps(
            {
                "client_id": "Iv1.example",
                "installation_id": 123,
                "private_key": "absent.pem",
            }
        )
    )

    result = box.run(
        "worker",
        *args,
        "--harness",
        "fake",
        "--base",
        "main",
        "--github-app",
        str(path),
    )
    assert result.returncode == 1
    assert (
        "Could not sign the GitHub App token request" in result.stdout + result.stderr
    )
    assert box.load()["issues"]["7"] == expected
    assert box.writes() == []
    assert box.runs() == []
