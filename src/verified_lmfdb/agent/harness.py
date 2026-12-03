"""One adapter per coding-agent harness: each builds its non-interactive command line.

The flags were checked against the installed tools on 2026-12-02:

- Claude Code 2.1.335 (`claude --help`, which `claude -p --help` repeats). The
  adapter runs `claude -p` with the brief on stdin, `--permission-mode dontAsk`
  (tools run only when an allow rule names them; everything else is denied without
  a prompt), `--permission-prompts none` (nothing answers a prompt, so anything that
  would prompt is denied), explicit `--allowedTools` and `--disallowedTools` rules,
  and `--output-format stream-json --verbose` for the log.
- Codex CLI 0.172.0 (`codex exec --help`). The adapter runs `codex exec` with the
  brief on stdin (`-`), `--sandbox workspace-write` confined to the working
  directory (`--cd`) plus the checkout's Git directory for a worker (`--add-dir`),
  network access for `gh` through `-c sandbox_workspace_write.network_access=true`,
  `--json` events for the log and `--output-last-message`. `codex exec` never asks
  for approval: a command the sandbox refuses fails and the failure goes back to
  the model.

No adapter ever passes a permission-bypass flag. `refuse_bypass` checks every command
line before it runs, including the ones a `command` template builds.
"""

import shlex
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, Protocol

Role = Literal["worker", "reviewer"]

CLAUDE_VERSION = "2.1.335"
"""The Claude Code version whose `--help` the `claude` adapter was checked against."""

CODEX_VERSION = "0.172.0"
"""The Codex CLI version whose `exec --help` the `codex` adapter was checked against."""

BYPASS_FLAGS = frozenset(
    {
        # Claude Code.
        "--dangerously-skip-permissions",
        "--allow-dangerously-skip-permissions",
        "bypassPermissions",
        # Codex.
        "--dangerously-bypass-approvals-and-sandbox",
        "--dangerously-bypass-hook-trust",
        "danger-full-access",
        "--yolo",
    }
)
"""Arguments that turn a harness's permission checks or sandbox off."""


class BypassRefused(ValueError):
    """A command line would turn off the harness's permission checks or sandbox."""


def refuse_bypass(argv: Sequence[str]) -> None:
    """Raise `BypassRefused` if an argument of `argv` contains a bypass flag.

    Containment, not equality, so `--permission-mode=bypassPermissions` and
    `-c sandbox_mode="danger-full-access"` are refused too, as is any argument that
    mentions "dangerously".
    """
    for argument in argv:
        if "dangerously" in argument.lower() or any(
            flag in argument for flag in BYPASS_FLAGS
        ):
            raise BypassRefused(
                f"refusing to run a harness with {argument!r}: the runner never "
                f"turns off a harness's permission checks or sandbox"
            )


@dataclass(frozen=True)
class Invocation:
    """What one run gives its harness.

    `workdir` is where the harness runs. `prompt_file` holds the brief, which the
    harness also gets on stdin. `writable` lists further directories a sandboxed
    harness may write, such as the checkout's Git directory that a worktree commits
    to. `number` is the issue of a worker or the pull request of a reviewer.
    """

    role: Role
    number: int
    workdir: Path
    prompt_file: Path
    run_dir: Path
    writable: tuple[Path, ...] = ()
    model: str | None = None


@dataclass(frozen=True)
class Command:
    """A harness command line, its working directory, and the file fed on stdin."""

    argv: list[str]
    cwd: Path
    stdin: Path | None


class Harness(Protocol):
    """Builds the non-interactive command line of one harness."""

    name: str

    def command(self, run: Invocation) -> Command: ...


# Claude Code permission rules. Deny rules win over allow rules.
CLAUDE_WORKER_ALLOW = (
    "Read",
    "Glob",
    "Grep",
    "Edit",
    "Write",
    "TodoWrite",
    "Bash(git *)",
    "Bash(gh issue view *)",
    "Bash(gh issue comment *)",
    "Bash(gh pr create *)",
    "Bash(gh pr view *)",
    "Bash(gh pr diff *)",
    "Bash(gh pr checks *)",
    "Bash(gh pr comment *)",
    "Bash(gh run list *)",
    "Bash(gh run view *)",
    "Bash(uv run --locked *)",
    "Bash(uv sync --locked *)",
    "Bash(make check)",
    "Bash(make test)",
    "Bash(make test-lean *)",
    "Bash(make test-lean)",
    "Bash(make certificates)",
    "Bash(make test-certificates)",
)
CLAUDE_COMMON_DENY = (
    "Bash(gh pr merge *)",
    "Bash(gh api *)",
    "Bash(gh repo *)",
    "Bash(gh secret *)",
    "Bash(gh variable *)",
    "Bash(gh ruleset *)",
    "Bash(gh workflow *)",
    "Bash(* --admin*)",
    "Bash(git push --force*)",
    "Bash(git push -f*)",
    "Bash(git push * --force*)",
    "Bash(git push * -f*)",
    "Bash(git push * +*)",
    "Bash(git config *)",
)
CLAUDE_WORKER_DENY = (
    *CLAUDE_COMMON_DENY,
    # Every Lake command goes through `verified-lmfdb lean lock`.
    "Bash(lake *)",
    "Bash(gh pr review *)",
    "Bash(gh issue close *)",
    "Bash(gh issue delete *)",
    "Bash(gh issue edit *)",
    "Bash(git worktree *)",
)


def claude_reviewer_allow(number: int) -> tuple[str, ...]:
    """The tools a Claude reviewer of PR `number` may use: reading, and one review."""
    return (
        "Read",
        "Glob",
        "Grep",
        "Write",
        "Bash(git log *)",
        "Bash(git diff *)",
        "Bash(git show *)",
        f"Bash(gh pr view {number} *)",
        f"Bash(gh pr view {number})",
        f"Bash(gh pr diff {number} *)",
        f"Bash(gh pr review {number} --comment *)",
    )


CLAUDE_REVIEWER_DENY = (
    *CLAUDE_COMMON_DENY,
    "Edit",
    "Bash(git push *)",
    "Bash(git commit *)",
    "Bash(gh pr review * --approve*)",
    "Bash(gh pr review * -a*)",
    "Bash(gh pr review * --request-changes*)",
    "Bash(gh pr review * -r*)",
    "Bash(lake *)",
)


class Claude:
    """Claude Code in print mode, `dontAsk` permissions and explicit tool rules."""

    name = "claude"

    def command(self, run: Invocation) -> Command:
        if run.role == "worker":
            allow, deny = CLAUDE_WORKER_ALLOW, CLAUDE_WORKER_DENY
        else:
            allow, deny = claude_reviewer_allow(run.number), CLAUDE_REVIEWER_DENY
        argv = [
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
        if run.model:
            argv += ["--model", run.model]
        # Each rule is one argument, so rules with spaces need no quoting.
        argv += ["--allowedTools", *allow, "--disallowedTools", *deny]
        return Command(argv, run.workdir, run.prompt_file)


class Codex:
    """`codex exec` in the `workspace-write` sandbox with network access for `gh`."""

    name = "codex"

    def command(self, run: Invocation) -> Command:
        argv = [
            "codex",
            "exec",
            "--sandbox",
            "workspace-write",
            "-c",
            "sandbox_workspace_write.network_access=true",
            "--cd",
            str(run.workdir),
        ]
        for directory in run.writable:
            argv += ["--add-dir", str(directory)]
        if run.model:
            argv += ["--model", run.model]
        argv += [
            "--json",
            "--output-last-message",
            str(run.run_dir / "last-message.md"),
            "-",
        ]
        return Command(argv, run.workdir, run.prompt_file)


TEMPLATE_FIELDS = ("workdir", "prompt_file", "run_dir", "number", "role", "model")
"""The placeholders a `command` template may use."""


class Template:
    """Any other harness, from a command template such as `tool --cd {workdir}`.

    The template is split as a shell would split it, then each word is formatted
    with the fields in `TEMPLATE_FIELDS`. The brief is also fed on stdin.
    """

    name = "command"

    def __init__(self, template: str) -> None:
        if not template.strip():
            raise ValueError("the command harness needs --command-template")
        self.template = template

    def command(self, run: Invocation) -> Command:
        fields = {
            "workdir": str(run.workdir),
            "prompt_file": str(run.prompt_file),
            "run_dir": str(run.run_dir),
            "number": str(run.number),
            "role": run.role,
            "model": run.model or "",
        }
        try:
            argv = [word.format(**fields) for word in shlex.split(self.template)]
        except (KeyError, IndexError, ValueError) as error:
            raise ValueError(
                f"bad --command-template {self.template!r}: {error}; the placeholders "
                f"are {', '.join('{' + f + '}' for f in TEMPLATE_FIELDS)}"
            ) from None
        return Command(argv, run.workdir, run.prompt_file)


class Fake:
    """A stand-in harness for tests: `verified_lmfdb.agent.fake` in this Python."""

    name = "fake"

    def command(self, run: Invocation) -> Command:
        argv = [
            sys.executable,
            "-m",
            "verified_lmfdb.agent.fake",
            str(run.number),
            run.role,
        ]
        return Command(argv, run.workdir, run.prompt_file)


HARNESSES = ("claude", "codex", "command", "fake")


def harness(name: str, template: str | None = None) -> Harness:
    """The adapter called `name`; `command` needs `template`."""
    if name == "claude":
        return Claude()
    if name == "codex":
        return Codex()
    if name == "command":
        return Template(template or "")
    if name == "fake":
        return Fake()
    raise ValueError(f"unknown harness {name!r}; choose one of {', '.join(HARNESSES)}")


def build(adapter: Harness, run: Invocation) -> Command:
    """The adapter's command for `run`, refused if it would bypass permissions."""
    command = adapter.command(run)
    refuse_bypass(command.argv)
    return command
