"""Start coding-agent harnesses as work-queue issue workers and PR reviewers.

`verified-lmfdb agent worker` claims a queue issue by the protocol of `AGENTS.md` and
runs a harness on it in its own worktree; `verified-lmfdb agent review` runs a harness
on one pull request head with the TauCeti review rubrics. See `docs/AGENT_HARNESS.md`.
"""
