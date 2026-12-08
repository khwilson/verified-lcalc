"""The `verified-lmfdb` command line: one Typer application with a group per area.

Every tool of the project is a subcommand here. Add new tooling as a subcommand of
the group it belongs to, not as a standalone script.
"""

import typer

from verified_lmfdb.agent import commands as agent_commands
from verified_lmfdb.agent import worker as agent_worker
from verified_lmfdb.bench import certify_ec, witness_pipeline, witness_profile
from verified_lmfdb.lean import (
    cache_roots,
    check,
    consolidate_modules,
    dependency_cache,
    first_knowl_facts,
    knowl_migration,
    lock,
    move_adelic_infrastructure,
    move_certificate_builders,
    move_numerical_primitives,
    move_proof_companions,
    organize_modules,
    remove_certificate_shims,
    repository_lint,
    style,
)
from verified_lmfdb.lmfdb import capture, download_sql
from verified_lmfdb.produce import (
    audit_all,
    class_one,
    class_two,
    ec_witness,
    example,
    knowl,
    pages_snapshot,
    populate_store,
    store,
    store_browser,
)
from verified_lmfdb.queue import sync
from verified_lmfdb.reports import (
    contracts,
    fixture_coverage,
    ledger,
    publish_catalog,
    roadmap,
)

# Uncaught errors print a plain traceback, as the scripts this replaces did.
app = typer.Typer(
    help="Development tooling for verified-lmfdb.",
    no_args_is_help=True,
    pretty_exceptions_enable=False,
    add_completion=False,
    rich_markup_mode="markdown",
)


def group(name: str, help: str, parent: typer.Typer = app) -> typer.Typer:
    """Add and return a command group of `parent`, by default the main application."""
    commands = typer.Typer(help=help, no_args_is_help=True, rich_markup_mode="markdown")
    parent.add_typer(commands, name=name)
    return commands


queue = group("queue", "Keep the work queue's status labels in step with GitHub.")
queue.command("sync")(sync.sync)

agent = group(
    "agent",
    "Run coding-agent harnesses as issue workers and PR reviewers (docs/AGENT_HARNESS.md).",
)
agent.command("worker")(agent_worker.worker)
agent.command("review")(agent_commands.review)

lean = group("lean", "Build and check the Lean libraries.")
lean.command("check")(check.main)
lean.command("style")(style.main)
lean.command("lint-repository")(repository_lint.main)
lean.command("cache-roots")(cache_roots.main)
lean.command("dependency-cache-plan")(dependency_cache.plan)
lean.command("hydrate-cache")(dependency_cache.hydrate)
lean.command("move-certificate-builders")(move_certificate_builders.main)
lean.command("move-proof-companions")(move_proof_companions.main)
lean.command("move-numerical-primitives")(move_numerical_primitives.main)
lean.command("move-adelic-infrastructure")(move_adelic_infrastructure.main)
lean.command("remove-certificate-shims")(remove_certificate_shims.main)
lean.command("first-knowl-facts")(first_knowl_facts.main)
lean.command("knowl-migration")(knowl_migration.main)
lean.command("organize-modules")(organize_modules.main)
lean.command("consolidate-modules")(consolidate_modules.main)
# The wrapped command's own options pass through: `lean lock lake -f FILE build`.
lean.command(
    "lock",
    context_settings={"ignore_unknown_options": True, "allow_interspersed_args": False},
)(lock.main)

lmfdb = group("lmfdb", "Download LMFDB data and capture exact API responses.")
lmfdb.command("download-sql")(download_sql.main)
lmfdb.command("capture")(capture.capture)
lmfdb.command("replay")(capture.replay)

produce = group("produce", "Propose witnesses; Lean checks everything they claim.")
produce.command("ec-witness")(ec_witness.main)
produce.command("class-one")(class_one.main)
produce.command("class-two")(class_two.main)
produce.command("knowl")(knowl.main)
produce.command("example")(example.main)
app.add_typer(store.app, name="store")
store.app.command("populate")(populate_store.main)
store.app.command("browse")(store_browser.main)
store.app.command("audit-all")(audit_all.main)
store.app.command("export-pages")(pages_snapshot.main)

reports = group("reports", "Write and check the field ledger, roadmap and snapshots.")
reports.command("ledger")(ledger.main)
reports.command("roadmap")(roadmap.main)
reports.command("fixture-coverage")(fixture_coverage.main)
reports.command("contracts")(contracts.main)
publish = group(
    "publish-catalog",
    "Publish batch releases and assemble the Pages companion.",
    parent=reports,
)
publish.command("release")(publish_catalog.release)
publish.command("site")(publish_catalog.site)

bench = group("bench", "Benchmark the Lean certificate checker.")
bench.command("certify-ec")(certify_ec.main)
bench.command("witness-pipeline")(witness_pipeline.main)
bench.command("witness-profile")(witness_profile.main)
