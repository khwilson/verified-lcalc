"""Publish certificate batches as GitHub releases and assemble the Pages companion.

`release` uploads a signed batch export to a draft prerelease, checks the uploaded
digests, and only then publishes it. `site` copies `web/certificates` into a site
directory, stamps the fixture reports with the source revision, and downloads the
catalogue of every published batch release.

Both commands run in GitHub Actions. They read `GITHUB_REPOSITORY` and `GITHUB_SHA`,
and `release` also reads `GITHUB_SERVER_URL` and `GITHUB_RUN_ID`. They talk to
GitHub through the `gh` CLI. The release title comes from `releaseTitle` in
`web/certificates/batch-display.mjs`, which the companion pages share, so `release`
runs it with `node`.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Annotated, Any

import typer

from verified_lmfdb.paths import ROOT, checkout
from verified_lmfdb.reports.pages_snapshot import SHA256, install_snapshot

TAG = re.compile(r"ec-certificates-[0-9]+-[0-9]+")
REVISION = re.compile(r"[0-9a-f]{40}")
REPLAY_ASSETS = ("catalog.json", "witnesses.jsonl.gz", "provenance.sigstore.json")
# GitHub accepts at most this many assets on one release.
MAX_ASSETS = 1000
# Waits between attempts of a read that GitHub may not reflect yet.
RETRY_DELAYS = (1, 2, 4, 8, 16)
# The companion reports that record the source revision they were built from.
STAMPED_REPORTS = ("fixture-field-coverage.json", "field-dependency-roadmap.json")
RELEASE_TITLE = """
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
const [module, path, tag] = process.argv.slice(1);
const {releaseTitle} = await import(pathToFileURL(module).href);
console.log(releaseTitle(JSON.parse(readFileSync(path, "utf8")), tag));
"""

Runner = Callable[[list[str]], str]


class NotYet(Exception):
    """A read that GitHub does not reflect yet; the caller may retry it."""


def run_gh(args: list[str]) -> str:
    """Run the `gh` CLI and return its standard output."""
    return subprocess.run(
        ["gh", *args], check=True, stdout=subprocess.PIPE, text=True
    ).stdout


def environment(name: str) -> str:
    """Return a required environment variable, which GitHub Actions sets."""
    value = os.environ.get(name)
    if value is None:
        raise SystemExit(f"{name} is not set")
    return value


def retry[T](read: Callable[[], T]) -> T:
    """Call `read` until it succeeds, waiting longer after each failed attempt.

    A failure is `NotYet` or a failed `gh` call. The last attempt is not caught,
    except that `NotYet` becomes exit code 1.
    """
    for delay in RETRY_DELAYS:
        try:
            return read()
        except NotYet, subprocess.CalledProcessError:
            time.sleep(delay)
    try:
        return read()
    except NotYet as error:
        raise SystemExit(1) from error


def file_sha256(path: Path) -> str:
    """Hash a file in chunks, so a large witness archive is never held in memory."""
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


class Releases:
    """The releases of one repository, read and written with `gh`."""

    def __init__(self, repository: str, gh: Runner = run_gh) -> None:
        self.repository = repository
        self.gh = gh

    def pages(self, path: str) -> list[dict[str, Any]]:
        """Read every page of a list endpoint."""
        pages = json.loads(self.gh(["api", "--paginate", "--slurp", path]))
        return [item for page in pages for item in page]

    def all(self) -> list[dict[str, Any]]:
        """Return every release, drafts included."""
        return self.pages(f"repos/{self.repository}/releases?per_page=100")

    def find(self, tag: str) -> dict[str, Any] | None:
        """Return the first release with this tag, or `None`."""
        return next((r for r in self.all() if r["tag_name"] == tag), None)

    def draft_visible(self, tag: str, release_id: int) -> None:
        """Succeed once the release listing shows this exact draft for the tag."""
        release = self.find(tag)
        if (
            release is None
            or release["id"] != release_id
            or release["draft"] is not True
        ):
            raise NotYet

    def verify_replay_assets(self, release_id: int, export_dir: Path) -> None:
        """Succeed once each replay asset is uploaded with the local file's digest."""
        uploaded = self.pages(
            f"repos/{self.repository}/releases/{release_id}/assets?per_page=100"
        )
        for name in REPLAY_ASSETS:
            digest = "sha256:" + file_sha256(export_dir / name)
            if not any(
                asset["name"] == name
                and asset["state"] == "uploaded"
                and asset["digest"] == digest
                for asset in uploaded
            ):
                print(
                    f"{name} is missing or differs from the attested artifact on "
                    f"release {release_id}.",
                    file=sys.stderr,
                )
                raise NotYet

    def published_catalog_index(self, current: str) -> list[str]:
        """List the catalogue file names of published batch releases, newest first.

        With a nonempty `current` tag, the list must already include it.
        """
        published = [
            release
            for release in self.all()
            if release["prerelease"]
            and not release["draft"]
            and TAG.fullmatch(release["tag_name"])
        ]
        published.sort(
            key=lambda r: (
                r["published_at"] is not None,
                r["published_at"] or "",
                r["id"],
            ),
            reverse=True,
        )
        names = [release["tag_name"] + ".json" for release in published]
        if current and current + ".json" not in names:
            raise NotYet
        return names


def release_title(catalog: Path, tag: str) -> str:
    """Compute the release title with the companion's own `releaseTitle`."""
    module = ROOT / "web/certificates/batch-display.mjs"
    return subprocess.run(
        [
            "node",
            "--input-type=module",
            "-e",
            RELEASE_TITLE,
            str(module),
            str(catalog),
            tag,
        ],
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    ).stdout.removesuffix("\n")


def publish_release(tag: str, export_dir: Path, gh: Runner = run_gh) -> None:
    """Upload a batch export to a draft prerelease, verify it, then publish it."""
    if not TAG.fullmatch(tag):
        raise SystemExit(1)
    for name in REPLAY_ASSETS:
        if not (export_dir / name).is_file() or (export_dir / name).stat().st_size == 0:
            raise SystemExit(1)
    assets = sorted(
        path for path in export_dir.iterdir() if not path.name.startswith(".")
    )
    if len(assets) > MAX_ASSETS:
        raise SystemExit(
            "GitHub allows 1,000 assets per release. Rerun with a smaller count and use "
            "offsets for subsequent slices."
        )
    if not all(asset.is_file() and not asset.is_symlink() for asset in assets):
        raise SystemExit(1)

    repository = environment("GITHUB_REPOSITORY")
    sha = environment("GITHUB_SHA")
    releases = Releases(repository, gh)
    release = releases.find(tag)
    title = release_title(export_dir / "catalog.json", tag)
    if release is None:
        run_url = (
            f"{environment('GITHUB_SERVER_URL')}/{repository}/actions/runs/"
            f"{environment('GITHUB_RUN_ID')}"
        )
        release = json.loads(
            gh(
                [
                    "api",
                    "--method",
                    "POST",
                    f"repos/{repository}/releases",
                    "-f",
                    f"tag_name={tag}",
                    "-f",
                    f"target_commitish={sha}",
                    "-F",
                    "draft=true",
                    "-F",
                    "prerelease=true",
                    "-f",
                    "make_latest=false",
                    "-f",
                    f"name={title}",
                    "-f",
                    f"body=Audited Lean certificates with signed replay records from {run_url}.",
                ]
            )
        )
    release_id = release.get("id")
    if (
        release.get("tag_name") != tag
        or release.get("target_commitish") != sha
        or release.get("prerelease") is not True
        or type(release_id) is not int
    ):
        raise SystemExit(f"{tag} is not a prerelease of {sha}")
    if release.get("draft") is False:
        retry(lambda: releases.verify_replay_assets(release_id, export_dir))
        print(f"{tag} is already published.")
        return
    # Replacement is allowed only before publication, for retries after an interrupted
    # upload. `gh release upload` resolves drafts by tag, so wait for its listing to
    # see this exact draft.
    retry(lambda: releases.draft_visible(tag, release_id))
    gh(
        [
            "release",
            "upload",
            tag,
            "--repo",
            repository,
            "--clobber",
            *map(str, assets),
        ]
    )
    retry(lambda: releases.verify_replay_assets(release_id, export_dir))
    gh(
        [
            "api",
            "--method",
            "PATCH",
            f"repos/{repository}/releases/{release_id}",
            "-F",
            "draft=false",
            "-f",
            f"name={title}",
            "-f",
            "make_latest=false",
            "--silent",
        ]
    )


def assemble_site(
    tag: str, site_dir: Path, gh: Runner = run_gh, *, snapshot: Path | None = None
) -> None:
    """Assemble the Pages companion with the catalogues of published batch releases."""
    revision = environment("GITHUB_SHA")
    repository = environment("GITHUB_REPOSITORY")
    source = (ROOT / "web/certificates").resolve()
    # A destination inside the source would be copied into itself, one level deeper
    # on every run. Check before anything is created.
    if site_dir.resolve().is_relative_to(source):
        raise SystemExit(f"The site directory {site_dir} must be outside {source}")
    if not REVISION.fullmatch(revision):
        raise SystemExit("Invalid companion source revision")
    reports = {}
    for name in STAMPED_REPORTS:
        try:
            reports[name] = json.loads((source / name).read_text(encoding="utf-8"))
        except FileNotFoundError as error:
            raise SystemExit(f"Missing {name}; run make certificate-reports") from error
    (site_dir / "catalogs").mkdir(parents=True, exist_ok=True)
    shutil.copytree(source, site_dir, symlinks=True, dirs_exist_ok=True)
    for name, report in reports.items():
        stamped = {**report, "git_revision": revision}
        (site_dir / name).write_text(
            json.dumps(stamped, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
    names = retry(lambda: Releases(repository, gh).published_catalog_index(tag))
    (site_dir / "catalogs/index.json").write_text(json.dumps(names, indent=2) + "\n")
    for name in names:
        gh(
            [
                "release",
                "download",
                name.removesuffix(".json"),
                "--repo",
                repository,
                "--pattern",
                "catalog.json",
                "--output",
                str(site_dir / "catalogs" / name),
            ]
        )
    if snapshot is not None:
        install_snapshot(site_dir, snapshot)


def release(
    tag: Annotated[str, typer.Argument(help="The release tag, ec-certificates-RUN-N.")],
    export_dir: Annotated[
        Path, typer.Argument(help="The batch export: catalogue, witnesses, provenance.")
    ],
) -> None:
    """Publish a signed batch export as a GitHub prerelease."""
    checkout()
    publish_release(tag, export_dir)


def site(
    tag: Annotated[
        str,
        typer.Argument(
            help="A release tag the index must already list, or empty for none."
        ),
    ],
    site_dir: Annotated[Path, typer.Argument(help="The directory to assemble.")],
    snapshot_archive: Annotated[
        Path | None, typer.Option(help="Exported witness catalogue ZIP.")
    ] = None,
    snapshot_sha256: Annotated[
        str | None, typer.Option(help="Expected SHA-256 of the exported ZIP.")
    ] = None,
) -> None:
    """Assemble the Pages companion from web/certificates and published catalogues."""
    checkout()
    if snapshot_sha256 is not None and (
        snapshot_archive is None
        or not SHA256.fullmatch(snapshot_sha256)
        or file_sha256(snapshot_archive) != snapshot_sha256
    ):
        raise typer.BadParameter(
            "The snapshot archive must match the supplied SHA-256."
        )
    assemble_site(tag, site_dir, snapshot=snapshot_archive)
