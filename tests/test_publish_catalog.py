"""Tests for publishing batch releases and assembling the Pages companion."""

from __future__ import annotations

import hashlib
import json
import tracemalloc
from pathlib import Path
from typing import Any

import pytest

from verified_lmfdb.reports import publish_catalog
from verified_lmfdb.reports.publish_catalog import (
    REPLAY_ASSETS,
    Releases,
    assemble_site,
    publish_release,
)

REPO = "owner/repo"
SHA = "a" * 40
TAG = "ec-certificates-7-1"


class FakeGitHub:
    """Answer the `gh` calls the commands make, and record them."""

    def __init__(self, releases: list[dict[str, Any]]) -> None:
        self.releases = releases
        self.assets: dict[int, list[dict[str, Any]]] = {}
        self.calls: list[list[str]] = []

    def __call__(self, args: list[str]) -> str:
        self.calls.append(args)
        if args[:3] == ["api", "--paginate", "--slurp"]:
            path = args[3]
            if path.startswith(f"repos/{REPO}/releases?"):
                return json.dumps([self.releases])
            release_id = int(path.split("/")[4])
            return json.dumps([self.assets.get(release_id, [])])
        if args[:3] == ["api", "--method", "POST"]:
            release = {
                "id": 41,
                "tag_name": TAG,
                "target_commitish": SHA,
                "prerelease": True,
                "draft": True,
                "published_at": None,
            }
            self.releases.append(release)
            return json.dumps(release)
        if args[:2] == ["release", "upload"]:
            files = [Path(arg) for arg in args[6:]]
            self.assets[41] = [
                {
                    "name": file.name,
                    "state": "uploaded",
                    "digest": "sha256:" + hashlib.sha256(file.read_bytes()).hexdigest(),
                }
                for file in files
            ]
            return ""
        if args[:3] == ["api", "--method", "PATCH"]:
            self.releases[-1]["draft"] = False
            return ""
        if args[:2] == ["release", "download"]:
            output = Path(args[args.index("--output") + 1])
            output.write_text(json.dumps({"tag": args[2]}))
            return ""
        raise AssertionError(f"unexpected gh call: {args}")


@pytest.fixture(autouse=True)
def github_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", REPO)
    monkeypatch.setenv("GITHUB_SHA", SHA)
    monkeypatch.setenv("GITHUB_SERVER_URL", "https://github.com")
    monkeypatch.setenv("GITHUB_RUN_ID", "7")
    monkeypatch.setattr(publish_catalog.time, "sleep", lambda _seconds: None)
    monkeypatch.setattr(publish_catalog, "release_title", lambda _path, tag: tag)


def published(number: int, day: int) -> dict[str, Any]:
    return {
        "id": number,
        "tag_name": f"ec-certificates-{number}-1",
        "prerelease": True,
        "draft": False,
        "published_at": f"2026-01-{day:02d}T00:00:00Z",
    }


def test_index_lists_published_batch_releases_newest_first() -> None:
    gh = FakeGitHub(
        [
            published(1, 1),
            published(2, 3),
            {**published(3, 2), "draft": True},
            {**published(4, 4), "tag_name": "v1.0"},
        ]
    )
    releases = Releases(REPO, gh)
    assert releases.published_catalog_index("") == [
        "ec-certificates-2-1.json",
        "ec-certificates-1-1.json",
    ]


def test_index_waits_for_the_current_release() -> None:
    gh = FakeGitHub([published(1, 1)])
    with pytest.raises(SystemExit) as raised:
        publish_catalog.retry(lambda: Releases(REPO, gh).published_catalog_index(TAG))
    assert raised.value.code == 1
    assert len(gh.calls) == len(publish_catalog.RETRY_DELAYS) + 1


@pytest.fixture
def report_source(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    checkout = tmp_path / "checkout"
    source = checkout / "web/certificates"
    source.mkdir(parents=True)
    (source / "index.html").write_text("page\n")
    for name in publish_catalog.STAMPED_REPORTS:
        (source / name).write_text(json.dumps({"report": name}))
    monkeypatch.setattr(publish_catalog, "ROOT", checkout)
    return source


def test_site_stamps_reports_and_downloads_published_catalogs(
    tmp_path: Path, report_source: Path
) -> None:
    gh = FakeGitHub([published(1, 1), published(2, 3)])
    site = tmp_path / "site"
    assemble_site("", site, gh)
    for name in publish_catalog.STAMPED_REPORTS:
        generated = json.loads((report_source / name).read_text())
        assert json.loads((site / name).read_text()) == {
            **generated,
            "git_revision": SHA,
        }
    index = json.loads((site / "catalogs/index.json").read_text())
    assert index == ["ec-certificates-2-1.json", "ec-certificates-1-1.json"]
    for name in index:
        tag = name.removesuffix(".json")
        assert json.loads((site / "catalogs" / name).read_text()) == {"tag": tag}


def test_site_rejects_an_invalid_revision(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_SHA", "main")
    with pytest.raises(SystemExit, match="Invalid companion source revision"):
        assemble_site("", tmp_path, FakeGitHub([]))


def export(directory: Path) -> Path:
    directory.mkdir()
    for name in REPLAY_ASSETS:
        (directory / name).write_text(f"{name} contents\n")
    return directory


def test_release_uploads_verifies_then_publishes(tmp_path: Path) -> None:
    gh = FakeGitHub([])
    publish_release(TAG, export(tmp_path / "export"), gh)
    kinds = [call[:3] for call in gh.calls if call[:2] != ["api", "--paginate"]]
    assert kinds == [
        ["api", "--method", "POST"],
        ["release", "upload", TAG],
        ["api", "--method", "PATCH"],
    ]
    assert gh.releases[-1]["draft"] is False


def test_published_release_is_only_verified(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    gh = FakeGitHub([])
    directory = export(tmp_path / "export")
    publish_release(TAG, directory, gh)
    gh.calls.clear()
    publish_release(TAG, directory, gh)
    assert all(call[:2] == ["api", "--paginate"] for call in gh.calls)
    assert f"{TAG} is already published." in capsys.readouterr().out


def test_release_with_a_changed_asset_is_not_published(tmp_path: Path) -> None:
    gh = FakeGitHub([])
    directory = export(tmp_path / "export")
    publish_release(TAG, directory, gh)
    gh.releases[-1]["draft"] = True
    real_upload = gh.__call__

    def stale_upload(args: list[str]) -> str:
        output = real_upload(args)
        if args[:2] == ["release", "upload"]:
            gh.assets[41][0]["digest"] = "sha256:" + "0" * 64
        return output

    with pytest.raises(SystemExit):
        publish_release(TAG, directory, stale_upload)
    assert gh.releases[-1]["draft"] is True


@pytest.mark.parametrize(
    "tag", ["latest", "ec-certificates-7", "ec-certificates-7-1-extra"]
)
def test_release_rejects_other_tags(tmp_path: Path, tag: str) -> None:
    with pytest.raises(SystemExit):
        publish_release(tag, export(tmp_path / "export"), FakeGitHub([]))


def test_release_rejects_a_missing_asset(tmp_path: Path) -> None:
    directory = export(tmp_path / "export")
    (directory / "provenance.sigstore.json").write_text("")
    with pytest.raises(SystemExit):
        publish_release(TAG, directory, FakeGitHub([]))


def test_asset_digests_are_streamed(tmp_path: Path) -> None:
    large = 24 << 20
    for name in REPLAY_ASSETS:
        (tmp_path / name).write_bytes(b"x" * (large if name.endswith(".gz") else 10))
    assets = [
        {
            "name": name,
            "state": "uploaded",
            "digest": "sha256:"
            + hashlib.sha256((tmp_path / name).read_bytes()).hexdigest(),
        }
        for name in REPLAY_ASSETS
    ]
    releases = Releases(REPO, lambda _args: json.dumps([assets]))
    tracemalloc.start()
    try:
        releases.verify_replay_assets(41, tmp_path)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert peak < large // 8


@pytest.mark.parametrize("inside", ["", "preview", "preview/nested"])
def test_site_refuses_a_destination_inside_the_source(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, inside: str
) -> None:
    source = tmp_path / "checkout/web/certificates"
    source.mkdir(parents=True)
    (source / "index.html").write_text("page\n")
    monkeypatch.setattr(publish_catalog, "ROOT", tmp_path / "checkout")
    site = source / inside if inside else source
    with pytest.raises(SystemExit, match="must be outside"):
        assemble_site("", site, FakeGitHub([]))
    assert sorted(p.name for p in source.iterdir()) == ["index.html"]


def test_site_requires_a_generated_report_in_the_source(
    tmp_path: Path, report_source: Path
) -> None:
    name = publish_catalog.STAMPED_REPORTS[0]
    (report_source / name).unlink()
    site = tmp_path / "site"
    site.mkdir()
    (site / name).write_text("{}")
    with pytest.raises(SystemExit, match="run make certificate-reports"):
        assemble_site("", site, FakeGitHub([]))


@pytest.mark.usefixtures("report_source")
def test_site_accepts_a_destination_beside_the_checkout(tmp_path: Path) -> None:
    # As in the Pages workflow, which assembles into $RUNNER_TEMP.
    site = tmp_path / "runner-temp/ec-site"
    assemble_site("", site, FakeGitHub([]))
    assert (site / "index.html").is_file()
    assert (site / "catalogs/index.json").read_text() == "[]\n"
