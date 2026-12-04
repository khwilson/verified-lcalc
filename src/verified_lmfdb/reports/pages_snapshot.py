"""Install a verified catalogue extract into the assembled Pages companion."""

import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

from verified_lmfdb.produce.pages_snapshot import CHUNK_SIZE, LABEL, MAX_CURVES, SCHEMA

# Published site limit, not the larger limit for compressed deployment artifacts.
PAGES_BYTES = 1_000_000_000
SHA256 = re.compile(r"[0-9a-f]{64}")


def require_site_budget(site: Path, additional: int = 0) -> None:
    """Check the size of the complete uncompressed Pages site."""
    size = sum(path.stat().st_size for path in site.rglob("*") if path.is_file())
    if size + additional > PAGES_BYTES:
        raise ValueError("The assembled companion exceeds the 1 GB GitHub Pages limit")


def install_snapshot(site: Path, archive_path: Path) -> None:
    """Unpack only the expected data files after validating names, sizes and hashes."""
    with ZipFile(archive_path) as archive:
        entries = archive.infolist()
        names = {entry.filename for entry in entries}
        if (
            len(entries) != len(names)
            or len(entries) > 3 * MAX_CURVES + MAX_CURVES // CHUNK_SIZE + 2
        ):
            raise ValueError("Unexpected catalogue archive entries")
        require_site_budget(site, sum(entry.file_size for entry in entries))
        raw_manifest = archive.read("manifest.json")
        manifest = json.loads(raw_manifest)
        labels = manifest["labels"]
        if (
            manifest["schema"] != SCHEMA
            or not isinstance(labels, list)
            or manifest["count"] != len(labels)
            or len(labels) > MAX_CURVES
            or not all(
                isinstance(label, str) and re.fullmatch(LABEL, label)
                for label in labels
            )
            or len(set(labels)) != len(labels)
        ):
            raise ValueError("Invalid catalogue manifest")
        required = {"index.json"} | {
            f"curves/{label}/{name}"
            for label in labels
            for name in ("detail.json", "audit.json")
        }
        required.update(
            f"search/{i:04d}.json" for i, _ in enumerate(labels[::CHUNK_SIZE])
        )
        optional = {f"curves/{label}/witness.json" for label in labels}
        files = manifest["files"]
        if (
            set(files) | {"manifest.json"} != names
            or not required <= files.keys() <= required | optional
        ):
            raise ValueError("The catalogue archive does not match its manifest")
        data_dir = site / "witness-data"
        data_dir.mkdir()
        for name, expected in files.items():
            info = archive.getinfo(name)
            if info.file_size != expected["size"] or not SHA256.fullmatch(
                expected["sha256"]
            ):
                raise ValueError(f"Incorrect size or checksum for {name}")
            digest = hashlib.sha256()
            path = data_dir / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(info) as source, path.open("wb") as output:
                while chunk := source.read(1024 * 1024):
                    digest.update(chunk)
                    output.write(chunk)
            if digest.hexdigest() != expected["sha256"]:
                raise ValueError(f"Catalogue archive checksum mismatch for {name}")
        (data_dir / "manifest.json").write_bytes(raw_manifest)

    (site / "index.html").replace(site / "published.html")
    for name, source in (
        ("index.html", "local.html"),
        ("witness.html", "witness.html"),
    ):
        page = (site / source).read_text(encoding="utf-8")
        page = page.replace(
            '<html lang="en">', '<html lang="en" data-catalogue-source="snapshot">', 1
        )
        (site / name).write_text(page, encoding="utf-8")
    require_site_budget(site)
