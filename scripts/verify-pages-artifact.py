#!/usr/bin/env python3
"""Verify the uploaded Pages tar against the static checksums and paper build."""
from __future__ import annotations

import argparse
from hashlib import file_digest
from pathlib import Path
import re
import tarfile

PAPER_FILES = {
    "assemblyp1-white-paper.pdf": "main.pdf",
    "assemblyp1-arxiv-source.zip": "assemblyp1-arxiv-source.zip",
    "assemblyp1-white-paper.json": "assemblyp1-white-paper.json",
}


def verify(archive: Path, manifest: Path, paper: Path) -> int:
    expected = {}
    for line in manifest.read_text(encoding="utf-8").split("\n"):
        if not line:
            continue
        digest, separator, name = line.partition("  ")
        if not separator or not name or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid Pages checksum entry: {line!r}")
        if name in expected or name in PAPER_FILES:
            raise ValueError(f"Duplicate or reserved Pages checksum entry: {name!r}")
        expected[name] = digest

    if not expected:
        raise ValueError("Empty Pages checksum manifest")
    for name, source in PAPER_FILES.items():
        with (paper / source).open("rb") as file:
            expected[name] = file_digest(file, "sha256").hexdigest()

    count = len(expected)
    with tarfile.open(archive, "r|") as contents:
        for member in contents:
            # upload-pages-artifact archives the site from ".", with links dereferenced.
            if member.isdir():
                continue
            name = member.name.removeprefix("./")
            if not member.isfile():
                raise ValueError(f"Pages archive member is not a regular file: {name!r}")
            digest = expected.pop(name, None)
            if digest is None:
                raise ValueError(f"Unexpected or duplicate file in Pages archive: {name!r}")
            with contents.extractfile(member) as file:
                actual = file_digest(file, "sha256").hexdigest()
            if actual != digest:
                raise ValueError(f"Pages archive SHA-256 mismatch for {name!r}: {actual}, expected {digest}")

    if expected:
        raise ValueError("Files missing from Pages archive: " + ", ".join(map(repr, sorted(expected))))
    return count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("paper", type=Path)
    args = parser.parse_args()
    try:
        count = verify(args.archive, args.manifest, args.paper)
    except (OSError, ValueError, tarfile.TarError) as error:
        parser.exit(1, f"Pages archive verification failed: {error}\n")
    print(f"Verified {count} files in the uploaded Pages archive.")


if __name__ == "__main__":
    main()
