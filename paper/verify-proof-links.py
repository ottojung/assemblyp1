#!/usr/bin/env python3
"""Verify that every frozen Lean source link actually occurs in a built PDF."""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
from pathlib import Path

PREFIX = "https://github.com/ottojung/assemblyp1/blob/"
PATTERN = re.compile(re.escape(PREFIX) + r"[0-9a-f]{40}/AssemblyP1/[A-Za-z0-9_/]+\.lean#L[1-9][0-9]*")


def pdf_urls(path: Path) -> set[str]:
    if shutil.which("pdfinfo"):
        output = subprocess.check_output(["pdfinfo", "-url", str(path)], text=True)
        return set(re.findall(re.escape(PREFIX) + r"\S+", output))
    # Convenient local alternative; CI uses Poppler.
    import pymupdf
    with pymupdf.open(path) as doc:
        return {link["uri"] for page in doc for link in page.get_links()
                if link.get("uri", "").startswith(PREFIX)}


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("pdf", type=Path)
    args = p.parse_args()
    frozen = args.source.read_text(encoding="utf-8")
    expected = {url.replace(r"\#", "#") for url in re.findall(r"\\href\{([^}]+)\}", frozen)}
    if not expected or any(not PATTERN.fullmatch(url) for url in expected):
        raise ValueError("Invalid or absent frozen source links")
    actual = pdf_urls(args.pdf)
    if expected != actual:
        raise ValueError(f"Missing links: {sorted(expected-actual)}; unexpected links: {sorted(actual-expected)}")
    print(f"{args.pdf}: all {len(expected)} commit-pinned declaration links present")


if __name__ == "__main__":
    main()
