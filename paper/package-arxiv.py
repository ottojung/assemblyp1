#!/usr/bin/env python3
"""Create a self-contained, minimal arXiv LaTeX source archive.

Packaging freezes the manuscript and Lean source links at the checked-out
Git commit. Compile the extracted archive with pdfLaTeX + Biber.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from tex_source import strip_comments

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
MAIN = Path("main.tex")
MAIN_INPUTS = (MAIN, Path("preamble.tex"), Path("references.bib"))
LINKS = Path("lean-proof-links.tex")
ARCHIVE_NAME = "assemblyp1-arxiv-source.zip"
INPUT = re.compile(r"\\(?:input|include|addbibresource)\s*\{([^}]+)\}")


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def read_manuscript(revision: str) -> dict[Path, bytes]:
    names = git("ls-tree", "--name-only", "-z", revision, "--", "paper/sections/").decode()
    committed_sections = {
        Path(name).relative_to("paper")
        for name in names.split("\0") if name.endswith(".tex")
    }
    if not committed_sections:
        raise ValueError("No manuscript sections found in the checked-out commit")
    local_sections = {path.relative_to(PAPER) for path in (PAPER / "sections").glob("*.tex")}
    if additions := local_sections - committed_sections:
        raise ValueError("Uncommitted manuscript sections: " + ", ".join(map(str, sorted(additions))))

    inputs = {}
    for relative in (*MAIN_INPUTS, *sorted(committed_sections)):
        source = PAPER / relative
        if not source.is_file() or source.is_symlink():
            raise ValueError(f"Missing or invalid source: {relative}")
        committed = git("cat-file", "blob", f"{revision}:paper/{relative.as_posix()}")
        if source.read_bytes() != committed:
            raise ValueError(f"Uncommitted manuscript input: {relative}")
        inputs[relative] = committed
    return inputs


def validate(inputs: dict[Path, bytes]) -> None:
    for relative, contents in inputs.items():
        text = strip_comments(contents.decode("utf-8"))
        if "build-identity.tex" in text:
            raise ValueError(f"Generated/commit-specific text in {relative}: build-identity.tex")
        for match in INPUT.finditer(text):
            path = Path(match.group(1))
            if not path.suffix:
                path = path.with_suffix(".tex")
            if path not in inputs:
                raise ValueError(f"Unpacked source missing {path} referenced by {relative}")
    main = strip_comments(inputs[MAIN].decode("utf-8"))
    if r"\begin{document}" not in main or r"\end{document}" not in main:
        raise ValueError("main.tex is not a complete manuscript")


def write_archive(target: Path, inputs: dict[Path, bytes]) -> None:
    sections = sorted(path for path in inputs if path.parent == Path("sections"))
    with ZipFile(target, "w") as out:
        for relative in (*MAIN_INPUTS, LINKS, *sections):
            # Stable ZIP metadata makes repeated runs byte-identical.
            member = ZipInfo(relative.as_posix(), date_time=(2026, 1, 1, 0, 0, 0))
            member.compress_type = ZIP_DEFLATED
            member.external_attr = 0o644 << 16
            out.writestr(member, inputs[relative], compress_type=ZIP_DEFLATED)
    with ZipFile(target) as check:
        if check.testzip() is not None:
            raise ValueError("Corrupt arXiv source ZIP")
        if set(check.namelist()) != {path.as_posix() for path in inputs}:
            raise ValueError("Unexpected arXiv ZIP members")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, default=PAPER / ARCHIVE_NAME)
    mode.add_argument("--links-only", action="store_true",
                      help="verify committed manuscript inputs and write only the frozen TeX links")
    mode.add_argument("--stage", type=Path, help="write and extract the verified source ZIP in a build directory")
    parser.add_argument("--revision", help="package this exact Git commit (default: HEAD)")
    options = parser.parse_args()
    revision = options.revision or git("rev-parse", "HEAD").decode().strip()
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        parser.error("--revision must be a full Git commit SHA")
    target = options.output.resolve()
    try:
        inputs = read_manuscript(revision)
        output_directory = options.stage.resolve() if options.stage else target.parent
        output_directory.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".arxiv-", dir=output_directory) as directory:
            generated = Path(directory) / LINKS
            subprocess.run([sys.executable, str(PAPER / "generate-proof-links.py"),
                            "--revision", revision, "--output", str(generated)], check=True)
            inputs[LINKS] = generated.read_bytes()
            validate(inputs)
            if options.links_only:
                generated.replace(PAPER / LINKS)
                return
            archive = Path(directory) / ARCHIVE_NAME
            write_archive(archive, inputs)
            if options.stage is not None:
                with ZipFile(archive) as packaged:
                    packaged.extractall(output_directory)
                archive.replace(output_directory / ARCHIVE_NAME)
                return
            (PAPER / LINKS).write_bytes(inputs[LINKS])
            archive.replace(target)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    print(f"arXiv source: {target} ({len(inputs)} inputs, {target.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
