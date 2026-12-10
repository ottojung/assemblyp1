"""Source-text helpers for the manuscript's TeX checks."""

from collections.abc import Iterator
import re

COMMENT = re.compile(r"(?<!\\)((?:\\\\)*)%[^\n]*")
ROW_START = re.compile(r"^\\addlinespace(?:\[[^\n]*\])?[ \t]*(?:\n|$)", re.M)
ROW_END = re.compile(r"\\\\[ \t]*$", re.M)
STATUS_CELL = re.compile(r"^&[ \t]+", re.M)


def strip_comments(source: str) -> str:
    """Drop line comments, preserving escaped percent signs and line numbers."""
    return COMMENT.sub(r"\1", source)


def ledger_rows(table: str) -> Iterator[tuple[str, str]]:
    """Yield the statement and status cells of each marked ledger result."""
    for block in ROW_START.split(table)[1:]:
        end = ROW_END.search(block)
        if end is None:
            raise ValueError(f"Unterminated verification-table row: {block[:100]}")
        row = block[:end.start()]
        separator = STATUS_CELL.search(row)
        if separator is None:
            raise ValueError(f"Missing status cell in verification-table row: {row[:100]}")
        yield row[:separator.start()], row[separator.end():]
