"""Source-text helpers for the manuscript's TeX checks."""

import re

COMMENT = re.compile(r"(?<!\\)((?:\\\\)*)%[^\n]*")


def strip_comments(source: str) -> str:
    """Drop line comments, preserving escaped percent signs and line numbers."""
    return COMMENT.sub(r"\1", source)
