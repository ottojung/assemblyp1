#!/usr/bin/env python3
"""Guard the owner-approved abstract; change the digest only with explicit owner approval."""
from pathlib import Path
import hashlib
import re

paper = Path(__file__).resolve().parents[1] / "paper/main.tex"
abstract = re.search(r"\\begin\{abstract\}.*?\\end\{abstract\}", paper.read_text(), re.S)
assert abstract is not None, "Missing abstract"
assert hashlib.sha256(abstract.group().encode()).hexdigest() == "62970cde9e5d316c68ba29fdaeee0e9a99d2cc59bb0be466507f85c2eab877aa", "Owner-approved abstract changed"
print("Owner-approved abstract is unchanged.")
