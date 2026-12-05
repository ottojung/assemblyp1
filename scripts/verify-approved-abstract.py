#!/usr/bin/env python3
"""Guard the owner-approved abstract; change the digest only with explicit owner approval."""
from pathlib import Path
import hashlib
import re

paper = Path(__file__).resolve().parents[1] / "paper/main.tex"
abstract = re.search(r"\\begin\{abstract\}.*?\\end\{abstract\}", paper.read_text(), re.S)
assert abstract is not None, "Missing abstract"
assert hashlib.sha256(abstract.group().encode()).hexdigest() == "e491b2356f401cee5e8f63e776e348b0d8fed0bccd02c9287b738a8649d8b338", "Owner-approved abstract changed"
print("Owner-approved abstract is unchanged.")
