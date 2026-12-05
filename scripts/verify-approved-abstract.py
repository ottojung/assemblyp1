#!/usr/bin/env python3
"""Guard the owner-approved abstract; change the digest only with explicit owner approval."""
from pathlib import Path
import hashlib
import re

paper = Path(__file__).resolve().parents[1] / "paper/main.tex"
abstract = re.search(r"\\begin\{abstract\}.*?\\end\{abstract\}", paper.read_text(), re.S)
assert abstract is not None, "Missing abstract"
assert hashlib.sha256(abstract.group().encode()).hexdigest() == "f90648c41e6a8774806711ccdcbdd14066f53776ea0ec7b29727b889c255c9e9", "Owner-approved abstract changed"
print("Owner-approved abstract is unchanged.")
