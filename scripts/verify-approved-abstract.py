#!/usr/bin/env python3
"""Guard the owner-approved abstract; change the digest only with explicit owner approval."""
from pathlib import Path
import hashlib
import re

paper = Path(__file__).resolve().parents[1] / "paper/main.tex"
abstract = re.search(r"\\begin\{abstract\}.*?\\end\{abstract\}", paper.read_text(), re.S)
assert abstract is not None, "Missing abstract"
assert hashlib.sha256(abstract.group().encode()).hexdigest() == "ea481d7802ae0df3eaf7f5eaac06145a83e78222fefa85f1b87eb72604a60015", "Owner-approved abstract changed"
print("Owner-approved abstract is unchanged.")
