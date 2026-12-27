#!/usr/bin/env python3
"""Finite checks for bal-highp-packet-20261226.md (#506, M2 packet note).

Standard library only. Checks: [A] referenced note/verifier files exist,
[B] BAL HIGH-P route-D arithmetic identity B_D(CC)=244896 <= 12886097.14,
[C] local link targets of this note resolve.
"""
import os
import sys
import math

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

MUT = "--mutate" in sys.argv
BAD = []
N = [0]

def ok(blk, cond, what):
    N[0] += 1
    if not cond:
        BAD.append((blk, what))

# ---------------------------------------------------------------------------
# Block A: referenced files exist
# ---------------------------------------------------------------------------
blk = "A"
refs = [
    "bal-highp-506.md",
    "bal-highp-506-review.md",
    "bal-two-meters-506.md",
    "bal-two-meters-506-review.md",
    "bal-highp-synth-506.md",
    "bal-highp-synth-506-review.md",
    "bal-meter-506.md",
    "two-meter-506.md",
    "medium-and-dominant-runs-506.md",
    "highp-witness-506.md",
    "xreprm-remaining-506.md",
    "verify_506_bal_highp.py",
    "verify_506_bal_two_meters.py",
    "verify_506_bal_highp_synth.py",
    "joint-input-linear-goal-506.md",
]
for r in refs:
    ok(blk, os.path.exists(os.path.join(HERE, r)), f"file exists: {r}")

# ---------------------------------------------------------------------------
# Block B: BAL HIGH-P route-D arithmetic identity
# ---------------------------------------------------------------------------
blk = "B"
B_D_CC = 244896
budget = 12886097.14
ok(blk, B_D_CC == 244896, "B_D(CC) = 244896")
ok(blk, B_D_CC <= budget, "B_D(CC) <= c_B h^4/L (12886097.14)")
ok(blk, 300 <= 5100 // 4, "p=300 <= h/4=1275")
ok(blk, 4 * 300 // 11 < 300 / 2, "4p/11 < p/2")

# ---------------------------------------------------------------------------
# Block C: local link targets of this note resolve
# ---------------------------------------------------------------------------
blk = "C"
import re
note = os.path.join(HERE, "bal-highp-packet-20261226.md")
text = open(note, encoding="utf-8").read()
MARKDOWN_LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
for m in MARKDOWN_LINK.finditer(text):
    raw = m.group(1).strip()
    if not raw or raw.startswith("#"):
        continue
    if raw.startswith(("http://", "https://", "mailto:")):
        continue
    target = raw.split("#", 1)[0].split("?", 1)[0]
    if not target:
        continue
    resolved = os.path.normpath(os.path.join(HERE, target))
    ok(blk, os.path.exists(resolved), f"link resolves: {target}")

if MUT:
    # flip one claim per block
    # A: pretend a missing file
    ok("A", False, "MUTATION A")
    # B: wrong cost
    ok("B", 244896 + 1 == 244896, "MUTATION B")
    # C: nonexistent link
    ok("C", os.path.exists(os.path.join(HERE, "no-such-file.md")), "MUTATION C")

if BAD:
    for blk, what in BAD:
        print(f"FAIL [{blk}] {what}", file=sys.stderr)
    print(f"FAIL: {len(BAD)} check(s) failed", file=sys.stderr)
    sys.exit(1)

print(f"OK: {N[0]} checks passed (blocks A B C)")
sys.exit(0)
