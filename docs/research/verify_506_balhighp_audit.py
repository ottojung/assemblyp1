#!/usr/bin/env python3
"""Finite checks for balhighp-506-audit.md (#506, M2 audit).

Standard library only. Checks: [A] referenced files exist; [B] the audited
packet verifier passes; [C] the audit note carries a PASS verdict and all of
its local links resolve.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

MUT = "--mutate" in sys.argv
BAD = []
N = [0]


def ok(blk, cond, what):
    N[0] += 1
    if not cond:
        BAD.append((blk, what))


# Block A: referenced files exist
blk = "A"
refs = [
    "balhighp-506-audit.md",
    "bal-highp-packet-20261226.md",
    "verify_506_bal_highp_packet.py",
    "joint-input-linear-goal-506.md",
    "bal-highp-506.md",
    "bal-two-meters-506.md",
]
for r in refs:
    ok(blk, os.path.exists(os.path.join(HERE, r)), "file exists: " + r)

# Block B: audited packet verifier passes
blk = "B"
if MUT:
    ok(blk, False, "MUTATION B")
else:
    r = subprocess.run(
        [sys.executable, "-I", os.path.join(HERE, "verify_506_bal_highp_packet.py")],
        capture_output=True,
        text=True,
    )
    ok(blk, r.returncode == 0, "verify_506_bal_highp_packet.py passes")

# Block C: audit note verdict + local links
blk = "C"
note = os.path.join(HERE, "balhighp-506-audit.md")
text = open(note, encoding="utf-8").read()
ok(blk, "PASS (no repairs needed)" in text, "audit verdict PASS present")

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
    ok(blk, os.path.exists(resolved), "link resolves: " + target)

if MUT:
    ok("A", False, "MUTATION A")
    ok("C", os.path.exists(os.path.join(HERE, "no-such-file.md")), "MUTATION C")

if BAD:
    for blk, what in BAD:
        print("FAIL [" + blk + "] " + what, file=sys.stderr)
    print("FAIL: " + str(len(BAD)) + " check(s) failed", file=sys.stderr)
    sys.exit(1)

print("OK: " + str(N[0]) + " checks passed (blocks A B C)")
sys.exit(0)
