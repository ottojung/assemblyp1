#!/usr/bin/env python3
"""Audit verifier for packet-m2-opt-noisy-506 correction (s51, #506 M2).

Checks the audited branch's note/LEDGER correction claims, scope lock,
reference resolution, and reproduces the referenced verifiers.

Run from the repository root:
    python3 docs/research/verify_packet_m2_opt_noisy_audit.py
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BRANCH = "origin/packet-506-m2-opt-noisy-s51"
BASE = "8915e1e12a2dd5078d3d6ade153885ae18f19a9e"

checks = 0


def chk(cond: bool, msg: str) -> None:
    global checks
    checks += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def git(*args: str) -> str:
    r = subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True)
    return r.stdout


def show(ref: str) -> str:
    return git("show", f"{BRANCH}:{ref}")


# ---- branch shape ----
tip = git("rev-parse", BRANCH).strip()
chk(tip == "50a9839181670307dedb096767ff589f9d54344d", f"tip is {tip}")
merge_base = git("merge-base", "origin/optimal-noisy", BRANCH).strip()
chk(merge_base == BASE, f"merge-base {merge_base}")

names = git("diff", "--name-only", f"{BASE}..{BRANCH}").strip().splitlines()
chk(names == ["LEDGER", "docs/research/packet-m2-opt-noisy-506.md"], f"diff names {names}")

# ---- note/ledger content ----
note = show("docs/research/packet-m2-opt-noisy-506.md")
ledger = show("LEDGER")
for name, text in [("note", note), ("ledger", ledger)]:
    low = text.lower()
    chk("epsilon=1/20" in low or "1/20" in text, f"{name} mentions 1/20")
    chk("milestone 2 remains open" in low or "no closure claim" in low, f"{name} marks M2 open")
    chk("no 5% noise upper bound or algorithm" in low or "no algorithm" in low, f"{name} disclaims algorithm/upper bound")
    chk("no closure claim" in low or "not yet discovered" in low or "open" in low, f"{name} has no closure claim")
    # no forbidden overclaims
    for bad in ["milestone 2 is complete", "milestone 2 closed", "closes milestone 2", "general lower bound proved"]:
        chk(bad not in low, f"{name} contains forbidden claim: {bad}")
    # scope lock anchors
    chk("docs/research/joint-input-linear-goal-506.md" in text, f"{name} references scope lock")
    chk("8915e1e12" in text, f"{name} records base 8915e1e12")
    chk("packet-506-m2-opt-noisy-s51" in text, f"{name} records branch name")

# correction: rational recomputation attributed to review verifier, not packet verifier
chk("Exact rational recomputation in verify_506_noisy5_review.py" in note,
     "note attributes rational recomputation to verify_506_noisy5_review.py")
chk("verify_506_noisy5_review.py (passes: 1495 checks" in ledger,
     "ledger records 1495-check review verifier")
chk("verify_packet_m2_opt_noisy.py (passes: 50 structural/source checks" in note,
     "note records 50 structural/source checks for packet verifier")
chk("verify_packet_m2_opt_noisy.py (passes: 50 structural/source checks" in ledger,
     "ledger records 50 structural/source checks for packet verifier")
# the old wrong attribution should not appear
chk("Exact rational recomputation in verify_packet_m2_opt_noisy.py" not in note,
     "note no longer attributes rational recomputation to packet verifier")

# ---- referenced files exist on branch ----
for ref in [
    "docs/research/packet-m2-opt-noisy-506.md",
    "docs/research/verify_packet_m2_opt_noisy.py",
    "docs/research/verify_506_noisy5_review.py",
    "docs/research/joint-input-linear-goal-506.md",
    "AssemblyP1/Noisy5ChannelAlgebra.lean",
    "AssemblyP1/Noisy5AdjacentLower.lean",
    "AssemblyP1.lean",
    "LEDGER",
]:
    git("cat-file", "-e", f"{BRANCH}:{ref}")
    checks += 1

# ---- Lean source sanity (local worktree = optimal-noisy base) ----
chan = (ROOT / "AssemblyP1/Noisy5ChannelAlgebra.lean").read_text(encoding="utf-8")
adj = (ROOT / "AssemblyP1/Noisy5AdjacentLower.lean").read_text(encoding="utf-8")
root = (ROOT / "AssemblyP1.lean").read_text(encoding="utf-8")
for name, text in [("Noisy5ChannelAlgebra", chan), ("Noisy5AdjacentLower", adj), ("AssemblyP1.lean", root)]:
    for w in ("sorry", "admit"):
        chk(not re.search(rf"\b{w}\b", text), f"no {w} in {name}")
thm = lambda s: re.findall(r"(?m)^theorem\s+([^\s{[(]+)", s)
chk(len(thm(chan)) == 16, f"16 channel theorems (got {len(thm(chan))})")
chk(len(thm(adj)) == 25, f"25 adjacent theorems (got {len(thm(adj))})")
for mod in ("AssemblyP1.Noisy5ChannelAlgebra", "AssemblyP1.Noisy5AdjacentLower"):
    chk(f"import {mod}" in root, f"root imports {mod}")
chk("baseChannel (1 / 20)" in chan, "channel targets baseChannel (1/20)")
chk("noisyLaw (1 / 20) S L" in adj, "adjacent uses noisyLaw (1/20)")

# ---- reproduce referenced verifiers ----
for script, expected in [
    ("docs/research/verify_packet_m2_opt_noisy.py", "OK: 50 checks passed"),
    ("docs/research/verify_506_noisy5_review.py", "OK: 1495 checks passed"),
]:
    r = subprocess.run([sys.executable, str(ROOT / script)], cwd=ROOT, capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip()
    chk(r.returncode == 0, f"{script} exited {r.returncode}: {out[-200:]}")
    chk(expected in out, f"{script} output missing {expected!r}: {out[-200:]}")

print(f"PASS: {checks} checks passed")
