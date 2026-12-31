#!/usr/bin/env python3
"""Finite verifier for the packet-m2-opt-noisy source-selection audit (#506 M2).

Checks the concrete selection claims in
  docs/research/packet-m2-optnoisy-source-selection-audit-506.md

This is audit/selection only. It does NOT claim M2 closure.

Run from repository root:
    python3 -I docs/research/verify_506_packet_m2_optnoisy_source_selection_audit.py
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NOTE = "docs/research/packet-m2-optnoisy-source-selection-audit-506.md"
BASE = "origin/optimal-noisy"
BASE_TIP = "6950bc2d8330e6d2e8afdcc24540fa6d97369f6a"
SRC_83174 = "83174f45633efc9454e0950dc5c13660bc476e15"
SRC_S51 = "50a9839181670307dedb096767ff589f9d54344d"
AUDIT_83174 = "1ff113a0ab4001f35a486f22c2b09ca3673569d5"
AUDIT_S51 = "20ddfc3075206bb1d9f429343528fcd199aa5ec4"
INCORPORATED = "15aa0a047"

checks = 0


def chk(cond: bool, msg: str) -> None:
    global checks
    checks += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def git(*args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=ROOT,
        check=check,
        capture_output=True,
        text=True,
    )


def read(rel: str) -> str:
    p = ROOT / rel
    chk(p.exists(), f"missing file: {rel}")
    return p.read_text(encoding="utf-8")


note = read(NOTE)
low = note.lower()

# --- scope / non-closure markers ---
for needle in [
    "epsilon=1/20",
    "milestone 2",
    "no merge, no m2 closure claim",
    "selection only",
    "no other noise rates",
    "no m2 closure claim",
    "milestone 2 remains open",
    "no 5% algorithm",
    "no 5% upper bound",
]:
    chk(needle in low, f"note missing scope/non-closure marker: {needle}")

for bad in [
    "milestone 2 is complete",
    "milestone 2 closed",
    "closes milestone 2",
    "m2 is complete",
    "algorithm discovered and verified",
]:
    chk(bad not in low, f"note contains forbidden closure claim: {bad}")

# --- required references ---
for ref in [
    "docs/research/joint-input-linear-goal-506.md",
    "docs/research/packet-m2-opt-noisy-506.md",
    "docs/research/verify_packet_m2_opt_noisy.py",
    "docs/research/verify_506_noisy5_review.py",
    SRC_83174[:9],
    SRC_S51[:9],
    AUDIT_83174[:9],
    AUDIT_S51[:9],
    BASE_TIP[:9],
    INCORPORATED,
    "packet-m2-opt-noisy",
    "packet-506-m2-opt-noisy-s51",
]:
    chk(ref in note, f"note missing reference: {ref}")

# --- files mentioned exist on base/worktree ---
for rel in [
    "docs/research/joint-input-linear-goal-506.md",
    "docs/research/packet-m2-opt-noisy-506.md",
    "docs/research/verify_packet_m2_opt_noisy.py",
    "docs/research/verify_506_noisy5_review.py",
    "scripts/check-research-docs.py",
]:
    chk((ROOT / rel).exists(), f"referenced file missing: {rel}")

# --- commits exist ---
for sha, label in [
    (SRC_83174, "source 83174f456"),
    (SRC_S51, "source 50a983918"),
    (AUDIT_83174, "audit 1ff113a0a"),
    (AUDIT_S51, "audit 20ddfc307"),
]:
    r = git("cat-file", "-t", sha, check=False)
    chk(r.returncode == 0 and r.stdout.strip() == "commit", f"{label} commit missing: {sha}")

# --- base is origin/optimal-noisy tip as claimed ---
tip = git("rev-parse", BASE).stdout.strip()
chk(tip == BASE_TIP, f"origin/optimal-noisy tip changed: {tip} != {BASE_TIP}")

# --- 83174f456 already incorporated / empty merge ---
# diff against optimal-noisy for the files it touched is empty
r = git("diff", "--name-only", f"{BASE}..{SRC_83174}", "--",
        "docs/research/packet-m2-opt-noisy-506.md", "docs/research/verify_packet_m2_opt_noisy.py")
chk(r.stdout.strip() == "", f"83174f456 has unexpected diff vs optimal-noisy: {r.stdout!r}")

r = git("merge-tree", "--write-tree", BASE, SRC_83174)
tree = r.stdout.strip().splitlines()[0].strip()
chk(re.fullmatch(r"[0-9a-f]{40}", tree), f"merge-tree did not return tree for 83174f456: {r.stdout!r}")
r = git("diff", "--name-only", BASE, tree)
chk(r.stdout.strip() == "", f"83174f456 merge-tree not empty vs optimal-noisy: {r.stdout!r}")

# --- 50a983918 merges cleanly and yields only note correction + LEDGER ---
r = git("merge-tree", "--write-tree", BASE, SRC_S51)
out_lines = [l for l in r.stdout.splitlines() if l.strip()]
chk(out_lines, "merge-tree produced no output for 50a983918")
tree2 = out_lines[0].strip()
chk(re.fullmatch(r"[0-9a-f]{40}", tree2), f"merge-tree did not return tree for 50a983918: {r.stdout!r}")
# no conflict markers in merge-tree output
chk(not any(line.startswith("CONFLICT") for line in out_lines), f"50a983918 merge-tree reported conflict: {r.stdout!r}")
r = git("diff", "--name-only", BASE, tree2)
names = sorted(l for l in r.stdout.splitlines() if l.strip())
chk(names == ["LEDGER", "docs/research/packet-m2-opt-noisy-506.md"],
     f"50a983918 merge-tree diff unexpected: {names}")

# --- source/audit shape checks ---
# 83174f456 is single-commit packet
r = git("show", "--name-only", "--format=", SRC_83174)
files_83174 = sorted(l for l in r.stdout.splitlines() if l.strip())
chk(files_83174 == ["docs/research/packet-m2-opt-noisy-506.md", "docs/research/verify_packet_m2_opt_noisy.py"],
     f"83174f456 file set unexpected: {files_83174}")

# 50a983918 tip touches LEDGER + note
r = git("show", "--name-only", "--format=", SRC_S51)
files_s51 = sorted(l for l in r.stdout.splitlines() if l.strip())
chk(files_s51 == ["LEDGER", "docs/research/packet-m2-opt-noisy-506.md"],
     f"50a983918 file set unexpected: {files_s51}")

# audit commits have PASS verdicts and M2-open language
for sha, label in [(AUDIT_83174, "83174 audit"), (AUDIT_S51, "s51 audit")]:
    msg = git("show", "-s", "--format=%B", sha).stdout.lower()
    chk("m2" in msg, f"{label} commit message missing M2 marker")
    # read audit note from commit
    r = git("show", f"{sha}:docs/research/packet-m2-opt-noisy-506-audit.md", check=False)
    chk(r.returncode == 0, f"{label} missing audit note")
    audit_low = r.stdout.lower()
    chk("pass" in audit_low, f"{label} note missing PASS")
    chk("m2 remains open" in audit_low or "milestone 2 remains open" in audit_low,
         f"{label} note missing M2-open marker")
    chk("no m2 closure claim" in audit_low or "no closure claim" in audit_low or "does not prove m2" in audit_low,
         f"{label} note missing non-closure marker")

# --- reproduce referenced verifiers ---
for cmd, expected in [
    ([sys.executable, "-I", "docs/research/verify_packet_m2_opt_noisy.py"], "OK: 50 checks passed"),
    ([sys.executable, "-I", "docs/research/verify_506_noisy5_review.py"], "OK: 1495 checks passed"),
]:
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=False)
    out = (proc.stdout or "") + (proc.stderr or "")
    chk(proc.returncode == 0, f"verifier failed: {' '.join(cmd)}\n{out.strip()}")
    chk(expected in out, f"verifier output missing {expected!r}: {out.strip()}")

# --- research docs check ---
proc = subprocess.run(
    [sys.executable, "scripts/check-research-docs.py"],
    cwd=ROOT, capture_output=True, text=True, check=False,
)
out = (proc.stdout or "") + (proc.stderr or "")
chk(proc.returncode == 0, f"check-research-docs.py failed:\n{out.strip()}")

print(f"OK: {checks} checks passed")
