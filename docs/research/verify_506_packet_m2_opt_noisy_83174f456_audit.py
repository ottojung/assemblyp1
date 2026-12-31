#!/usr/bin/env python3
"""Finite verifier for the packet-m2-opt-noisy 83174f456 audit (#506 M2).

Checks the audit note's concrete claims: the two packet files on
origin/optimal-noisy match the source commit 83174f456 content by SHA-256,
scope lock markers, no-closure language, referenced files exist, no
sorry/admit in the named Lean modules, and the packet verifier passes.
Stdlib only.

Run from the repository root:
    python3 -I docs/research/verify_506_packet_m2_opt_noisy_83174f456_audit.py
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "docs/research/packet-m2-opt-noisy-83174f456-audit-506.md"
NOTE = ROOT / "docs/research/packet-m2-opt-noisy-506.md"
PKT_VERIFIER = ROOT / "docs/research/verify_packet_m2_opt_noisy.py"
REVIEW_VERIFIER = ROOT / "docs/research/verify_506_noisy5_review.py"
SCOPE = ROOT / "docs/research/joint-input-linear-goal-506.md"
CHAN = ROOT / "AssemblyP1/Noisy5ChannelAlgebra.lean"
ADJ = ROOT / "AssemblyP1/Noisy5AdjacentLower.lean"
ROOT_LEAN = ROOT / "AssemblyP1.lean"

SOURCE = "83174f45633efc9454e0950dc5c13660bc476e15"
# SHA-256 of the two files as they exist in source commit 83174f456.
EXPECTED = {
    "docs/research/packet-m2-opt-noisy-506.md": "19710f8fb5f2c89ac367b5e23c3c6a23374d27d143f9d4a6119b9f858b2fc56d",
    "docs/research/verify_packet_m2_opt_noisy.py": "39b1fb2fbba481cc5de6d01abe528201a4a59ae9ba5107d78a85c3fa9bb48403",
}

checks = 0


def chk(cond: bool, msg: str) -> None:
    global checks
    checks += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


# ---- audit note structure ----
chk(AUDIT.exists(), "audit note exists")
audit = read(AUDIT)
for needle in [
    "83174f45633efc9454e0950dc5c13660bc476e15",
    "PASS",
    "already covered",
    "NOT merge-needed",
    "epsilon=1/20",
    "No closure claim",
    "M2 remains open",
    "No 5% noise upper bound or algorithm",
    "verify_packet_m2_opt_noisy.py",
    "verify_506_noisy5_review.py",
    "joint-input-linear-goal-506.md",
    "origin/optimal-noisy",
]:
    chk(needle in audit, f"audit note mentions {needle!r}")

# no overclaim words as positive claims
for bad in ["milestone 2 is closed", "M2 is closed", "closes #506", "proves milestone 2"]:
    chk(bad.lower() not in audit.lower(), f"audit note must not claim closure: {bad!r}")

# ---- referenced files exist ----
for p in [NOTE, PKT_VERIFIER, REVIEW_VERIFIER, SCOPE, CHAN, ADJ, ROOT_LEAN]:
    chk(p.exists(), f"referenced file exists: {p.relative_to(ROOT)}")

# ---- source content already on optimal-noisy (byte-identical by hash) ----
for rel, expected in EXPECTED.items():
    got = sha256_text((ROOT / rel).read_text(encoding="utf-8"))
    chk(got == expected, f"{rel} matches source 83174f456 content (sha256 {got})")

# ---- optional git relation check when source object is present ----
r = subprocess.run(["git", "cat-file", "-e", f"{SOURCE}^{{commit}}"], cwd=ROOT, capture_output=True, text=True)
if r.returncode == 0:
    # source commit is not an ancestor of HEAD and HEAD not ancestor of source (divergent)
    def is_ancestor(a: str, b: str) -> bool:
        rr = subprocess.run(["git", "merge-base", "--is-ancestor", a, b], cwd=ROOT, capture_output=True, text=True)
        return rr.returncode == 0

    chk(not is_ancestor(SOURCE, "HEAD"), "source is not ancestor of HEAD (divergent/old branch)")
    chk(not is_ancestor("HEAD", SOURCE), "HEAD is not ancestor of source (divergent/old branch)")
    # and the two files are identical in the source commit tree
    for rel in EXPECTED:
        src = subprocess.run(["git", "show", f"{SOURCE}:{rel}"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
        chk(sha256_text(src) == EXPECTED[rel], f"git show confirms {rel} source hash")

# ---- scope lock markers in packet note ----
note = read(NOTE)
for needle in [
    "epsilon=1/20",
    "No closure claim",
    "milestone 2 remains open",
    "No 5% noise upper bound or algorithm",
    "Feasible5 feasibility or minimax sample complexity",
]:
    chk(needle in note, f"packet note contains scope marker {needle!r}")
chk("N_A <= C * N*(B,L,delta)" in note, "packet note states target bound form")
chk("worst-case word-RAM O(nL)" in note, "packet note states runtime target")

# ---- no sorry/admit in Lean modules ----
for p in [CHAN, ADJ, ROOT_LEAN]:
    txt = read(p)
    for w in ("sorry", "admit"):
        chk(not re.search(rf"\b{w}\b", txt), f"no {w} in {p.name}")

# ---- root imports the two modules ----
root_lean = read(ROOT_LEAN)
for mod in ("AssemblyP1.Noisy5ChannelAlgebra", "AssemblyP1.Noisy5AdjacentLower"):
    chk(f"import {mod}" in root_lean, f"root imports {mod}")

# ---- run the packet verifier ----
r = subprocess.run(
    [sys.executable, "-I", str(PKT_VERIFIER)],
    cwd=ROOT, capture_output=True, text=True,
)
chk(r.returncode == 0, f"packet verifier passes (rc={r.returncode}, stdout={r.stdout.strip()!r}, stderr={r.stderr.strip()!r})")
m = re.search(r"OK: (\d+) checks passed", r.stdout)
chk(m and int(m.group(1)) >= 50, f"packet verifier reports >=50 checks: {r.stdout.strip()!r}")

print(f"OK: {checks} checks passed")
