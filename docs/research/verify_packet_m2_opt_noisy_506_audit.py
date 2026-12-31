#!/usr/bin/env python3
"""Finite audit verifier for packet-m2-opt-noisy-506 (epsilon=1/20, #506 M2).

This is an audit verifier for the packet note/verifier pair:
  - docs/research/packet-m2-opt-noisy-506.md
  - docs/research/verify_packet_m2_opt_noisy.py

It does NOT claim M2 closure. It checks scope lock, non-closure wording,
reference resolution, structural Lean claims, and reproduces the packet
verifier.

Run from repository root:
    python3 -I docs/research/verify_packet_m2_opt_noisy_506_audit.py
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
checks = 0


def chk(cond: bool, msg: str) -> None:
    global checks
    checks += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def read(rel: str) -> str:
    p = ROOT / rel
    chk(p.exists(), f"missing file: {rel}")
    return p.read_text(encoding="utf-8")


# --- required files ---
packet = read("docs/research/packet-m2-opt-noisy-506.md")
audit = read("docs/research/packet-m2-opt-noisy-506-audit.md")
chan = read("AssemblyP1/Noisy5ChannelAlgebra.lean")
adj = read("AssemblyP1/Noisy5AdjacentLower.lean")
root = read("AssemblyP1.lean")
scope = read("docs/research/joint-input-linear-goal-506.md")
review = read("docs/research/verify_506_noisy5_review.py")
packet_verifier = read("docs/research/verify_packet_m2_opt_noisy.py")

# --- scope lock / non-closure in packet ---
for needle in [
    "epsilon=1/20",
    "milestone 2",
    "No closure claim for milestone 2",
    "Milestone 2 remains open",
    "No 5% noise upper bound or algorithm",
    "unknown length h >= L >= 2",
    "singleton own-length spectrum fibre",
    "estimator receives neither h nor B",
    "N_A <= C * N*(B,L,delta)",
    "worst-case word-RAM O(nL)",
]:
    chk(needle.lower() in packet.lower(), f"packet missing scope/claim marker: {needle}")

# no closure overclaims
for bad in [
    "milestone 2 is complete",
    "milestone 2 closed",
    "M2 is complete",
    "M2 closed",
    "solves milestone 2",
    "algorithm discovered and verified",
    "upper bound proved",
]:
    chk(bad.lower() not in packet.lower(), f"packet contains closure/overclaim phrase: {bad}")

# no other noise rates claimed as solved (allow mentions only in negative scope context)
# ensure 1/20 is the only epsilon value used as the target
eps_vals = set(re.findall(r"epsilon\s*=\s*1/(\d+)", packet))
chk(eps_vals == {"20"}, f"packet mentions unexpected epsilon rates: {eps_vals}")

# --- structural Lean checks ---
for mod in ("AssemblyP1.Noisy5ChannelAlgebra", "AssemblyP1.Noisy5AdjacentLower"):
    chk(f"import {mod}" in root, f"root imports {mod}")

for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", chan), f"Noisy5ChannelAlgebra contains {w}")
    chk(not re.search(rf"\b{w}\b", adj), f"Noisy5AdjacentLower contains {w}")
    chk(not re.search(rf"\b{w}\b", root), f"AssemblyP1.lean contains {w}")

thm = lambda s: re.findall(r"(?m)^theorem\s+([^\s{[(]+)", s)
chan_thms = thm(chan)
adj_thms = thm(adj)
chk(len(chan_thms) == 16, f"Noisy5ChannelAlgebra theorem count {len(chan_thms)} != 16")
chk(len(adj_thms) == 25, f"Noisy5AdjacentLower theorem count {len(adj_thms)} != 25")

for name in ["K5", "M5", "chanExp5", "debias5", "readK5"]:
    chk(re.search(rf"(?m)^(?:noncomputable\s+)?def\s+{re.escape(name)}\b", chan), f"missing def {name} in channel algebra")
for name in ["v5", "noisy5Law", "base5", "ratio5", "inc5", "Z5", "Feasible5", "Nstar5"]:
    chk(re.search(rf"(?m)^(?:noncomputable\s+)?def\s+{re.escape(name)}\b", adj), f"missing def {name} in adjacent lower")

for name in [
    "K5_mul_M5", "M5_mul_K5", "read_debias_unbiased", "read_debias_second_moment", "chanExp5_debias_sq",
]:
    chk(name in chan, f"missing theorem {name}")
for name in [
    "one_add_Z5_div_ge", "Z5_second_moment", "noisy5_adjacent_chiSq_le", "noisy5_adjacent_kl",
    "noisy5_randomized_testing_lower", "noisy5_randomized_minimax_lower", "Nstar5_lower", "v5_pos",
]:
    chk(name in adj, f"missing theorem {name}")

for nm in (
    "AssemblyP1.Noisy5ChannelAlgebra.K5_mul_M5",
    "AssemblyP1.Noisy5ChannelAlgebra.chanExp5_debias_sq",
    "AssemblyP1.Noisy5AdjacentLower.noisy5_adjacent_kl",
    "AssemblyP1.Noisy5AdjacentLower.Nstar5_lower",
):
    chk(f"#print axioms {nm}" in root, f"root missing #print axioms {nm}")

# key numeric values present in Lean source
for needle in ["19 / 20", "1 / 60", "59 / 56", "-1 / 56", "3307 / 3136", "59 / 3136"]:
    chk(needle in chan, f"channel algebra missing value {needle}")
chk("45472 / 855" in adj, "adjacent lower missing v5 value 45472/855")

# --- audit note has verdict and caveat discipline ---
chk("**PASS" in audit, "audit note missing PASS verdict")
chk("M2 remains open" in audit or "milestone 2 remains open" in audit.lower(), "audit note missing M2-open caveat")
chk("did not run a Lean build" in audit or "Not run: `lake build`" in audit, "audit note missing no-Lean-build caveat")

# --- reproduce packet verifier ---
proc = subprocess.run(
    [sys.executable, "-I", "docs/research/verify_packet_m2_opt_noisy.py"],
    cwd=ROOT,
    capture_output=True,
    text=True,
    check=False,
)
out = (proc.stdout or "") + (proc.stderr or "")
chk(proc.returncode == 0, f"packet verifier failed with code {proc.returncode}: {out.strip()}")
chk("OK: 50 checks passed" in out, f"packet verifier unexpected output: {out.strip()}")

# --- noisy5 review verifier exists and is referenced ---
chk("verify_506_noisy5_review.py" in packet, "packet does not reference verify_506_noisy5_review.py")

print(f"OK: {checks} checks passed")
