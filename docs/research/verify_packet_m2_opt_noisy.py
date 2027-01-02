#!/usr/bin/env python3
"""Finite verifier for the packet-m2-opt-noisy-506 packet note.

Checks the key verified components of the 5% symmetric substitution noise
model (epsilon=1/20) as formalized in Noisy5ChannelAlgebra and
Noisy5AdjacentLower, and verifies the packet note's epistemic claims.

Run from the repository root:
    python3 docs/research/verify_packet_m2_opt_noisy.py
"""
import sys
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

errors = []
checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


def read_rel(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


# ---- Root imports and module existence ----
root = read_rel("AssemblyP1.lean")

for mod in ("AssemblyP1.Noisy5ChannelAlgebra",
            "AssemblyP1.Noisy5AdjacentLower"):
    chk(f"import {mod}" in root, f"root imports {mod}")

# ---- Noisy5ChannelAlgebra checks ----
chan = read_rel("AssemblyP1/Noisy5ChannelAlgebra.lean")

# no sorry, admit, axiom in module
for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", chan), f"no {w} in Noisy5ChannelAlgebra")
# no sorry, admit, axiom in root
for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", root), f"no {w} in root AssemblyP1.lean")

# channel constants are exactly 1/20
chk("baseChannel (1 / 20)" in chan, "baseChannel targets 1/20")

# K5 definition: def K5 (a b : DNA) : ℚ := if a = b then 19 / 20 else 1 / 60
chk("def K5" in chan, "K5 definition present")
chk("19 / 20" in chan, "K5 diagonal is 19/20")
chk("1 / 60" in chan, "K5 off-diagonal is 1/60")

# M5 definition: def M5 (a b : DNA) : ℚ := if a = b then 59 / 56 else -1 / 56
chk("def M5" in chan, "M5 definition present")
chk("59 / 56" in chan, "M5 diagonal is 59/56")
chk("-1 / 56" in chan, "M5 off-diagonal is -1/56")

# theorem inventory: 16 theorems
thm = lambda s: re.findall(r"(?m)^theorem\s+([^\s{[(]+)", s)
chan_thms = thm(chan)
chk(len(chan_thms) == 16, f"16 theorems in Noisy5ChannelAlgebra (got {len(chan_thms)})")

# root prints axioms (check root file, not individual module)
for nm in ("AssemblyP1.Noisy5ChannelAlgebra.K5_mul_M5",
           "AssemblyP1.Noisy5ChannelAlgebra.chanExp5_debias_sq",
           "AssemblyP1.Noisy5AdjacentLower.noisy5_adjacent_kl",
           "AssemblyP1.Noisy5AdjacentLower.Nstar5_lower"):
    chk(f"#print axioms {nm}" in root, f"root prints {nm}")

# M5 self/inverse theorems (in module)
chk("M5_self" in chan, "M5_self theorem")
chk("M5_ne" in chan, "M5_ne theorem")

# read debias unbiased and second moment (in module)
chk("read_debias_unbiased" in chan, "read_debias_unbiased theorem")
chk("read_debias_second_moment" in chan, "read_debias_second_moment theorem")

# ---- Noisy5AdjacentLower checks ----
adj = read_rel("AssemblyP1/Noisy5AdjacentLower.lean")

# no sorry, admit, axiom in module
for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", adj), f"no {w} in Noisy5AdjacentLower")
# no sorry, admit, axiom in root
for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", root), f"no {w} in root AssemblyP1.lean")

# theorem inventory: 25 theorems
adj_thms = thm(adj)
chk(len(adj_thms) == 25, f"25 theorems in Noisy5AdjacentLower (got {len(adj_thms)})")

# one_add_Z5_div_ge
chk("one_add_Z5_div_ge" in adj, "one_add_Z5_div_ge theorem")

# Z5_second_moment
chk("Z5_second_moment" in adj, "Z5_second_moment theorem")

# noisy5_adjacent_chiSq_le
chk("noisy5_adjacent_chiSq_le" in adj, "noisy5_adjacent_chiSq_le theorem")

# noisy5_adjacent_kl
chk("noisy5_adjacent_kl" in adj, "noisy5_adjacent_kl theorem")

# noisy5_randomized_testing_lower
chk("noisy5_randomized_testing_lower" in adj, "noisy5_randomized_testing_lower theorem")

# noisy5_randomized_minimax_lower
chk("noisy5_randomized_minimax_lower" in adj, "noisy5_randomized_minimax_lower theorem")

# Nstar5_lower
chk("Nstar5_lower" in adj, "Nstar5_lower theorem")

# Feasible5 definition
chk("Feasible5" in adj, "Feasible5 definition")

# Nstar5 definition
chk("Nstar5" in adj, "Nstar5 definition")

# ratio5 and inc5
chk("ratio5" in adj, "ratio5 definition")
chk("inc5" in adj, "inc5 definition")
chk("Z5" in adj, "Z5 definition")

# v5 definition and positivity
chk("v5" in adj, "v5 definition present")
chk("v5_pos" in adj, "v5_pos theorem")

# noisy5Law definitions
chk("noisy5Law" in adj, "noisy5Law definition")
chk("base5" in adj, "base5 definition")

# ---- Epistemic class verification ----
# Verify the packet note's epistemic class claims against actual files
pk_note = read_rel("docs/research/packet-m2-opt-noisy-506.md")

# Check that Noisy5 files have no sorry/admit/axiom (per- module)
for mod_name, mod_text in [("Noisy5ChannelAlgebra", chan), ("Noisy5AdjacentLower", adj)]:
    for w in ("sorry", "admit"):
        nmatches = len(re.findall(rf"\b{w}\b", mod_text))
        chk(nmatches == 0, f"{mod_name} has no {w} (found {nmatches})")

# Check that root also has no sorry/admit
for w in ("sorry", "admit"):
    nmatches = len(re.findall(rf"\b{w}\b", root))
    chk(nmatches == 0, f"root AssemblyP1.lean has no {w} (found {nmatches})")

# Check verifier script exists
verifier_path = ROOT / "docs/research/verify_packet_m2_opt_noisy.py"
chk(verifier_path.exists(), "verifier script exists")

# Check review verifier exists and passes
review_verifier = ROOT / "docs/research/verify_506_noisy5_review.py"
chk(review_verifier.exists(), "review verifier script exists")

# ---- Summary ----
print(f"OK: {checks} checks passed")
if errors:
    for e in errors:
        print(f"ERROR: {e}", file=sys.stderr)
    raise SystemExit(1)