#!/usr/bin/env python3
"""Finite checks for the independent audit of the 5% Lean files at 15dd634.

This verifier is independent of verify_506_noisy5_algebra.py: the channel,
its inverse candidate and all moments are recomputed with exact rational
arithmetic from eps = 1/20, and the source-text checks compare the Lean
statements (Feasible5 vs Feasible, note line references, root registration)
against their milestone-1 counterparts. Float KL/log values are sanity
only and are labelled as such; every load-bearing comparison is exact.

Run from the repository root:
    python3 docs/research/verify_506_noisy5_review.py
"""
import math
import re
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


# ---------- source-text checks on the reviewed files ----------
chan = read("AssemblyP1/Noisy5ChannelAlgebra.lean")
adj = read("AssemblyP1/Noisy5AdjacentLower.lean")
root = read("AssemblyP1.lean")
both = chan + adj

for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", both), f"no {w} in Noisy5 files")
chk(not re.search(r"(?m)^\s*axiom\s", both), "no axiom declaration")
for name in ("K5_mul_M5", "M5_mul_K5", "chanExp5_debias",
             "chanExp5_debias_sq", "read_debias_unbiased",
             "read_debias_second_moment"):
    chk(f"#print axioms {name}" in chan, f"channel prints axioms {name}")
for name in ("noisy5_adjacent_kl", "testing_lower_of_divergence_le",
             "noisy5_randomized_minimax_lower", "Nstar5_lower"):
    chk(f"#print axioms {name}" in adj, f"adjacent prints axioms {name}")

# theorem inventory: 16 in the channel file, 25 in the adjacent file
thm = lambda s: re.findall(r"(?m)^theorem\s+([^\s{[(]+)", s)
chk(len(thm(chan)) == 16, "16 theorems in Noisy5ChannelAlgebra")
chk(len(thm(adj)) == 25, "25 theorems in Noisy5AdjacentLower")

# note line references point at the claimed declarations
expected_lines = {
    "K5_cast_real": 51, "K5_mul_M5": 60, "M5_mul_K5": 66,
    "chanExp5_debias": 80, "chanExp5_debias_sq": 88, "chanVar5_debias": 95,
    "debias5_abs_le": 102, "read_debias_unbiased": 121,
    "read_debias_second_moment": 152,
}
for name, ln in expected_lines.items():
    got = chan.splitlines()[ln - 1]
    chk(got.startswith(f"theorem {name}"), f"{name} at line {ln}: {got!r}")
expected_lines_adj = {
    "noisy5Law_runGenome_eq": 135, "one_add_Z5_div_ge": 162,
    "Z5_second_moment": 246, "noisy5_adjacent_chiSq_le": 316,
    "noisy5_adjacent_kl": 384, "exp_neg_half_divergence_le_hellinger": 394,
    "testing_lower_of_divergence_le": 441,
    "noisy5_randomized_testing_lower": 477,
    "noisy5_randomized_minimax_lower": 542, "feasible5_lower": 647,
    "Nstar5_lower": 663,
}
for name, ln in expected_lines_adj.items():
    got = adj.splitlines()[ln - 1]
    chk(got.startswith(f"theorem {name}"), f"{name} at line {ln}: {got!r}")

# root registration
for mod in ("Noisy5ChannelAlgebra", "Noisy5AdjacentLower"):
    chk(f"import AssemblyP1.{mod}" in root, f"root imports {mod}")
for nm in ("AssemblyP1.Noisy5ChannelAlgebra.K5_mul_M5",
           "AssemblyP1.Noisy5ChannelAlgebra.chanExp5_debias_sq",
           "AssemblyP1.Noisy5AdjacentLower.noisy5_adjacent_kl",
           "AssemblyP1.Noisy5AdjacentLower.Nstar5_lower"):
    chk(f"#print axioms {nm}" in root, f"root prints {nm}")

# channel is exactly baseChannel (1/20); noisy law is noisyLaw (1/20)
chk("baseChannel (1 / 20)" in chan, "K5_cast_real targets baseChannel (1/20)")
chk("noisyLaw (1 / 20) S L" in adj, "noisy5Law unfolds to noisyLaw (1/20)")

# Feasible5 is Feasible with the law replaced (token-level mirror)
def tokens(s):
    return re.findall(r"[A-Za-z0-9_'.]+|[^\sA-Za-z0-9_'.]", s)


def extract_def(text, header):
    i = text.index(header)
    j = text.index("\n\n", i)
    return text[i:j]


clean_feas = extract_def(read("AssemblyP1/CleanMinimaxDefinition.lean"),
                         "def Feasible (B L n")
feas5 = extract_def(adj, "def Feasible5 (B L n")
norm = lambda s: tokens(
    s.replace("CleanBoundaryL.InClass", "InClass")
     .replace("CleanBoundaryL.errorMass", "errorMass")
     .replace("circularReadPMF", "LAW").replace("noisy5Law", "LAW")
     .replace("Feasible5", "Feasible").replace("Cfin", "C"))
chk(norm(clean_feas) == norm(feas5), "Feasible5 mirrors Feasible tokenwise")

# Nstar5 mirrors Nstar (conditional Nat.find)
chk("Nat.find h" in extract_def(adj, "noncomputable def Nstar5"), "Nstar5 = Nat.find h")
chk("Nat.find h" in extract_def(read("AssemblyP1/CleanMinimaxDefinition.lean"),
                                "noncomputable def Nstar "), "Nstar = Nat.find h")
chk("(h : ∃ n, Feasible5 B L n δ)" in adj, "Nstar5 takes existence argument")

# InClass is the milestone-1 class verbatim
inclass = extract_def(read("AssemblyP1/CleanBoundaryL.lean"), "def InClass")
chk("S.IsPrimitive ∧ L ≤ S.len ∧ S.len ≤ B ∧ spectrumFibreCard S L = 1"
    in " ".join(inclass.split()), "InClass definition")

# ---------- exact rational recomputation from eps = 1/20 ----------
EPS = F(1, 20)
K = lambda a, b: (1 - EPS) if a == b else EPS / 3
chk(K(0, 0) == F(19, 20) and K(0, 1) == F(1, 60), "channel entries at eps=1/20")
M = lambda a, b: F(59, 56) if a == b else F(-1, 56)
for a in range(4):
    chk(sum(K(a, y) for y in range(4)) == 1, "K row sum")
    for b in range(4):
        chk(sum(K(a, y) * M(y, b) for y in range(4)) == (1 if a == b else 0), "K*M=I")
        chk(sum(M(a, y) * K(y, b) for y in range(4)) == (1 if a == b else 0), "M*K=I")

V = U = None
for c in range(4):
    for a in range(4):
        e1 = sum(K(c, y) * M(a, y) for y in range(4))
        e2 = sum(K(c, y) * M(a, y) ** 2 for y in range(4))
        chk(e1 == (1 if c == a else 0), "debiased unbiasedness")
        if c == a:
            chk(e2 - e1 ** 2 == F(171, 3136), "match variance 171/3136")
            V = e2
        else:
            chk(e2 == F(59, 3136), "differ second moment U=59/3136")
            U = e2
chk(V == F(3307, 3136), "V = 3307/3136 re-derived")

RATIO = [K(1, a) / K(0, a) for a in range(4)]
chk(RATIO == [F(1, 57), F(57), F(1), F(1)], "one-C ratios 1/57,57,1,1")
chk(sum(K(0, a) * (RATIO[a] - 1) for a in range(4)) == 0, "increment mean 0")
V5 = sum(K(0, a) * (RATIO[a] - 1) ** 2 for a in range(4))
chk(V5 == F(45472, 855), "v5 = 45472/855 re-derived")
chk(684 * V5 == F(181888, 5), "684*v5 = 181888/5")
chk(3 * 4 * 57 == 684, "684 = 3 (log) * 4 (g^2 vs (g+1)^2) * 57 (ratio)")
for g in range(1, 60):
    chk((g + 1) ** 2 <= 4 * g * g, f"(g+1)^2 <= 4g^2 at g={g}")

# clean kl_testing_lower (C <= 1) is inapplicable at L = g = 2
bound22 = 57 * 2 * V5 / (4 * 9)
chk(bound22 == F(22736, 135) and bound22 > 1, "L=g=2 KL bound 22736/135 > 1")

# log(1/delta)/3 <= log(1/(4 delta)) iff delta <= 1/8 (float sanity)
for d in (0.125, 0.05, 0.01):
    chk(math.log(1 / d) / 3 <= math.log(1 / (4 * d)) + 1e-12, f"log ineq at {d}")
chk(abs(math.log(8) / 3 - math.log(2)) < 1e-12, "equality at delta=1/8")


def noisy_law(j, L, y):
    S = [0] * (j - 1) + [1]
    tot = F(0)
    for t in range(j):
        p = F(1)
        for i in range(L):
            p *= K(S[(t + i) % j], y[i])
        tot += p / j
    return tot


def base_law(L, y):
    out = F(1)
    for i in range(L):
        out *= K(0, y[i])
    return out


Z = lambda y: sum(RATIO[a] - 1 for a in y)
for (L, g) in [(2, 2), (2, 3), (3, 3), (3, 4), (2, 5), (4, 4)]:
    h = g + 1
    chi = F(0)
    kl = 0.0
    for y in product(range(4), repeat=L):
        qg, qh, p0 = noisy_law(g, L, y), noisy_law(h, L, y), base_law(L, y)
        chk(qg == p0 * (1 + Z(y) / g), "density formula q_g")
        chk(qh == p0 * (1 + Z(y) / h), "density formula q_h")
        chk(1 + Z(y) / h >= F(1, 57), "density factor >= 1/57")
        chi += (qg - qh) ** 2 / qh
        kl += float(qg) * math.log(float(qg) / float(qh))
    bound = 57 * L * V5 / (g * g * h * h)
    chk(chi <= bound, f"exact chi-square <= bound L={L} g={g}")
    chk(kl <= float(bound) + 1e-9, f"float KL sanity L={L} g={g}")
    print(f"L={L} g={g}: chi<={bound} (KL~{kl:.6f}, exact chi={chi})")

print(f"OK: {checks} checks passed")
