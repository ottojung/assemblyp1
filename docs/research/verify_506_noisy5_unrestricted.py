#!/usr/bin/env python3
"""Finite checks for the unrestricted 5%-noise comparator transfer (#506 M3).

The transfer theorem `finite_of_unrestricted5` is general, so the Lean proof
is the load-bearing evidence. This script checks (a) the source shape of the
new module against its milestone-1 counterparts, and (b) the finite arithmetic
steps the proof performs: the bounded-genome enumeration, the identity
`fullError = 1 - outputMass` for finite kernels whose rotations lie in the
output set, the mass-moving construction, and the deterministic-kernel error
identity used by `deterministic_feasible5`. All arithmetic is exact rational.

Run from the repository root:
    python3 docs/research/verify_506_noisy5_unrestricted.py
"""
import random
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


# ---------- source-text checks ----------
new = read("AssemblyP1/Noisy5UnrestrictedComparator.lean")
adj = read("AssemblyP1/Noisy5AdjacentLower.lean")
clean_unc = read("AssemblyP1/CleanUnrestrictedComparator.lean")
clean_min = read("AssemblyP1/CleanMinimaxDefinition.lean")
root = read("AssemblyP1.lean")

for w in ("sorry", "admit"):
    chk(not re.search(rf"\b{w}\b", new), f"no {w} in the new module")
chk(not re.search(r"(?m)^\s*axiom\s", new), "no axiom declaration in the new module")

for name in ("finite_of_unrestricted5", "unrestricted_of_finite5",
             "feasible5U_iff", "deterministic_feasible5", "feasible5U_lower"):
    chk(re.search(rf"(?m)^theorem {name}\b", new) is not None,
        f"theorem {name} present")
    chk(f"#print axioms {name}" in new, f"axiom report for {name}")

# Feasible5U is the noisy mirror of CleanUnrestrictedComparator.Feasible:
# countable kernel (Summable, tsum) with the same noisy error functional.
chk("def Feasible5U" in new and "Summable (A r)" in new and "∑' D, A r D = 1" in new,
    "Feasible5U has a countably supported kernel")
chk("tupleLikelihood (noisy5Law S L) n r * fullError A r S" in new,
    "Feasible5U uses the noisy law and fullError")
# Feasible5 is the finite-output mirror: same law and same class.
chk("def Feasible5 " in adj, "Feasible5 definition present")
chk("tupleLikelihood (noisy5Law S L) n r" in adj, "Feasible5 uses the noisy law")
chk("InClass B L S" in new and "CleanBoundaryL.InClass B L S" in adj,
    "both notions use the milestone-1 promise class")
# deterministic_feasible5 mirrors deterministic_feasible (same kernel shape).
chk("let K := fun r D => if D = A r then (1 : ℝ) else 0" in new,
    "deterministic kernel as in deterministic_feasible")
chk("eventProb (noisy5Law S L) n (fun r => ¬ IsRotation (A r) S)" in new,
    "deterministic wrapper uses the noisy rotation-failure event")
chk("eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (A r) S)" in clean_min,
    "milestone-1 wrapper still has the clean event")
# lower-bound restatement reuses the kernel-checked adjacent bound.
chk("feasible5_lower B L n hL hBL δ hδ0 hδ ((feasible5U_iff B L n δ).mp h)" in new,
    "feasible5U_lower transfers through feasible5U_iff")
chk("684 * v5 * (L : ℝ)" in new, "exactly the adjacent-bound constants")
# root registration
chk("import AssemblyP1.Noisy5UnrestrictedComparator" in root, "root import")
chk("#print axioms AssemblyP1.Noisy5UnrestrictedComparator.feasible5U_iff" in root,
    "root axiom report for feasible5U_iff")
chk("#print axioms AssemblyP1.Noisy5UnrestrictedComparator.deterministic_feasible5"
    in root, "root axiom report for deterministic_feasible5")

# ---------- finite arithmetic checks ----------
# boundedGenomes B = all genome words of length 1..B (genome length is positive).
for B in range(0, 5):
    words = {w for n in range(1, B + 1) for w in product(range(4), repeat=n)}
    chk(len(words) == sum(4 ** n for n in range(1, B + 1)),
        f"boundedGenomes {B} enumerates lengths 1..{B}")
    chk(all(len(w) <= B for w in words), f"boundedGenomes {B} within ceiling")

# Toy genome universe: rotation classes are equivalence classes.
# Truths S1, S2; C contains every rotation of both truths plus a default d.
classes = {"S1": 0, "S2": 1, "a0": 0, "a1": 0, "b0": 1,
           "x": 2, "y": 3, "e0": 4, "e1": 5, "d": 6}
C = ["d", "a0", "a1", "b0", "x", "y"]
outside = ["e0", "e1"]
universe = C + outside
truths = ["S1", "S2"]


def rot(D, S):
    return classes[D] == classes[S]


def full_error(A, S):
    return sum(A[D] for D in universe if not rot(D, S))


def output_mass(A, Cset, S):
    return sum(A[D] for D in Cset if rot(D, S))


def error_mass(A, Cset, S):
    return sum(A[D] for D in Cset if not rot(D, S))


rng = random.Random(506)


def random_dist(support):
    w = {D: rng.randint(0, 8) for D in support}
    tot = sum(w.values())
    if tot == 0:
        w[support[0]] = 1
        tot = 1
    return {D: F(w[D], tot) for D in support}


for trial in range(200):
    A = random_dist(universe)
    for S in truths:
        chk(all(D in C for D in universe if rot(D, S)),
            "all rotations of the truth lie in C")
        fe = full_error(A, S)
        chk(fe == 1 - output_mass(A, C, S), "fullError = 1 - outputMass")
        extra = 1 - sum(A[D] for D in C)
        chk(extra >= 0, "out-of-class mass is nonnegative")
        Aprime = {D: A[D] + (extra if D == "d" else F(0)) for D in universe}
        chk(all(v >= 0 for v in Aprime.values()), "A' nonnegative")
        chk(sum(Aprime[D] for D in C) == 1, "A' restricted to C sums to one")
        chk(error_mass(Aprime, C, S) <= fe, "moving mass cannot increase error")

# Deterministic kernel identity used by deterministic_feasible5.
W = ["r0", "r1", "r2"]          # finite read universe
n = 2
outputs = ["a0", "b0", "x", "y", "d"]


def deterministic(r):
    return outputs[(sum(W.index(w) for w in r) + len(r)) % len(outputs)]


for trial in range(100):
    p = random_dist(W)
    Cdet = sorted({deterministic(r) for r in product(W, repeat=n)})
    for S in truths:
        lhs = F(0)
        rhs = F(0)
        for r in product(W, repeat=n):
            like = F(1)
            for w in r:
                like *= p[w]
            if not rot(deterministic(r), S):
                lhs += like
            err = sum((F(1) if D == deterministic(r) else F(0)) *
                      (F(0) if rot(D, S) else F(1)) for D in Cdet)
            chk(err == (F(0) if rot(deterministic(r), S) else F(1)),
                "deterministic errorMass is the rotation indicator")
            rhs += like * err
        chk(lhs == rhs, "eventProb equals likelihood-weighted errorMass")

print(f"OK: {checks} checks passed")
