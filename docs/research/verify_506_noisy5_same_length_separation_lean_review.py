#!/usr/bin/env python3
"""Independent source / finite checks for
noisy5-same-length-separation-lean-review-506.md.

Standard library only.  This script does NOT re-prove the Lean theorems and
does not import the shipped verifier.  It checks, exactly:

  1. the reviewed Lean module contains no `sorry` / `admit` / new `axiom`;
  2. the endpoint statements carry the audited hypotheses and conclusion
     shapes (eps = 1/20 channel, L >= 2, InClass, equal length, non-rotation,
     order-1 marginal vanishing, the L/B^4 conclusion);
  3. the read law, the 5% noisy law, the channel and the KL divergence are the
     project's existing benchmark definitions (source text checks);
  4. the exact constants lambda = 14/15 and 8 lambda^4 = 307328/50625;
  5. a finite non-vacuity witness at L = B = h = 3: S = ACG, T = AGC are
     primitive, satisfy the InClass conditions (L <= len <= B, singleton
     own-length L-spectrum fibre), have equal one-letter composition (so the
     order-1 marginal of D = p_S - p_T vanishes), are not rotations, have
     order-2 marginals on the (1/S.len) grid, and their exact read laws have
     numerical KL clearing 8 lambda^4 L / B^4.

The all-parameter statements rest on the kernel-checked Lean proofs and on
the audited analytical note nstar6-same-length-support-506.md.
"""

import math
import os
import re
import subprocess
import sys
from fractions import Fraction
from itertools import permutations, product

ROOT = __file__.rsplit("/docs/research/", 1)[0]
REVIEWED_REV = "5943c68e"
ADJ = ROOT + "/AssemblyP1/Noisy5AdjacentLower.lean"
READLAW = ROOT + "/AssemblyP1/ResearchPopulation.lean"
CIRC = ROOT + "/AssemblyP1/FiniteReadRecoveryGenome.lean"
CLASS = ROOT + "/AssemblyP1/CleanBoundaryL.lean"
CHANNEL = ROOT + "/AssemblyP1/NoisyReadModel.lean"
DIV = ROOT + "/AssemblyP1/EmpiricalDivergence.lean"

FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def read_reviewed(rel):
    """Read a reviewed artifact from the tree, else from the reviewed commit."""
    path = ROOT + "/" + rel
    if os.path.exists(path):
        return read(path)
    return subprocess.run(
        ["git", "-C", ROOT, "show", REVIEWED_REV + ":" + rel],
        check=True, capture_output=True, text=True).stdout


def block(text, header):
    """The source text from `header` up to the next blank line at depth 0."""
    start = text.index(header)
    rest = text[start:]
    out = []
    for line in rest.splitlines():
        if out and line.strip() == "":
            break
        out.append(line)
    return "\n".join(out)


lean = read_reviewed("AssemblyP1/Noisy5SameLengthSeparation.lean")
rootlean = subprocess.run(
    ["git", "-C", ROOT, "show", REVIEWED_REV + ":AssemblyP1.lean"],
    check=True, capture_output=True, text=True).stdout

# 1. no sorry / admit / new axiom in the reviewed module
check("no sorry in module", not re.search(r"\bsorry\b", lean))
check("no admit in module", not re.search(r"\badmit\b", lean))
check("no axiom declaration in module",
      not re.search(r"(?m)^\s*axiom\s", lean))

# 2. endpoint statements: audited hypotheses and conclusion shapes
same = block(lean, "theorem same_length_class_kl_ge")
for frag, name in [
    ("(hL : 2 ≤ L)", "same_length_class_kl_ge has 2 <= L"),
    ("(hS : CleanBoundaryL.InClass B L S)",
     "same_length_class_kl_ge has InClass B L S"),
    ("(hT : CleanBoundaryL.InClass B L T)",
     "same_length_class_kl_ge has InClass B L T"),
    ("(hlen : S.len = T.len)", "same_length_class_kl_ge has equal lengths"),
    ("(hrot : ¬ IsRotation T S)",
     "same_length_class_kl_ge has non-rotation"),
    ("(hcomp : ∀ e : Fin 1 → Fin L, Function.Injective e →",
     "same_length_class_kl_ge has the order-1 marginal hypothesis"),
    ("8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4 ≤",
     "same_length_class_kl_ge concludes the L/B^4 bound"),
    ("divergence (AssemblyP1.Noisy5AdjacentLower.noisy5Law S L)",
     "same_length_class_kl_ge uses the 5% noisy law of S"),
    ("(AssemblyP1.Noisy5AdjacentLower.noisy5Law T L)",
     "same_length_class_kl_ge uses the 5% noisy law of T"),
]:
    check(name, frag in same)

kl = block(lean, "theorem kl_ge_LB")
for frag, name in [
    ("(hm : 2 ≤ m)", "kl_ge_LB has 2 <= m"),
    ("(hL : 2 ≤ L)", "kl_ge_LB has 2 <= L"),
    ("(hLh : L ≤ h)", "kl_ge_LB has L <= h"),
    ("(hhB : h ≤ B)", "kl_ge_LB has h <= B"),
    ("8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4 ≤",
     "kl_ge_LB concludes the L/B^4 bound"),
]:
    check(name, frag in kl)

main = block(lean, "theorem kl_ge_of_first_marginal ")
check("kl_ge_of_first_marginal concludes (1/2)(4 lambda^2)^m/h^2",
      "(1 / 2) * (4 * lambda5 ^ 2) ^ m / (h : ℝ) ^ 2 ≤" in main)
sq = block(lean, "theorem kl_ge_of_first_marginal_sq")
check("kl_ge_of_first_marginal_sq concludes 8 lambda^4/h^2",
      "8 * lambda5 ^ 4 / (h : ℝ) ^ 2 ≤" in sq)
grid = block(lean, "theorem marginal_readLaw_grid")
check("marginal_readLaw_grid assumes equal lengths",
      "(hlen : S.len = T.len)" in grid)
check("marginal_readLaw_grid gives the (1/S.len) grid",
      "(z : ℝ) / (S.len : ℝ)" in grid)
supp = block(lean, "theorem support_ge_pow")
check("support_ge_pow concludes 2^m <= suppCard",
      "2 ^ m ≤ suppCard f" in supp)
check("module is imported in the reviewed AssemblyP1.lean",
      "import AssemblyP1.Noisy5SameLengthSeparation" in rootlean)
for name in ["support_ge_pow", "tensorK_collapse", "marginalAlong_transform",
             "kl_ge_of_first_marginal", "same_length_class_kl_ge"]:
    check("#print axioms %s registered" % name,
          ("#print axioms AssemblyP1.Noisy5SameLengthSeparation.%s" % name)
          in rootlean)

# 3. benchmark definitions reused (not redefined)
adj = read(ADJ)
check("noisy5Law is noisyLaw at eps = 1/20",
      "noncomputable def noisy5Law (S : DNAGenome) (L : ℕ) : DNARead L → ℝ :=\n"
      "  noisyLaw (1 / 20) S L" in adj)
rl = read(READLAW)
check("readLaw is the circular uniform-start PMF",
      "noncomputable def readLaw (S : Genome α) (L : ℕ) := circularReadPMF S L"
      in rl)
circ = read(CIRC)
check("circularReadPMF is the uniform-start oriented circular law",
      "Uniform-start oriented circular read law" in circ
      and "noncomputable def circularReadPMF" in circ)
cls = read(CLASS)
check("InClass is primitive + L <= len <= B + singleton L-fibre",
      "def InClass (B L : ℕ) (S : DNAGenome) : Prop :=\n"
      "  S.IsPrimitive ∧ L ≤ S.len ∧ S.len ≤ B ∧ spectrumFibreCard S L = 1"
      in cls)
ch = read(CHANNEL)
check("baseChannel is 1-eps on the diagonal and eps/3 off it",
      "noncomputable def baseChannel (ε : ℝ) (x y : DNA) : ℝ :=\n"
      "  if x = y then 1-ε else ε/3" in ch)
dv = read(DIV)
check("divergence is the sum of scalar KL",
      "noncomputable def divergence (p q : W → ℝ) : ℝ :=\n"
      "  ∑ w, scalarKL (p w) (q w)" in dv)

# 4. exact constants
LAM = Fraction(14, 15)
check("lambda5 = 14/15 in Lean", "def lambda5 : ℝ := 14 / 15" in lean)
check("4 lambda^2 = 784/225 > 1",
      4 * LAM * LAM == Fraction(784, 225) and 4 * LAM * LAM > 1)
check("8 lambda^4 = 307328/50625", 8 * LAM ** 4 == Fraction(307328, 50625))

# 5. finite non-vacuity witness at L = B = h = 3
ALPH = "ACGT"
L = B = h = 3

def words(n):
    return ["".join(w) for w in product(ALPH, repeat=n)]

def windows(w, k):
    return [tuple(w[(x + i) % len(w)] for i in range(k)) for x in range(len(w))]

def counts(w, k):
    c = {}
    for win in windows(w, k):
        c[win] = c.get(win, 0) + 1
    return c

def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}

def primitive(w):
    return len(rotations(w)) == len(w)

def fibre_card(w, k):
    """Number of same-length rotation classes with w's length-k spectrum."""
    spec = counts(w, k)
    reps = set()
    for v in words(len(w)):
        if counts(v, k) == spec:
            reps.add(min(rotations(v)))
    return len(reps)

def law(w, k):
    c = counts(w, k)
    return {u: Fraction(c.get(u, 0), len(w)) for u in windows_of(k)}

def windows_of(k):
    return [tuple(x) for x in product(ALPH, repeat=k)]

S, T = "ACG", "AGC"
check("witness: S primitive", primitive(S))
check("witness: T primitive", primitive(T))
check("witness: L <= S.len <= B", L <= len(S) <= B)
check("witness: L <= T.len <= B", L <= len(T) <= B)
check("witness: singleton own-length spectrum fibre of S",
      fibre_card(S, L) == 1)
check("witness: singleton own-length spectrum fibre of T",
      fibre_card(T, L) == 1)
check("witness: S and T are not rotations",
      T not in rotations(S) and S not in rotations(T))
check("witness: equal one-letter composition",
      sorted(S) == sorted(T))

pS, pT = law(S, L), law(T, L)
D = {u: pS[u] - pT[u] for u in pS}
check("witness: total mass of D is 0", sum(D.values()) == 0)
order1 = all(
    sum(D[u] for u in D if u[i] == a) == 0
    for i in range(L) for a in ALPH
)
check("witness: every order-1 marginal of D vanishes", order1)
grid_ok = True
for e in permutations(range(L), 2):
    for v in product(ALPH, repeat=2):
        val = sum(D[u] for u in D if (u[e[0]], u[e[1]]) == v)
        if (val * h).denominator != 1:
            grid_ok = False
check("witness: order-2 marginals lie on the (1/h) grid", grid_ok)

def channel(x, y):
    p = Fraction(1)
    for a, b in zip(x, y):
        p *= Fraction(19, 20) if a == b else Fraction(1, 60)
    return p

def noisy(p, k):
    dom = windows_of(k)
    return {y: sum(p.get(x, Fraction(0)) * channel(x, y) for x in dom)
            for y in dom}

qS, qT = noisy(pS, L), noisy(pT, L)
kl = sum(float(qS[u]) * (math.log(float(qS[u])) - math.log(float(qT[u])))
         for u in qS if qS[u] > 0)
bound = float(8 * LAM ** 4) * L / B ** 4
check("witness: KL(noisy S || noisy T) >= 8 lambda^4 L/B^4",
      kl >= bound - 1e-12)
print("  witness KL=%.6f bound=%.6f (8 lambda^4/h^2=%.6f)"
      % (kl, bound, float(8 * LAM ** 4) / h ** 2))

print("\n%d failures" % len(FAILS))
sys.exit(1 if FAILS else 0)
