#!/usr/bin/env python3
"""Finite / source checks for noisy5-same-length-separation-lean-506.md.

Standard library only.  This script does NOT re-prove the Lean theorems.
It checks, exactly:
  1. the Lean module contains no `sorry`/`admit`/new `axiom` declaration;
  2. the named endpoints exist and are registered with `#print axioms`;
  3. the constants lambda = 14/15, 4*lambda^2 = 784/225 > 1 and
     8*lambda^4 = 307328/50625 (exact rational arithmetic);
  4. as finite sanity only (binary analogue, eps = 1/20, lambda = 9/10):
     the marginal collapse, the support bound and the KL bound on the
     nstar3 pair 0000101 / 0001001 at L = 3 (exact Fraction arithmetic
     for the channel identities; float logs only for the KL value).

The all-parameter statements rest on the kernel-checked Lean proofs and
on the audited analytical note nstar6-same-length-support-506.md.
"""

import re
import sys
from fractions import Fraction
from itertools import product

ROOT = __file__.rsplit("/docs/research/", 1)[0]
LEAN = ROOT + "/AssemblyP1/Noisy5SameLengthSeparation.lean"
ROOTLEAN = ROOT + "/AssemblyP1.lean"

FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


lean = open(LEAN, encoding="utf-8").read()
rootlean = open(ROOTLEAN, encoding="utf-8").read()

# 1. no sorry / admit / new axioms in the module
check("no sorry in module", not re.search(r"\bsorry\b", lean))
check("no admit in module", not re.search(r"\badmit\b", lean))
check("no axiom declaration in module",
      not re.search(r"(?m)^\s*axiom\s", lean))

# 2. endpoints exist and are registered
for name in ["support_ge_pow", "tensorK_collapse", "marginalAlong_transform",
             "mass_ge_of_integer", "kl_ge_of_first_marginal",
             "kl_ge_of_first_marginal_sq", "kl_ge_LB",
             "marginal_readLaw_grid", "same_length_class_kl_ge"]:
    check("theorem %s present" % name,
          re.search(r"theorem %s\b" % name, lean) is not None)
check("module imported in AssemblyP1.lean",
      "import AssemblyP1.Noisy5SameLengthSeparation" in rootlean)
for name in ["support_ge_pow", "tensorK_collapse", "marginalAlong_transform",
             "kl_ge_of_first_marginal", "same_length_class_kl_ge"]:
    check("#print axioms %s registered" % name,
          ("#print axioms AssemblyP1.Noisy5SameLengthSeparation.%s" % name)
          in rootlean)

# 3. exact constants
LAM = Fraction(14, 15)
check("lambda5 = 14/15 in Lean", "def lambda5 : ℝ := 14 / 15" in lean)
check("4 lambda^2 = 784/225 > 1",
      4 * LAM * LAM == Fraction(784, 225) and 4 * LAM * LAM > 1)
check("8 lambda^4 = 307328/50625",
      8 * LAM ** 4 == Fraction(307328, 50625))
check("main bound shape in Lean",
      "(1 / 2) * (4 * lambda5 ^ 2) ^ m / (h : ℝ) ^ 2" in lean)
check("class bound shape in Lean",
      "8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4" in lean
      and "CleanBoundaryL.InClass B L S" in lean)

# 4. finite sanity: binary analogue on the nstar3 pair, exact arithmetic
EPS = Fraction(1, 20)
LAM2 = Fraction(9, 10)  # q=2: 1 - eps*q/(q-1)


def windows(w, L):
    h = len(w)
    return [tuple(int(w[(x + i) % h]) for i in range(L)) for x in range(h)]


def counts(w, L):
    c = {}
    for x in windows(w, L):
        c[x] = c.get(x, 0) + 1
    return c


def channel(x, y):
    p = Fraction(1)
    for a, b in zip(x, y):
        p *= (1 - EPS) if a == b else EPS
    return p


def apply_tensor(f, L, dom):
    return {y: sum(f.get(x, Fraction(0)) * channel(x, y) for x in dom)
            for y in dom}


def marginal(f, coords, L, dom):
    out = {}
    for u, val in f.items():
        key = tuple(u[i] for i in coords)
        out[key] = out.get(key, Fraction(0)) + val
    return out


A, B, L, h = "0000101", "0001001", 3, 7
dom = list(product([0, 1], repeat=L))

def law(w):
    c = counts(w, L)
    return {x: Fraction(c.get(x, 0), h) for x in dom}


pA, pB = law(A), law(B)
D = {x: pA[x] - pB[x] for x in dom}
check("finite: total mass of D is 0", sum(D.values()) == 0)
check("finite: order-1 marginals vanish",
      all(marginal(D, (i,), L, dom).get((a,), Fraction(0)) == 0
          for i in range(L) for a in (0, 1)))
DJ = marginal(D, (0, 2), L, dom)
supp = {k for k, v in DJ.items() if v != 0}
l1 = sum(abs(v) for v in DJ.values())
check("finite: |supp D_J| >= 2^2 (m=2)", len(supp) >= 4)
check("finite: ||D_J||_1 >= 2^2/h", l1 >= Fraction(4, h))
dom2 = list(product([0, 1], repeat=2))
KDJ = apply_tensor(DJ, 2, dom2)
check("finite: collapse K D_J = lambda^2 D_J (exact)",
      all(KDJ[y] == LAM2 ** 2 * DJ.get(y, Fraction(0)) for y in dom2))
qA, qB = apply_tensor(pA, L, dom), apply_tensor(pB, L, dom)
import math
kl = sum(float(qA[x]) * (math.log(float(qA[x])) - math.log(float(qB[x])))
         for x in dom if qA[x] > 0)
bound = 0.5 * float(4 * LAM2 ** 2) ** 2 / h ** 2
check("finite: KL >= (1/2)(4 lambda^2)^2/h^2 (binary analogue)",
      kl >= bound - 1e-12)
print("  KL=%.6f bound=%.6f |D_J|_1=%s supp=%d"
      % (kl, bound, str(l1), len(supp)))

print("\n%d failures" % len(FAILS))
sys.exit(1 if FAILS else 0)
