#!/usr/bin/env python3
"""Finite exact checks for the §4.3 uniqueness / §4.4 estimator Lean packet (#506).

Supplements, and does not replace, the Lean proofs in
AssemblyP1/Noisy5BLUniqueness.lean and AssemblyP1/Noisy5BLDecoder.lean.

Checks (all exact integer arithmetic):
  1. joint shift invariance of the one-hot count D_{t,c};
  2. order-<=9 profile determines a word up to rotation (small exhaustive cases);
  3. the integer rounding fact |m-k| < 1 => m = k;
  4. the estimator consistency step: |L*avg - D_w| < 1/2 and
     |L*avg - D_S| < 1/2 imply D_w = D_S (exact rational grid);
  5. the query-count arithmetic: the Lean sum Qcnt L = sum_{r=1..9} 4^r L^{r-1}
     equals its closed form 4*((4L)^9-1)/(4L-1), and the exact number of
     normalized queries (injective offsets with t_0 = 0, times 4^r patterns)
     is at most Qcnt L.
"""

from itertools import product
from fractions import Fraction

DNA = range(4)
failures = []
checks = 0


def check(ok, label):
    global checks
    checks += 1
    if not ok:
        failures.append(label)


def dcount(w, c, t):
    L = len(w)
    return sum(1 for x in range(L) if all(w[(x + t[i]) % L] == c[i] for i in range(len(t))))


def rotations(w):
    L = len(w)
    return {tuple(w[(i + k) % L] for i in range(L)) for k in range(L)}


# 1. Shift invariance of Dcount.
for L in range(2, 6):
    alphabet = range(2) if L > 4 else DNA
    for w in product(alphabet, repeat=L):
        for r in range(1, min(3, L) + 1):
            for t in product(range(L), repeat=r):
                if len(set(t)) != r:
                    continue
                for c in product(alphabet, repeat=r):
                    base = dcount(w, c, t)
                    for s in range(L):
                        shifted = tuple((ti + s) % L for ti in t)
                        check(dcount(w, c, shifted) == base,
                              f"shift L={L} w={w} t={t} c={c} s={s}")

# 2. Profile determines the word up to rotation (small exhaustive cases).
for L in range(2, 7):
    alphabet = range(2) if L > 4 else range(3)
    words = list(product(alphabet, repeat=L))
    rmax = min(9, L)
    groups = {}
    for w in words:
        sig = tuple(
            tuple(dcount(w, c, t) for c in product(alphabet, repeat=r) for t in
                  ([tuple(range(r))] if r == 1 else
                   [tt for tt in product(range(L), repeat=r) if len(set(tt)) == r]))
            for r in range(1, rmax + 1))
        groups.setdefault(sig, set()).add(w)
    for sig, members in groups.items():
        classes = {frozenset(rotations(w) & set(words)) for w in members}
        # all members with the same profile must be rotations of one another
        reps = set()
        ok = True
        for w in members:
            if not any(w in rotations(v) for v in reps):
                if reps:
                    ok = False
                    break
                reps.add(w)
        check(ok, f"profile uniqueness L={L} group size={len(members)}")

# 3. Integer rounding.
for m in range(0, 60):
    for k in range(0, 60):
        if abs(m - k) < 1:
            check(m == k, f"rounding m={m} k={k}")

# 4. Estimator consistency step on an exact rational grid.
for L in range(2, 6):
    for den in range(1, 6):
        for num in range(-2 * L * den, 2 * L * den + 1):
            avg = Fraction(num, den)
            for dw in range(L + 1):
                for ds in range(L + 1):
                    hw = abs(L * avg - dw) < Fraction(1, 2)
                    hs = abs(L * avg - ds) < Fraction(1, 2)
                    if hw and hs:
                        check(dw == ds, f"estimator L={L} avg={avg} dw={dw} ds={ds}")

# 5. Query count arithmetic (the Lean sum, its closed form, and the exact
# number of normalized queries that it bounds).
def falling(n, k):
    p = 1
    for j in range(k):
        p *= n - j
    return p

for L in range(2, 13):
    lean_sum = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
    closed = 4 * ((4 * L) ** 9 - 1) // (4 * L - 1)
    check(lean_sum == closed, f"Qcnt closed form L={L}")
    exact = sum(4 ** r * (0 if r > L else falling(L - 1, r - 1))
                for r in range(1, 10))
    check(exact <= lean_sum, f"exact queries <= Qcnt L={L}")

if failures:
    print(f"FAIL: {len(failures)} of {checks} checks failed")
    for f in failures[:20]:
        print("  ", f)
    raise SystemExit(1)
print(f"OK: {checks} exact checks passed")
