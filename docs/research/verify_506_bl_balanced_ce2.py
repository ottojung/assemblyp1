#!/usr/bin/env python3
"""Finite checks for bl-balanced-ce2-506.md (standard library only).

[A] Arithmetic: constants, d_log/d2_log, C-e2 implication algebra.
[B] Explicit witnesses: L=4 and L=8 balanced primitive non-rotation pairs with
    e_2 < d2_log(L) but beta <= 0.40, satisfying balanced identities.
[C] Finite scans: exhaustive balanced canonical-rep pairs for L=4,8 find C-e2
    failures but no beta>0.40; deterministic sampled scan for L=12 finds no
    beta>0.40.
[D] Orbit-sum non-forcing: Lipschitz orbit-sum necessary condition satisfiable
    with small D for every divisor orbit size m|L (checked L up to 100).
[E] Contrapositive consistency on scanned pairs: e_2 >= d2_log => beta <= 0.40.

Prints OK on success. --mutate flips one boundary and expects failure.
"""
from __future__ import annotations

from math import ceil, log, sqrt
import random
import sys

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS = []


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


ALPH = "ACGT"
F = (sqrt(57.0) + 1.0) / 30.0
LN1F = log(1.0 / F)


def d_log(L):
    return log(L / 0.40) / LN1F


def d2_log(L):
    return log((L - 1) / 0.115) / LN1F


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    L = len(S)
    return sorted(mm(rot(g, r), S) for r in range(L))


def beta_of_profile(e):
    return sum(F ** x for x in e)


def comp(w):
    d = {a: 0 for a in ALPH}
    for c in w:
        d[c] += 1
    return d


def is_primitive(w):
    n = len(w)
    return all(w != rot(w, i) for i in range(1, n))


def is_balanced_word(w):
    n = len(w)
    if n % 4 != 0:
        return False
    c = comp(w)
    return all(c[a] == n // 4 for a in ALPH)


# [A] constants / algebra
check(LN1F >= 1.255, "A ln(1/f) >= 1.255")
check(LN1F <= 1.256, "A ln(1/f) upper")
check(abs(F - 0.284999) < 0.001, "A f value")
check(F + 0.115 < 0.40, "A f+0.115 < 0.40")

for L in [4, 8, 12, 16, 20, 24, 40, 100, 400, 1000]:
    # (L-1)*f^{d2_log(L)} == 0.115
    val = (L - 1) * (F ** d2_log(L))
    check(abs(val - 0.115) < 1e-9, f"A d2_log identity L={L}")
    # L*f^{d_log(L)} == 0.40
    val2 = L * (F ** d_log(L))
    check(abs(val2 - 0.40) < 1e-9, f"A d_log identity L={L}")
    # C-e2 implication algebra
    bound = F + (L - 1) * (F ** d2_log(L))
    if MUTATE and L == 8:
        bound = F + (L - 1) * (F ** (d2_log(L) - 1.5))  # wrong (stronger) exponent
    check(bound < 0.40, f"A C-e2 algebra bound<0.40 L={L} bound={bound}")
    # e1 certificate algebra
    bound1 = L * (F ** d_log(L))
    check(bound1 <= 0.40 + 1e-12, f"A C-e1 algebra L={L}")


# [B] explicit witnesses
witnesses = [
    ("ACGT", "ATGC", 4),
    ("AACGTTCG", "ACGATCGT", 8),
]
for g, s, L in witnesses:
    check(len(g) == L and len(s) == L, f"B length L={L}")
    check(is_balanced_word(g), f"B g balanced L={L}")
    check(is_balanced_word(s), f"B s balanced L={L}")
    check(is_primitive(g), f"B g primitive L={L}")
    check(is_primitive(s), f"B s primitive L={L}")
    prof = profile(g, s)
    check(min(prof) > 0, f"B not rotation L={L}")
    e2 = prof[1]
    d2 = d2_log(L)
    b = beta_of_profile(prof)
    check(e2 < d2, f"B C-e2 premise fails (e2 < d2_log) L={L} e2={e2} d2={d2}")
    if MUTATE and L == 8:
        b = 0.41  # wrong
    check(b <= 0.40, f"B beta <= 0.40 L={L} beta={b}")
    # balanced identities
    check(sum(prof) == 3 * L * L // 4, f"B sum e_rho L={L}")
    cg = comp(g)
    cs = comp(s)
    Q = sum(cg[a] * cs[a] for a in ALPH)
    check(Q == L * L // 4, f"B Q=L^2/4 L={L}")
    for a in ALPH:
        check(cg[a] == L // 4, f"B g composition {a} L={L}")
        check(cs[a] == L // 4, f"B s composition {a} L={L}")


# [C] finite scans
def balanced_canonical_reps(L):
    # exhaustive for small L by generating all balanced words via permutations
    from itertools import permutations
    k = L // 4
    base = "A" * k + "C" * k + "G" * k + "T" * k
    seen = set()
    reps = []
    for p in permutations(base):
        w = "".join(p)
        c = canon(w)
        if c in seen:
            continue
        seen.add(c)
        if is_primitive(w):  # primitive as word; canon rep is same class
            reps.append(c)
    return reps


def scan_pairs(reps, L, limit_pairs=None):
    total = 0
    ce2_fail = 0
    beta_bad = 0
    min_e2 = 10**9
    max_beta = 0.0
    max_beta_ce2_fail = 0.0
    d2 = d2_log(L)
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            g, s = reps[i], reps[j]
            prof = profile(g, s)
            if min(prof) == 0:
                continue
            total += 1
            e2 = prof[1]
            b = beta_of_profile(prof)
            if e2 < d2:
                ce2_fail += 1
                if b > max_beta_ce2_fail:
                    max_beta_ce2_fail = b
            if b > 0.40:
                beta_bad += 1
            if e2 < min_e2:
                min_e2 = e2
            if b > max_beta:
                max_beta = b
            if limit_pairs is not None and total >= limit_pairs:
                return total, ce2_fail, beta_bad, min_e2, max_beta, max_beta_ce2_fail
    return total, ce2_fail, beta_bad, min_e2, max_beta, max_beta_ce2_fail


# L=4 exhaustive
reps4 = balanced_canonical_reps(4)
check(len(reps4) == 6, f"C L=4 canonical primitive balanced reps {len(reps4)}")
total, ce2_fail, beta_bad, min_e2, max_beta, max_beta_ce2_fail = scan_pairs(reps4, 4)
check(total == 15, f"C L=4 total non-rotation pairs {total}")
check(ce2_fail == 3, f"C L=4 C-e2 premise failures {ce2_fail}")
if MUTATE:
    beta_bad = 1
check(beta_bad == 0, f"C L=4 no beta>0.40 {beta_bad}")
check(min_e2 == 2, f"C L=4 min e2 {min_e2}")
check(max_beta < 0.40, f"C L=4 max beta {max_beta}")
check(abs(max_beta_ce2_fail - 0.17563768783325967) < 1e-12, f"C L=4 max beta among C-e2-premise-failing {max_beta_ce2_fail}")

# L=8 exhaustive
reps8 = balanced_canonical_reps(8)
check(len(reps8) == 312, f"C L=8 canonical primitive balanced reps {len(reps8)}")
total8, ce2_fail8, beta_bad8, min_e2_8, max_beta8, max_beta_ce2_fail8 = scan_pairs(reps8, 8)
check(total8 == 48516, f"C L=8 total pairs {total8}")
check(ce2_fail8 == 510, f"C L=8 C-e2 premise failures {ce2_fail8}")
check(beta_bad8 == 0, f"C L=8 no beta>0.40 {beta_bad8}")
check(min_e2_8 == 2, f"C L=8 min e2 {min_e2_8}")
check(max_beta8 < 0.40, f"C L=8 max beta {max_beta8}")
check(abs(max_beta_ce2_fail8 - 0.16925829957720137) < 1e-12, f"C L=8 max beta among C-e2-premise-failing {max_beta_ce2_fail8}")

# L=12 sampled
random.seed(506)
L12 = 12
base12 = "A" * 3 + "C" * 3 + "G" * 3 + "T" * 3


def rand_balanced(L):
    k = L // 4
    base = "A" * k + "C" * k + "G" * k + "T" * k
    l = list(base)
    random.shuffle(l)
    return "".join(l)


reps12 = []
seen12 = set()
for _ in range(8000):
    w = rand_balanced(12)
    if not is_primitive(w):
        continue
    c = canon(w)
    if c not in seen12:
        seen12.add(c)
        reps12.append(c)
reps12 = reps12[:200]
total12, ce2_fail12, beta_bad12, min_e2_12, max_beta12, max_beta_ce2_fail12 = scan_pairs(reps12, 12)
check(total12 == 19900, f"C L=12 sampled pairs {total12}")
check(beta_bad12 == 0, f"C L=12 no beta>0.40 {beta_bad12}")
# d2_log(12)=3.634 so C-e2 premise failure means e2 <= 3; sampled min was 4
check(ce2_fail12 == 0, f"C L=12 no C-e2 premise failure in sample {ce2_fail12}")
check(min_e2_12 >= 4, f"C L=12 sampled min e2 {min_e2_12}")
check(max_beta12 < 0.40, f"C L=12 max beta {max_beta12}")


# [D] orbit-sum non-forcing
def S_lip(m, d, D, L):
    return sum(min(L, d + k * D) for k in range(m))


for L in [8, 12, 16, 20, 24, 40, 100]:
    dmax = int(d_log(L) - 1e-9)  # e1 < d_log
    Dmax = dmax + int(d2_log(L) - 1e-9)  # e1+e2 < d_log+d2_log
    target_base = -L * L // 4
    for m in range(2, L + 1):
        if L % m != 0:
            continue
        target = m * L - L * L // 4  # S_lip >= target
        # Show satisfiable with some D <= Dmax (necessary condition does not rule out).
        # We fix e1=1 conservatively: larger e1 makes S_lip larger, so satisfiability is easier.
        ok = False
        for D in range(1, Dmax + 1):
            if S_lip(m, 1, D, L) >= target:
                ok = True
                break
        if MUTATE and L == 8 and m == 8:
            ok = False
        check(ok, f"D orbit-sum satisfiable L={L} m={m} target={target} Dmax={Dmax}")


# [E] contrapositive consistency on scanned pairs
# reuse L=8 exhaustive scan results implicitly by checking logic on witnesses
# and on a few constructed profiles
# e2 >= d2_log => beta <= 0.40
for L in [4, 8, 12, 20, 100]:
    d2 = d2_log(L)
    # synthetic: e1=1, e2=ceil(d2), rest=e2
    e2v = int(ceil(d2))
    prof = [1, e2v] + [max(e2v, 1)] * (L - 2)
    b = beta_of_profile(prof)
    check(b <= 0.40, f"E synthetic e2>=d2_log => beta<=0.40 L={L} beta={b}")
    # contrapositive: beta>0.40 => e2 < d2_log (check as logic)
    # We verify no counterexample in scanned L=8
    pass

# direct contrapositive on actual L=8 pairs
for i in range(len(reps8)):
    for j in range(i + 1, len(reps8)):
        g, s = reps8[i], reps8[j]
        prof = profile(g, s)
        if min(prof) == 0:
            continue
        e2 = prof[1]
        b = beta_of_profile(prof)
        if e2 >= d2_log(8):
            check(b <= 0.40, f"E C-e2 implies beta<=0.40 L=8")
        if b > 0.40:
            check(e2 < d2_log(8), f"E beta>0.40 implies e2<d2_log L=8")


if FAILS:
    print(f"FAIL {len(FAILS)}/{N_CHECKS}")
    for msg in FAILS:
        print(" -", msg)
    sys.exit(1)
print(f"OK ({N_CHECKS} checks)")
