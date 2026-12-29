#!/usr/bin/env python3
"""Finite checks for bl-balanced-fullprofile-polar-506.md (stdlib only)."""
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


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / 1.255)


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    L = len(S)
    return [mm(rot(g, r), S) for r in range(L)]


def comp(w):
    d = {a: 0 for a in ALPH}
    for c in w:
        d[c] += 1
    return tuple(d[a] for a in ALPH)


def is_primitive(w):
    L = len(w)
    for dd in range(1, L):
        if L % dd == 0 and rot(w, dd) == w:
            return False
    return True


def is_balanced_comp(w):
    L = len(w)
    if L % 4 != 0:
        return False
    q = L // 4
    c = comp(w)
    return c == (q, q, q, q)


def beta_of_profile(e):
    return sum(F ** x for x in e)


def phi_formula(L, e1, e2):
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
    cap = L - e2
    if cap <= 0:
        return n * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    phi = k * (F ** e2)
    if rem > 0:
        phi += F ** (L - rem)
    rest = n - k - (1 if rem > 0 else 0)
    phi += rest * (F ** L)
    return phi


def upper_bound(L, e1, e2):
    return (F ** e1) + (F ** e2) + phi_formula(L, e1, e2)


def lower_bound(L, e1, e2):
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    avg = M / n
    return (F ** e1) + (F ** e2) + n * (F ** avg)


def brute_max_phi(L, e1, e2):
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    best = [None]

    def rec(start, remaining, k, acc):
        if k == 0:
            if remaining == 0:
                val = sum(F ** x for x in acc)
                if best[0] is None or val > best[0]:
                    best[0] = val
            return
        for v in range(start, L + 1):
            rest = remaining - v
            if rest < (k - 1) * v or rest > (k - 1) * L:
                continue
            acc.append(v)
            rec(v, rest, k - 1, acc)
            acc.pop()

    rec(e2, M, n, [])
    return best[0]


def all_balanced_words(L):
    q = L // 4
    res = []

    def rec(pos, counts, cur):
        if pos == L:
            if all(c == q for c in counts):
                res.append(''.join(cur))
            return
        for i, ch in enumerate(ALPH):
            if counts[i] < q:
                counts[i] += 1
                cur.append(ch)
                rec(pos + 1, counts, cur)
                cur.pop()
                counts[i] -= 1

    rec(0, [0, 0, 0, 0], [])
    return res


def sample_balanced(L, rng):
    q = L // 4
    base = list('A' * q + 'C' * q + 'G' * q + 'T' * q)
    rng.shuffle(base)
    return ''.join(base)


def check_pair(g, S, tag):
    L = len(S)
    if not (is_primitive(g) and is_primitive(S)):
        return
    if canon(g) == canon(S):
        return
    if not (is_balanced_comp(S) and is_balanced_comp(g)):
        return
    e = profile(g, S)
    Q = sum(comp(S)[i] * comp(g)[i] for i in range(4))
    check(sum(e) == L * L - Q, "C sum identity " + tag)
    check(Q == L * L // 4, "C Q " + tag)
    check(sum(e) == 3 * L * L // 4, "C sum=3L^2/4 " + tag)
    se = sorted(e)
    e1v, e2v = se[0], se[1]
    b = beta_of_profile(e)
    ub = upper_bound(L, e1v, e2v)
    lb = lower_bound(L, e1v, e2v)
    check(lb - 1e-9 <= b <= ub + 1e-9, "C beta in [lb,ub] " + tag)
    if ub <= 0.40 + 1e-12:
        check(b <= 0.40 + 1e-9, "C upper-certifies SEP* " + tag)


# [A]
check(LN1F >= 1.255 and LN1F <= 1.256, "A ln(1/f)")
check(abs(F - 0.28499) < 0.001, "A f")
check(F + 0.115 < 0.40, "A contrapositive algebra")
for L in [4, 8, 12, 16, 20, 100]:
    val = (L - 1) * (F ** d2_log(L))
    check(abs(val - 0.115) < 1e-9, "A d2_log identity L=" + str(L))
    val2 = L * (F ** d_log(L))
    check(abs(val2 - 0.40) < 1e-9, "A d_log identity L=" + str(L))
    check(d_log(L) + d2_log(L) <= tau_star(L) + 1e-9, "A sum<=tau* L=" + str(L))

# [B]
for L in [4, 8]:
    dl = d_log(L)
    d2 = d2_log(L)
    for e1 in range(1, int(dl) + 2):
        for e2 in range(e1, int(d2) + 2):
            M = 3 * L * L // 4 - e1 - e2
            n = L - 2
            if M < n * e2 or M > n * L:
                continue
            bf = brute_max_phi(L, e1, e2)
            if bf is None:
                continue
            fm = phi_formula(L, e1, e2)
            check(abs(fm - bf) < 1e-12, "B phi formula vs brute L=" + str(L) + " e1=" + str(e1) + " e2=" + str(e2))
            ub = upper_bound(L, e1, e2)
            check(abs(ub - (F ** e1 + F ** e2 + bf)) < 1e-12, "B upper consistency L=" + str(L) + " e1=" + str(e1) + " e2=" + str(e2))

# [C]
random.seed(5063311)

words4 = all_balanced_words(4)
check(len(words4) == 24, "C L=4 balanced count")
for S in words4[:6]:
    for g in words4[:6]:
        if canon(S) == canon(g):
            continue
        check_pair(g, S, "L4")

words8 = all_balanced_words(8)
check(len(words8) == 2520, "C L=8 balanced count")
seen = set()
reps8 = []
for w in words8:
    c = canon(w)
    if c not in seen:
        seen.add(c)
        reps8.append(w)
# Balanced equal-composition pairs cannot have a single closest alignment:
# one Hamming mismatch between equal-composition words is impossible.
# (R-BBFP-1 / R-BBFP-4.) Exhaustive over canonical reps for L=8:
bad_e1 = 0
bad_11 = 0
for S in reps8:
    for g in reps8:
        if canon(S) == canon(g):
            continue
        se = sorted(profile(g, S))
        if se[0] == 1:
            bad_e1 += 1
        if se[0] == 1 and se[1] == 1:
            bad_11 += 1
check(bad_e1 == 0, "C L=8 no balanced pair has e1=1 (composition)")
check(bad_11 == 0, "C L=8 no balanced pair has e1=e2=1 (composition)")
for S in reps8[:25]:
    for g in words8[:60]:
        if canon(S) == canon(g):
            continue
        check_pair(g, S, "L8")

rng = random.Random(5063312)
for _ in range(1500):
    S = random.choice(words8)
    g = random.choice(words8)
    if canon(S) == canon(g):
        continue
    check_pair(g, S, "L8rand")

for L in (12, 16):
    rng = random.Random(506 + L)
    for _ in range(800):
        S = sample_balanced(L, rng)
        g = sample_balanced(L, rng)
        if canon(S) == canon(g):
            continue
        check_pair(g, S, "L" + str(L))

# [D]
print("  [D] non-certified (upper>0.40) (e1,e2) pairs by L:")
for L in [8, 12, 16, 20, 40]:
    dl = d_log(L)
    d2 = d2_log(L)
    open_list = []
    forced_list = []
    # Feasible balanced pairs have e1>=2 (R-BBFP-1); e1=1 is impossible.
    for e1 in range(2, int(dl) + 2):
        for e2 in range(e1, int(d2) + 2):
            M = 3 * L * L // 4 - e1 - e2
            n = L - 2
            if M < n * e2 or M > n * L:
                continue
            ub = upper_bound(L, e1, e2)
            lb = lower_bound(L, e1, e2)
            if ub > 0.40:
                open_list.append((e1, e2, round(ub, 4)))
            if lb > 0.40:
                forced_list.append((e1, e2, round(lb, 4)))
    print("    L=" + str(L) + ": open=" + str(open_list) + " forced_nonSEP*=" + str(forced_list))
    # No forced non-SEP* feasible profile: lower bound for first feasible
    # case (2,2) is < 0.40 (R-BBFP-2). e1=1 never occurs.

if MUTATE:
    check(False, "MUTATION forced failure")

if FAILS:
    if MUTATE:
        print("MUTATION FAIL")
    print("FAIL: " + str(len(FAILS)) + " failures, " + str(N_CHECKS) + " checks")
    for msg in FAILS[:20]:
        print(" - " + msg)
    sys.exit(1)
if MUTATE:
    print("MUTATION PASS (unexpected)")
    sys.exit(1)
print("OK: " + str(N_CHECKS) + " checks")
