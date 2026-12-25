#!/usr/bin/env python3
"""Finite checks for nearper-contest-residual-506.md (standard library only).

[A] Lemma L: truncation level K and bounds on a grid.
[B] Proposition BL: exact t=3 crossover L <= 709 vs 710.
[C] tau_*(L) and d_log(L) formula values.
[D] Lemma CP: coset-walk profile equals direct profile.
[E] Lemma S (near-twin-narrow): D_B >= 0.435555/L^2 on small exact laws.
Prints OK on success. --mutate fails.
"""
from fractions import Fraction as Fr
from math import gcd, log, sqrt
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


# [A] Lemma L truncation
def K_of(m, L):
    target = 16 * m * L * L
    K = 0
    p = 1
    while p < target:
        p *= 57
        K += 1
    return K


for m in (1, 10, 100):
    for L in (2, 5, 10, 50, 100, 1000):
        K = K_of(m, L)
        target = 16 * m * L * L
        check(57 ** K >= target, f"A 57^K>=target m={m} L={L}")
        if K > 0:
            check(57 ** (K - 1) < target, f"A K minimal m={m} L={L}")
        # L * 57^{-(K+1)} <= 1/(16 m L)  <=>  16 m L^2 <= 57^{K+1}
        check(16 * m * L * L <= 57 ** (K + 1), f"A truncation inequality m={m} L={L}")
        # N_K <= 912 m L^3  (via 57^K <= 57*target = 912 m L^2)
        check(L * 57 ** K <= 912 * m * L ** 3 + 1, f"A N_K bound m={m} L={L}")

# [B] Proposition BL exact t=3 crossover
LN2 = 0.6931471805599453


def DB_lower(L):
    return 0.435555 / (L * L)


def thr(L, t):
    return 4.14 * t / (1.5e6 * (t + log(L)) - 1)


CROSS = 708 if MUTATE else 709
for L in (708, 709, 710, 711):
    if L <= CROSS:
        check(DB_lower(L) >= thr(L, 3) - 1e-15, f"B crossover lower L={L}")
    else:
        check(DB_lower(L) < thr(L, 3) + 1e-15, f"B crossover upper L={L}")

# [C] tau_*(L) and d_log(L)
LN1F = 1.255


def tau_star(L):
    return int(__import__("math").ceil((log(2.5 * L) + log(8.7 * L)) / LN1F))


def d_log(L):
    return log(L / 0.40) / LN1F


# mutation: flip one expected value
EXPECTED_TAU = 26 if MUTATE else 25
check(tau_star(10 ** 6) == EXPECTED_TAU, "C tau*(10^6)")
check(tau_star(64) == 10, "C tau*(64)")
check(d_log(10 ** 6) < 12, "C d_log(10^6)")
for L in (2, 3, 5, 10, 100, 1000, 10 ** 4):
    t = tau_star(L)
    bound = (log(2.5 * L) + log(8.7 * L)) / LN1F
    check(t >= bound - 1e-12, f"C tau* bound L={L}")
    check(t - 1 < bound + 1e-9, f"C tau* minimal L={L}")
    check(d_log(L) > 0, f"C d_log positive L={L}")

# [D] Lemma CP coset-walk profile
import math as _m


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def direct_profile(Y, g):
    L = len(Y)
    return [sum(1 for j in range(L) if Y[j] == g[(j + phi) % L]) for phi in range(L)]


def coset_profile(Y, g, s):
    L = len(Y)
    defect = [i for i in range(L) if g[i] != g[(i + s) % L]]
    g0 = _m.gcd(s, L)
    Lp = L // g0
    prof = [0] * L
    for r in range(g0):
        base = sum(1 for j in range(L) if Y[j] == g[(j + r) % L])
        cur = base
        prof[r] = cur
        for k in range(1, Lp):
            phi = (r + (k - 1) * s) % L
            delta = 0
            for i in defect:
                yp = Y[(i - phi) % L]
                if yp == g[(i + s) % L]:
                    delta += 1
                if yp == g[i]:
                    delta -= 1
            cur += delta
            prof[(r + k * s) % L] = cur
    return prof


rng = random.Random(506252)
ALPH = "ACGT"

# random small words
for _ in range(200):
    L = rng.randint(2, 12)
    Y = "".join(rng.choice(ALPH) for _ in range(L))
    g = "".join(rng.choice(ALPH) for _ in range(L))
    s = rng.randint(1, L - 1)
    dp = direct_profile(Y, g)
    cp = coset_profile(Y, g, s)
    check(dp == cp, "D coset identity random")

# near-periodic structured words
for L in (8, 12, 16, 24, 40, 60):
    for _ in range(20):
        # near-periodic base with a few defects
        p0 = rng.randint(1, max(1, L // 3))
        base = ("".join(rng.choice(ALPH) for _ in range(p0)) * (L // p0 + 2))[:L]
        m = list(base)
        D = max(1, min(L, tau_star(L) - 1 if tau_star(L) > 1 else 1))
        for pos in rng.sample(range(L), min(L, D)):
            choices = [c for c in ALPH if c != m[pos]]
            m[pos] = rng.choice(choices)
        g = "".join(m)
        Y = "".join(rng.choice(ALPH) for _ in range(L))
        s = rng.randint(1, L - 1)
        dp = direct_profile(Y, g)
        cp = coset_profile(Y, g, s)
        check(dp == cp, f"D coset identity near-periodic L={L}")

# [E] Lemma S lower bound D_B >= 0.435555/L^2 on small exact laws
def qlaw(g):
    L = len(g)
    # read law over all y in ALPH^L: q(y) = (1/L) sum_phi K^L(y, rot_phi g)
    # K(a,b) = 19/20 if a==b else 1/60
    from fractions import Fraction as F

    def K(a, b):
        return F(19, 20) if a == b else F(1, 60)

    # enumerate y
    res = {}
    for y_tuple in __import__("itertools").product(ALPH, repeat=L):
        y = "".join(y_tuple)
        total = F(0)
        for phi in range(L):
            rg = rot(g, phi)
            prob = F(1)
            for a, b in zip(y, rg):
                prob *= K(a, b)
            total += prob
        res[y] = total / L
    return res


import itertools

for L in (3, 4):
    reps = []
    seen = set()
    for w in itertools.product(ALPH, repeat=L):
        w = "".join(w)
        c = min(rot(w, s) for s in range(L))
        if c not in seen:
            seen.add(c)
            reps.append(c)
    for i in range(min(len(reps), 12)):
        for j in range(i + 1, min(len(reps), 12)):
            g = reps[i]
            gp = reps[j]
            if min(rot(g, s) for s in range(L)) == min(rot(gp, s) for s in range(L)):
                continue
            qg = qlaw(g)
            qgp = qlaw(gp)
            bc = sum(__import__("math").sqrt(float(qg[y]) * float(qgp[y])) for y in qg)
            # avoid log(0)
            if bc <= 0:
                continue
            db = -log(bc)
            check(db >= 0.435555 / (L * L) - 1e-9, f"E Lemma S bound L={L}")

if MUTATE:
    if FAILS:
        print("MUTATION FAIL")
        sys.exit(1)
    print("MUTATION UNDETECTED")
    sys.exit(0)

if FAILS:
    print("FAIL", len(FAILS), "first:", FAILS[0])
    sys.exit(1)
print(f"OK: {N_CHECKS} checks")
