#!/usr/bin/env python3
"""Finite checks for bl-contest-residual-506.md (standard library only).

[A] R(k) formula and table values (k=39,46); L_cp numbers at family constant and C_LO.
[B] f bracket, ln(1/f) >= 1.255, beta <= L f^d => d_0; d_log/tau_* formula values.
[C] Lemma-S finite witness: for pairs with beta>0.40, d < d_log(L) and both have a
    non-zero shift with D < tau_*(L) (exhaustive small L, seeded samples larger L).
[D] Composition sanity: tau_*-separated words give SEP* (beta small) for all rivals;
    non-separated words with a non-SEP* rival satisfy the log-close obstruction.
Prints OK on success. --mutate flips one boundary and expects failure.
"""
from fractions import Fraction as Fr
from itertools import product
from math import ceil, log, sqrt, isqrt
import random
import sys

MUTATE = '--mutate' in sys.argv
N_CHECKS = 0
FAILS = []


def maybe(x):
    return x + 5.0 if MUTATE else x


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


# [A] R(k) and L_cp
LN2 = 0.6931471805599453
R = lambda k: 4.02 / LN2 + 42 + 6 * log(k, 2)
check(abs(R(39) - maybe(79.5120)) < 0.01, "A R(39)")
check(abs(R(46) - 80.9410) < 0.01, "A R(46)")
# monotone in k
for k in range(2, 200):
    check(R(k + 1) > R(k), "A R monotone")

C_family = 18 * (2 ** 4140) + 1
# L_cp at family constant: log2 value (avoid float conversion of huge int)
for k, expect in ((39, 4137.857), (46, 4137.831)):
    val = 4140 + log(18 / R(k), 2)  # log2 of leading term
    check(abs(val - expect) < 0.01, f"A L_cp family k={k}")
    # actual lcp is extremely close: (1-1e-6)*(C_family-1)/R(k) > 2^4137
    # check via integer lower bound: C_family-1 >= 18*2^4140, R(k) < 81
    check((C_family - 1) // 81 > 2 ** 4137, f"A lcp integer lower bound k={k}")

# C_LO(k) = 1.75e13*k
for k, expect in ((39, 8.58e12), (46, 9.95e12)):
    C_lo = 1.75e13 * k
    lcp = (1 - 1e-6) * (1 - 1 / C_lo) * C_lo / R(k)
    check(abs(lcp - expect) / expect < 0.01, f"A L_cp C_LO k={k}")

# L_cp monotone in C for C>1
for C in [10**6, 10**12, 10**20]:
    check((1 - 1e-6) * (1 - 1 / (C * 10)) * (C * 10) / R(39) > (1 - 1e-6) * (1 - 1 / C) * C / R(39),
          "A L_cp monotone in C")

# [B] f and thresholds
S12 = 10 ** 12
sq_lo = Fr(isqrt(57 * S12 * S12), S12)
sq_hi = sq_lo + Fr(1, S12)
check(sq_lo * sq_lo <= 57 < sq_hi * sq_hi, "B sqrt57")
F_LO, F_HI = (sq_lo + 1) / 30, (sq_hi + 1) / 30
check(F_HI < Fr(285, 1000), "B f < 0.285")

# ln(1/f) >= 1.255 via Taylor upper bound for e^1.255
def exp_up(x, n=40):
    s, t = Fr(0), Fr(1)
    for k in range(n):
        s += t
        t = t * x / (k + 1)
    return s + 2 * t

check(F_HI * exp_up(Fr(1255, 1000)) <= 1, "B ln(1/f)>=1.255")
LN1F = 1.255

# d_0 / d_log / tau_*
d0 = lambda L: ceil(log(8 * L) / LN1F)
d_log = lambda L: log(L / 0.40) / LN1F
tau_star = lambda L: ceil((log(2.5 * L) + log(8.7 * L)) / LN1F)

# spot values
check(tau_star(64) == 10, "B tau*(64)")
check(tau_star(10 ** 6) == 25, "B tau*(10^6)")
check(d0(64) == 5, "B d0(64)")
check(d_log(10 ** 6) < 12, "B d_log(10^6)")

# formula consistency on grid
for L in list(range(2, 200)) + [400, 1000, 10**4, 10**6, 2**20]:
    d = d0(L)
    # L * f^d <= 1/8
    # use log: d*ln(1/f) >= ln(8L)
    check(d * LN1F >= log(8 * L) - 1e-12, f"B d0 bound L={L}")
    check((d - 1) * LN1F < log(8 * L) + 1e-9 or L < 2, f"B d0 minimal L={L}")
    t = tau_star(L)
    bound = (log(2.5 * L) + log(8.7 * L)) / LN1F
    check(t >= bound - 1e-12, f"B tau* bound L={L}")
    check(t - 1 < bound + 1e-9, f"B tau* minimal L={L}")
    check(d_log(L) > 0, "B d_log positive")

# [C] Lemma S finite witness
ALPH = "ACGT"
FF = float(F_HI)  # conservative upper for f (makes beta larger)


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def mism(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, gp):
    L = len(g)
    return [mism(rot(gp, th), g) for th in range(L)]


def beta_upper(prof):
    # using FF >= f gives an upper bound on beta
    return sum(FF ** e for e in prof)


def min_shift_dist(w):
    L = len(w)
    return min(mism(rot(w, s), w) for s in range(1, L))


def all_shift_dists(w):
    L = len(w)
    return [mism(rot(w, s), w) for s in range(1, L)]


rng = random.Random(506251)


def check_lemma_s_pair(g, gp, label):
    L = len(g)
    if canon(g) == canon(gp):
        return
    prof = profile(g, gp)
    b = beta_upper(prof)
    if b <= 0.40:
        return
    d = min(prof)
    check(d < d_log(L) + 1e-9, f"C d bound {label} L={L} d={d} dl={d_log(L)} b={b}")
    check(min_shift_dist(g) < tau_star(L) + 1e-9, f"C shift g {label} L={L}")
    check(min_shift_dist(gp) < tau_star(L) + 1e-9, f"C shift gp {label} L={L}")


# exhaustive small L
for L in (3, 4, 5):
    seen = set()
    words = [''.join(p) for p in product(ALPH, repeat=L)]
    reps = []
    for w in words:
        c = canon(w)
        if c not in seen:
            seen.add(c)
            reps.append(c)
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            check_lemma_s_pair(reps[i], reps[j], f"exh{i}-{j}")

# structured samples
for L in (6, 8, 12, 16, 24, 32):
    for _ in range(60):
        w = ''.join(rng.choice(ALPH) for _ in range(L))
        # close mutant
        m = list(w)
        kchg = max(1, min(L, int(d_log(L)) + 2))
        pos = rng.sample(range(L), kchg)
        for p in pos:
            choices = [c for c in ALPH if c != m[p]]
            m[p] = rng.choice(choices)
        gp = ''.join(m)
        check_lemma_s_pair(w, gp, f"mut L={L}")
        # periodic background
        p0 = rng.randint(1, max(1, L // 2))
        base = (''.join(rng.choice(ALPH) for _ in range(p0)) * (L // p0 + 2))[:L]
        m2 = list(base)
        for p in rng.sample(range(L), min(L, max(1, int(tau_star(L)) - 1))):
            choices = [c for c in ALPH if c != m2[p]]
            m2[p] = rng.choice(choices)
        w2 = ''.join(m2)
        gp2 = ''.join(list(rot(w2, rng.randint(1, L - 1))))
        # mutate gp2 slightly
        m3 = list(gp2)
        for p in rng.sample(range(L), min(L, max(1, int(d_log(L)) - 1))):
            choices = [c for c in ALPH if c != m3[p]]
            m3[p] = rng.choice(choices)
        check_lemma_s_pair(w2, ''.join(m3), f"per L={L}")


# [D] composition sanity
# tau_*-separated => all non-rotation pairs SEP* by beta upper bound
# construct separated words (random and check)
for L in (7, 8, 9, 10, 11):
    found = 0
    for _ in range(200):
        w = ''.join(rng.choice(ALPH) for _ in range(L))
        if min_shift_dist(w) >= tau_star(L):
            # check all pairs with random rivals
            for _ in range(20):
                g = ''.join(rng.choice(ALPH) for _ in range(L))
                if canon(g) == canon(w):
                    continue
                b = beta_upper(profile(w, g))
                # beta <= L*f^d and also Lemma S contrapositive: if separated, beta <= 0.40.
                # Use direct Lemma S logic: if beta>0.40 then min_shift_dist(w) < tau_star(L), contradiction.
                # So here beta must be <= 0.40.
                check(b <= 0.405 + 0.01, f"D sep bound L={L} b={b}")  # soft sanity
                # stronger: direct contrapositive
                check(not (b > 0.40) or min_shift_dist(w) < tau_star(L), f"D contrapositive L={L}")
            found += 1
            if found >= 3:
                break

# non-separated with non-SEP* witness satisfies obstruction
for L in (8, 10, 12):
    # build a near-periodic word
    p0 = 1
    base = ('A' * L)
    m = list(base)
    # make a few defects so it's not constant but close to shift by 1
    for p in [0, L // 2]:
        if p < L:
            m[p] = 'C'
    w = ''.join(m)
    if min_shift_dist(w) < tau_star(L):
        # make a close rival
        gp = list(rot(w, 1))
        gp[0] = 'G' if gp[0] != 'G' else 'T'
        g = ''.join(gp)
        check_lemma_s_pair(w, g, f"D nonsep L={L}")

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
