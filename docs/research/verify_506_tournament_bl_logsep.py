#!/usr/bin/env python3
"""Finite checks for tournament-bl-logsep-506.md (standard library only).

[A] constants: f = (sqrt 57 + 1)/30 bracketed by rationals; f < 0.285; ln(1/f) >= 1.255
    (exact, Taylor upper bound for e^1.255); 0.40 - f > 0.115; Lemma C margin.
[B] Chernoff step: exact law of the per-position difference, Pr[sum <= 0] <= f^e, e <= 60.
[C] Lemma V3: exact per-read vote error <= beta(g, g') under both hypotheses, for every
    ordered pair of distinct rotation classes at L = 3, 4 and a fixed sample at L = 5
    (integer weights; beta is evaluated with the rational lower bracket f_lo < f, which
    makes beta smaller, hence the check is stronger).
[D] Lemma S (structure of non-SEP* pairs): for every pair with beta > 0.40 (beta with f_hi,
    which is larger, so every pair the lemma covers is tested), d < ln(L/0.40)/ln(1/f) and
    both words have a nontrivial shift with fewer than tau_*(L) mismatches. Exhaustive over
    rotation-class pairs for L = 3..5, a fixed sample at L = 6, and seeded families at
    L = 16..80 (periodic backgrounds with defects, squares with defects, random words and
    their close mutants). A sanity check, not sharp: the bound rests on the analytic
    step and [E].
[E] tau_*(L), d_0(L) formulas against the real bounds, L = 2..10^6 on a grid.
[F] Lemma C: exact binomial tail Pr[Bin(m, 59/100) <= m/2] <= exp(-0.0162 m), m <= 300.
[G] Monte Carlo at L = 64 (seeded): a truth with separation in [tau_*, tau_0) (a square
    with mutations), close candidates; checks beta <= 0.40 and that the vote errors lie
    within a 5-sd binomial band of beta.
Prints a line starting with OK: on success, exits 1 on failure.
"""
from fractions import Fraction as Fr
from itertools import product
from math import isqrt, ceil, sqrt, log, exp, comb
import random
import sys

N_CHECKS = 0
FAILS = []


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


# ---------------- [A] constants ----------------
S12 = 10 ** 12
sq_lo = Fr(isqrt(57 * S12 * S12), S12)
sq_hi = sq_lo + Fr(1, S12)
check(sq_lo ** 2 <= 57 < sq_hi ** 2, "A sqrt57 bracket")
F_LO, F_HI = (sq_lo + 1) / 30, (sq_hi + 1) / 30
check(F_HI < Fr(285, 1000), "A f < 0.285")
check(Fr(40, 100) - F_HI > Fr(115, 1000), "A 0.40 - f > 0.115")


def exp_up(x, n=40):
    s, t = Fr(0), Fr(1)
    for k in range(n):
        s += t
        t = t * x / (k + 1)
    return s + 2 * t


check(F_HI * exp_up(Fr(1255, 1000)) <= 1, "A ln(1/f) >= 1.255")
check(2 * Fr(9, 100) ** 2 == Fr(162, 10000), "A Lemma C margin")
FF = float(F_HI)          # used only where a larger f makes the check stronger
LN1F = 1.255              # proven lower bound for ln(1/f)

# ---------------- [B] Chernoff step ----------------
law = {0: 1}
for e in range(1, 61):
    nw = {}
    for s, w in law.items():
        for x, c in ((1, 57), (-1, 1), (0, 2)):
            nw[s + x] = nw.get(s + x, 0) + w * c
    law = nw
    tail = Fr(sum(w for s, w in law.items() if s <= 0), 60 ** e)
    check(tail <= F_LO ** e, "B Chernoff e=%d" % e)

# ---------------- helpers ----------------
ALPH = "ACGT"


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def mism(x, y):
    return sum(a != b for a, b in zip(x, y))


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def profile(g, gp):
    """e_theta = mm(rot_theta g', g) for theta in Z_L."""
    return [mism(rot(gp, t), g) for t in range(len(g))]


def beta(es, fval):
    return sum(fval ** e for e in es)


def selfdist(w):
    return [mism(w, rot(w, s)) for s in range(1, len(w))]


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / LN1F)


def d0(L):
    return ceil(log(8 * L) / LN1F)


def d_bound(L):        # real bound: beta > 0.40 implies d < this
    return log(L / 0.40) / LN1F


def struct_check(g, gp, tag):
    L = len(g)
    es = profile(g, gp)
    b = beta(es, FF)
    if b <= 0.40:
        return 0
    d = min(es)
    check(d >= 1, "D d>=1 " + tag)
    check(d < d_bound(L), "D d small %s L=%d d=%d" % (tag, L, d))
    ts = tau_star(L)
    check(min(selfdist(g)) < ts, "D g near-periodic %s L=%d" % (tag, L))
    check(min(selfdist(gp)) < ts, "D g' near-periodic %s L=%d" % (tag, L))
    return 1


# ---------------- [C] Lemma V3 exact ----------------
rng = random.Random(5061)
vote_pairs = 0
for L in (3, 4, 5):
    reads = ["".join(t) for t in product(ALPH, repeat=L)]
    classes = sorted({canon(w) for w in reads})
    words = classes if L <= 4 else sorted(rng.sample(classes, 40))
    tot = L * 60 ** L
    Wt, Mn = {}, {}
    for w in words:
        rs = [rot(w, s) for s in range(L)]
        Wt[w] = [sum(57 ** (L - mism(y, r)) for r in rs) for y in reads]
        Mn[w] = [min(mism(y, r) for r in rs) for y in reads]
        check(sum(Wt[w]) == tot, "C weights")
    for g in words:
        for gp in words:
            if g == gp:
                continue
            vote_pairs += 1
            es = profile(g, gp)
            b = sum(F_LO ** e for e in es)
            eg = Fr(sum(Wt[g][i] for i in range(len(reads)) if Mn[g][i] > Mn[gp][i]), tot)
            egp = Fr(sum(Wt[gp][i] for i in range(len(reads)) if Mn[g][i] <= Mn[gp][i]), tot)
            check(eg <= b and egp <= b, "C V3 L=%d %s %s" % (L, g, gp))
            check(sorted(es) == sorted(profile(gp, g)), "C profile symmetric")

# ---------------- [D] Lemma S ----------------
nonsep = 0
struct_pairs = 0
for L in range(3, 7):
    classes = sorted({canon("".join(t)) for t in product(ALPH, repeat=L)})
    if L == 6:
        classes = sorted(rng.sample(classes, 120))
    for i, g in enumerate(classes):
        for gp in classes[i + 1:]:
            struct_pairs += 1
            nonsep += struct_check(g, gp, "exh")


def mutate(w, k, r):
    w = list(w)
    for p in r.sample(range(len(w)), k):
        w[p] = r.choice([c for c in ALPH if c != w[p]])
    return "".join(w)


fam = random.Random(20261224)
for L in (16, 24, 32, 48, 64, 80):
    for _ in range(60):
        kind = fam.randrange(3)
        if kind == 0:      # periodic background with defects
            p = fam.choice([1, 2, 3, 4, 5, 8])
            u = "".join(fam.choice(ALPH) for _ in range(p))
            base = (u * (L // p + 1))[:L]
            g = mutate(base, fam.randrange(0, 4), fam)
        elif kind == 1:    # square with defects
            h = L // 2
            u = "".join(fam.choice(ALPH) for _ in range(h))
            g = mutate(u + u + "A" * (L - 2 * h), fam.randrange(0, 4), fam)
        else:              # random word
            g = "".join(fam.choice(ALPH) for _ in range(L))
        for k in (1, 2, 3):
            gp = mutate(g, k, fam)
            if canon(gp) == canon(g):
                continue
            struct_pairs += 1
            nonsep += struct_check(g, gp, "fam")
check(nonsep > 0, "D some non-SEP* pairs exercised")

# ---------------- [E] formulas ----------------
grid = list(range(2, 3000)) + [int(1.15 ** k) for k in range(57, 100)]
for L in grid:
    ts = tau_star(L)
    real = (log(L / 0.40) + log((L - 1) / 0.115 if L > 1 else 1)) / LN1F
    check(ts >= real, "E tau_* >= real bound L=%d" % L)
    check(L * FF ** d0(L) <= 0.125 * (1 + 1e-9), "E d_0 L=%d" % L)
check(tau_star(64) == 10 and tau_star(10 ** 6) <= 26, "E sample values")

# ---------------- [F] Lemma C ----------------
pp = Fr(59, 100)
for m in range(1, 301):
    t = sum(comb(m, j) * pp ** j * (1 - pp) ** (m - j) for j in range(m // 2 + 1))
    check(float(t) <= exp(-0.0162 * m) * (1 + 1e-12), "F Lemma C m=%d" % m)

# ---------------- [G] Monte Carlo ----------------
mc = random.Random(64064)
L = 64
NR = 2000
tau0 = ceil(sqrt(L * log(4 * L + 4) / 0.4355)) + ceil(log(8 * L) / 1.255)
u = "".join(mc.choice(ALPH) for _ in range(32))
S = u + mutate(u, 12, mc)
sepS = min(selfdist(S))
check(tau_star(L) <= sepS < tau0, "G truth separation in [tau_*, tau_0): %d" % sepS)


def noisy(w):
    return "".join(c if mc.random() >= 0.05 else mc.choice([b for b in ALPH if b != c]) for c in w)


def minrot(y, w):
    return min(mism(y, rot(w, s)) for s in range(L))


lines = []
for k in (1, 2, 4):
    gp = mutate(S, k, mc)
    es = profile(S, gp)
    b = beta(es, FF)
    check(b <= 0.40, "G beta <= 0.40 (k=%d, beta=%.4f)" % (k, b))
    bad_s = bad_g = 0
    for _ in range(NR):
        y = noisy(rot(S, mc.randrange(L)))
        bad_s += minrot(y, S) > minrot(y, gp)
        y = noisy(rot(gp, mc.randrange(L)))
        bad_g += minrot(y, S) <= minrot(y, gp)
    es_, eg_ = bad_s / NR, bad_g / NR
    band = 5 * sqrt(max(b * (1 - b), 1e-4) / NR) + 3.0 / NR
    check(es_ <= b + band and eg_ <= b + band, "G vote errors within band k=%d" % k)
    lines.append("d=%d beta=%.4f err_S=%.4f err_g'=%.4f" % (min(es), b, es_, eg_))

if FAILS:
    for x in FAILS[:30]:
        print("FAIL:", x)
    print("FAILED %d of %d checks" % (len(FAILS), N_CHECKS))
    sys.exit(1)
print("Monte Carlo L=64, %d reads per hypothesis, truth separation %d (tau_*=%d, tau_0=%d):"
      % (NR, sepS, tau_star(64), tau0))
for s in lines:
    print("  " + s)
print("OK: %d checks passed (%d exact vote pairs; %d structure pairs, %d of them non-SEP*)"
      % (N_CHECKS, vote_pairs, struct_pairs, nonsep))
