#!/usr/bin/env python3
"""Independent audit checks for tournament-bl-sep-506.md (standard library only).

No code is shared with verify_506_tournament_bl_sep.py.

[A] exact constants (sqrt(57) by integer square roots, the Chernoff MGF in Q(sqrt 57),
    e^1.255 by a Taylor bound with remainder).
[B] exact law of the per-position difference sum, against f^e, e <= 60.
[C] exact per-read vote errors for every pair of rotation classes at L = 3, 4 and a
    fixed sample at L = 5, 6 (integer weights, no floats in the error), against the
    proof's intermediate bounds (V2: sum_theta f^{e_theta}; V1: (L+1)exp(-a^2 d^2/(2L))),
    and the decomposition of the mismatch difference (exact convolution check, L <= 4).
[D] thresholds d_1, tau_0 for L = 2..10^6 (grid), where the hypotheses can hold, and the
    read-count bookkeeping of repairs R-TS-2 and R-TS-4 (m_1 <= 129 t, guard vs X5(3)).
[E] Lemma C: exact binomial tail Pr[Bin(m, 59/100) <= m/2] <= exp(-0.0162 m), m <= 400.
[F] tournament logic: exhaustive over k <= 4 candidates, SEP patterns, outcomes.
[G] Monte Carlo at L = 64 (seeded, stated sample sizes): SEP close pairs and far pairs.
Prints a line starting with OK: on success, exits 1 on failure.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, ceil, sqrt, log, exp
import random
import sys

n_checks = 0
failures = []


def req(cond, msg):
    global n_checks
    n_checks += 1
    if not cond:
        failures.append(msg)


# ---------------- [A] constants ----------------
SC = 10 ** 12
r_lo = F(isqrt(57 * SC * SC), SC)          # r_lo <= sqrt(57)
r_hi = r_lo + F(1, SC)                      # sqrt(57) < r_hi
req(r_lo * r_lo <= 57 < r_hi * r_hi, "A sqrt57 bracket")
f_lo, f_hi = (r_lo + 1) / 30, (r_hi + 1) / 30
a = F(19, 20) - F(1, 60)
req(a == F(14, 15) == F(59, 60) - F(1, 20), "A a = 14/15")
req(a * a / 2 >= F(4355, 10000), "A a^2/2 >= 0.4355")
# f < 0.285 exactly  <=>  sqrt57 < 7.55  <=>  57 < 7.55^2
req(57 < F(755, 100) ** 2, "A f < 0.285")
req(f_hi + F(1, 8) < F(41, 100), "A f + 1/8 < 0.41")
# MGF at lambda = ln(sqrt57): numbers p + q sqrt57 as (p, q)
# 19/20 * e^-lambda = 19/(20 sqrt57) = (19/(20*57)) sqrt57
mgf = (F(1, 30), F(19, 20 * 57) + F(1, 60))
req(mgf == (F(1, 30), F(1, 30)), "A MGF = (sqrt57 + 1)/30")
# lambda optimal: derivative zero iff e^{2 lambda} = 57 (19/20 = 57/60)
req(F(19, 20) / F(1, 60) == 57, "A lambda optimal")
# ln(1/f) >= 1.255  <=>  f * e^{1.255} <= 1 ; Taylor upper bound for e^x, x = 1.255


def exp_upper(x, terms=40):
    s, t = F(0), F(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    return s + 2 * t  # remainder <= 2 * next term for x < terms/2


req(f_hi * exp_upper(F(1255, 1000)) <= 1, "A ln(1/f) >= 1.255")
req(F(59, 100) - F(1, 2) == F(9, 100) and 2 * F(9, 100) ** 2 == F(162, 10000),
    "A Lemma C margin")

# ---------------- [B] exact difference-sum law ----------------
# X = +1 w.p. 57/60, -1 w.p. 1/60, 0 w.p. 2/60; count with integer weights over 60^e
law = {0: 1}
for e in range(1, 61):
    new = {}
    for s, w in law.items():
        for x, c in ((1, 57), (-1, 1), (0, 2)):
            new[s + x] = new.get(s + x, 0) + w * c
    law = new
    le0 = F(sum(w for s, w in law.items() if s <= 0), 60 ** e)
    req(le0 <= f_lo ** e, "B Pr[sum<=0] <= f^e at e=%d" % e)
req(abs(F(1, 60) + F(2, 60) - F(1, 20)) == 0, "B e=1 tail is 1/20")

# ---------------- [C] exact vote errors at small L ----------------
AL = "ACGT"


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def mm(x, y):
    return sum(1 for p, q in zip(x, y) if p != q)


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


v1_nonvacuous = 0
v2_nonvacuous = 0
pairs_done = 0
rng = random.Random(506)
for L in (3, 4, 5, 6):
    reads = ["".join(t) for t in product(AL, repeat=L)]
    classes = sorted({canon(w) for w in reads})
    if L <= 4:
        words = classes
    else:
        words = rng.sample(classes, 36)
        # make sure far pairs are present: add words of a single letter pattern
        words += [w for w in ("A" * (L - 1) + "C", "G" * (L - 1) + "T",
                              "AC" * (L // 2) + "G" * (L % 2), "GT" * (L // 2) + "A" * (L % 2))
                  if canon(w) not in words]
        words = sorted({canon(w) for w in words})
    # integer weight: L * 60^L * P_w(y) = sum_phi 57^(L - mm(y, rot_phi w))
    W, M = {}, {}
    for w in words:
        rots = [rot(w, s) for s in range(L)]
        W[w] = [sum(57 ** (L - mm(y, r)) for r in rots) for y in reads]
        M[w] = [min(mm(y, r) for r in rots) for y in reads]
        req(sum(W[w]) == L * 60 ** L, "C law sums to 1")
    tot = L * 60 ** L
    for g in words:
        for gp in words:
            if g == gp:
                continue
            pairs_done += 1
            es = [mm(rot(gp, th), g) for th in range(L)]
            es2 = sorted(mm(rot(g, th), gp) for th in range(L))
            req(sorted(es) == es2, "C e-multiset symmetric")
            d = min(es)
            req(d >= 1, "C d >= 1 for non-rotations")
            # vote: g if M[g] <= M[gp] (ties to g)
            err_g = F(sum(W[g][i] for i in range(len(reads)) if M[g][i] > M[gp][i]), tot)
            err_gp = F(sum(W[gp][i] for i in range(len(reads)) if M[g][i] <= M[gp][i]), tot)
            b2 = sum(f_lo ** e for e in es)   # V2 intermediate bound (f_lo < f: stronger)
            req(err_g <= b2 and err_gp <= b2, "C V2 chain L=%d %s %s" % (L, g, gp))
            if b2 < 1:
                v2_nonvacuous += 1
            b1 = (L + 1) * exp(-float(a * a) * d * d / (2 * L))
            req(float(err_g) <= b1 + 1e-12 and float(err_gp) <= b1 + 1e-12,
                "C V1 chain L=%d %s %s" % (L, g, gp))
            if b1 < 1:
                v1_nonvacuous += 1
    # decomposition: under g with phi = 0, law of mm(Y, rot_th g') - mm(Y, g)
    # equals the e_th-fold law of X (exact), L <= 4, a few pairs
    if L <= 4:
        for g, gp in list(zip(words, words[1:]))[:15]:
            for th in range(L):
                tgt = rot(gp, th)
                e = mm(tgt, g)
                dist = {}
                for y in reads:
                    w = 1
                    for p, q in zip(y, g):
                        w *= 57 if p == q else 1
                    k = mm(y, tgt) - mm(y, g)
                    dist[k] = dist.get(k, 0) + w * 60 ** 0
                ref = {0: 1}
                for _ in range(e):
                    nr = {}
                    for s, w in ref.items():
                        for x, c in ((1, 57), (-1, 1), (0, 2)):
                            nr[s + x] = nr.get(s + x, 0) + w * c
                    ref = nr
                scale = 60 ** (L - e)
                req({k: F(v, 60 ** L) for k, v in dist.items()} ==
                    {k: F(v * scale, 60 ** L) for k, v in ref.items()},
                    "C decomposition L=%d" % L)
req(v1_nonvacuous > 0 and v2_nonvacuous > 0, "C bounds non-vacuous somewhere")

# ---------------- [D] thresholds ----------------


def d1(L):
    return ceil(sqrt(L * log(4 * L + 4) / 0.4355))


def tau0(L):
    return d1(L) + ceil(log(8 * L) / 1.255)


grid = list(range(2, 5000)) + [int(1.1 ** k) for k in range(90, 146)]
for L in grid:
    D1 = d1(L)
    req(D1 * D1 * 0.4355 >= L * log(4 * L + 4) * (1 - 1e-12), "D d_1 at L=%d" % L)
    # worst case allowed by Corollary V: d = d_1 - 1, tau = tau_0
    req(L * float(f_hi) ** (tau0(L) - D1 + 1) <= 0.125, "D V2 union at L=%d" % L)
first_d1 = min(L for L in range(2, 100) if d1(L) <= L)
first_sep = min(L for L in range(2, 400)
                if tau0(L) <= (L * L - ceil(L * L / 4)) // (L - 1))
req(first_d1 == 9 and first_sep == 31, "D where hypotheses can first hold")
# R-TS-2/R-TS-4 bookkeeping: m_1 = ceil(ln(4k/delta)/0.0162) <= 129 t for k <= 16, t >= 3,
# so the guard n >= 2 m_1 L is implied by n >= 2.6e10 N* via X5(3) (N* >= 1e-8 L(t + ln L)).
for k in range(1, 17):
    for i in range(0, 400):
        t = 3 + i * 0.25
        m1 = ceil((log(4 * k) + t * log(2)) / 0.0162)
        req(m1 <= 129 * t, "D m_1 <= 129 t (k=%d, t=%.2f)" % (k, t))
        for L in (2, 3, 10, 1000, 10 ** 6):
            req(2 * m1 * L <= 2.6e10 * 1e-8 * L * (t + log(L)), "D guard vs X5(3)")

# ---------------- [E] Lemma C exact ----------------
p = F(59, 100)
for m in range(1, 401):
    tail = sum(F(__import__("math").comb(m, j)) * p ** j * (1 - p) ** (m - j)
               for j in range(0, m // 2 + 1))
    req(float(tail) <= exp(-0.0162 * m) + 1e-15, "E Lemma C m=%d" % m)

# ---------------- [F] tournament logic ----------------


def run_tour(k, sep, beats, order):
    """Candidates 0..k-1. sep[(i,j)] for i<j. beats[(i,j)] True if i beats j (i<j).
    SEP phase: a candidate survives iff it wins all its SEP contests.
    Non-SEP phase: among survivors, run non-SEP contests; output the survivor that
    wins all of them, else None. Returns (output, number of non-SEP contests run)."""
    def win(i, j):
        return beats[(i, j)] if i < j else not beats[(j, i)]
    alive = set(range(k))
    for i in order:
        for j in range(k):
            if j != i and sep[tuple(sorted((i, j)))] and not win(i, j):
                alive.discard(i)
                break
    ns = 0
    winners = []
    for i in sorted(alive):
        ok = True
        for j in sorted(alive):
            if j != i and not sep[tuple(sorted((i, j)))]:
                ns += 1
                if not win(i, j):
                    ok = False
        if ok:
            winners.append(i)
    return (winners[0] if len(winners) == 1 else None), ns // 2 if ns else 0


lit_fail_example = False
for k in range(1, 5):
    prs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    for sp in product((False, True), repeat=len(prs)):
        sep = dict(zip(prs, sp))
        for bt in product((False, True), repeat=len(prs)):
            beats = dict(zip(prs, bt))
            # truth S = 0 wins every contest it is in
            if not all(beats[(0, j)] for j in range(1, k)):
                continue
            out, ns = run_tour(k, sep, beats, list(range(k)))
            req(out == 0, "F correct output")
            if all(sep[(0, j)] for j in range(1, k)):
                req(ns == 0, "F no non-SEP contest when S separated")
            # literal TC step 4 with elimination (no record vs dropped candidates)
            alive = {i for i in range(k) if all(
                (beats[(min(i, j), max(i, j))] == (i < j)) for j in range(k)
                if j != i and sep[(min(i, j), max(i, j))])}
            played_all = all(j in alive or sep[(0, j)] for j in range(1, k))
            if not played_all:
                lit_fail_example = True
req(lit_fail_example, "F literal step-4 rule can miss S (repair needed)")

# ---------------- [G] Monte Carlo at L = 64 ----------------
mc = random.Random(20261223)
L = 64
N = 3000


def noisy(w):
    out = []
    for c in w:
        if mc.random() < 0.05:
            out.append(mc.choice([b for b in AL if b != c]))
        else:
            out.append(c)
    return "".join(out)


def min_rot(y, w):
    return min(mm(y, rot(w, s)) for s in range(L))


def selfsep(w):
    return min(mm(w, rot(w, s)) for s in range(1, L))


def rotdist(g, gp):
    return min(mm(rot(gp, s), g) for s in range(L))


def vote_err(g, gp, truth_first):
    t = g if truth_first else gp
    bad = 0
    for _ in range(N):
        y = noisy(rot(t, mc.randrange(L)))
        v_g = min_rot(y, g) <= min_rot(y, gp)
        bad += (not v_g) if truth_first else v_g
    return bad / N


while True:
    g = "".join(mc.choice(AL) for _ in range(L))
    if selfsep(g) >= tau0(L):
        break
mc_lines = []
for nmut in (1, 4, 12):
    pos = mc.sample(range(L), nmut)
    gl = list(g)
    for q in pos:
        gl[q] = mc.choice([b for b in AL if b != gl[q]])
    gp = "".join(gl)
    dd = rotdist(g, gp)
    req(1 <= dd < d1(L), "G close pair d<d_1")
    e1, e2 = vote_err(g, gp, True), vote_err(g, gp, False)
    # Hoeffding: Pr[estimate > true + 0.1] <= exp(-2 * 0.01 * N) < 1e-26
    req(e1 <= 0.41 + 0.1 and e2 <= 0.41 + 0.1, "G V2 Monte Carlo d=%d" % dd)
    mc_lines.append("close d=%d: %.4f %.4f" % (dd, e1, e2))
while True:
    h = "".join(mc.choice(AL) for _ in range(L))
    if rotdist(g, h) >= d1(L):
        break
e1, e2 = vote_err(g, h, True), vote_err(g, h, False)
req(e1 <= 0.25 + 0.1 and e2 <= 0.25 + 0.1, "G V1 Monte Carlo")
mc_lines.append("far d=%d: %.4f %.4f" % (rotdist(g, h), e1, e2))
# informational: a non-SEP near-periodic close pair (not checked against any bound)
per = "ACGT" * 16
p1 = per[:10] + "A" + per[11:40] + "C" + per[41:]
p2 = per[:10] + "A" + per[11:]
mc_lines.append("non-SEP periodic pair sep=(%d,%d) d=%d: %.4f %.4f" % (
    selfsep(p1), selfsep(p2), rotdist(p1, p2),
    vote_err(p1, p2, True), vote_err(p1, p2, False)))

if failures:
    for x in failures[:25]:
        print("FAIL:", x)
    print("FAILED %d of %d checks" % (len(failures), n_checks))
    sys.exit(1)
print("Monte Carlo (L=64, N=%d reads per hypothesis, seed 20261223; err under g, under g'):" % N)
for s in mc_lines:
    print("  " + s)
print("OK: %d audit checks passed (%d exact vote pairs; V1 bound < 1 on %d, V2 bound < 1 on %d; "
      "d_1 <= L first at L=%d; tau_0-separated words possible only from L=%d)" % (
          n_checks, pairs_done, v1_nonvacuous, v2_nonvacuous, first_d1, first_sep))
