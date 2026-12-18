#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law7-506.md.

Scope: #506 milestone 2, exactly eps = 1/20, the B = L information slice
(h = L), the e = L/4 family (L = 4e, m = 4, N = e - 3), gap-map leaf O4.

This verifier was written from the definitions for the independent audit of
the law7 note.  It shares no code with verify_506_x10_o4_law7.py or with any
earlier 506 verifier, and it uses different methods where a choice exists:
the chain laws come from a polynomial transfer matrix (not brute force or a
count DP), the cumulants from the moment-cumulant recursion (not a log
series), the (MI) diagonal supremum from exact rational arithmetic on
3 <= N <= 40 combined with rigorous integer intervals on 41 <= N <= 200
(the note's verifier uses crude integer intervals on the whole range and
rounds its suprema up to 1e-6).

Standard library only (math, fractions, pathlib, subprocess, tempfile, os,
sys); exact integer/rational arithmetic; no randomness.

Blocks:
  [A] the m = 4 bulk chain laws and the cumulants;
  [B] the discrete Fisher identity, the uniform constant, convolution;
  [C] the Cramer rate function and A_k <= exp(-N I(k/N));
  [D] the Edgeworth coefficients q_3, q_4 and the explicit remainder Ee;
  [E] the two-sided (MI) table on 3 <= N <= 200 for both bulk laws, b_j;
  [F] the Gaussian-main-term obstruction thresholds;
  [G] the exact N^2 coefficient at N = 1000;
  [H] the note's labels and scope text.

Run:

    python3 verify_506_x10_o4_law7_audit.py             # about 5 minutes
    python3 verify_506_x10_o4_law7_audit.py --quick     # reduced range
    python3 verify_506_x10_o4_law7_audit.py --mutations # mutation self-test
"""

import math
import os
import resource
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

# ---------------------------------------------------------------------------
# The m = 4 chain laws (exact integers over the denominator 60^4)
# ---------------------------------------------------------------------------
PA = (12949201, 10798, 1)     # truth AAAA
PG = (12347649, 609102, 3249)  # truth TTTT
DEN = 60 ** 4

# the note's cumulants (Section 1)
NOTE_KAPPA = {
    1: F(1, 1200),
    2: F(10793, 12960000),
    3: F(1077901, 1296000000),
    4: F(23222289553, 27993600000000),
    5: F(6930521859041, 8398080000000000),
}
# the note's displayed b_j (Section 8)
NOTE_B = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
          1960195539707, 334804958323590, 8068046294131618]
# the note's displayed certified suprema (Section 8, upper bounds)
NOTE_SUP = [F(0), F(1201324, 1000), F(1310617), F(3202891) * 10 ** 3,
            F(1800952) * 10 ** 7, F(2412493) * 10 ** 11,
            F(6497767) * 10 ** 15, F(3842367) * 10 ** 18,
            F(1120944) * 10 ** 23, F(6509338) * 10 ** 25]
# the note's uniform Fisher constant (Theorem 7.5)
NOTE_S1_CONST = F(168940818827993, 139942080000)

CHECKS = [0]


def check(cond, message=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check %d failed: %s" % (CHECKS[0], message))


# ---------------------------------------------------------------------------
# exact helpers
# ---------------------------------------------------------------------------
def exp_series(q, terms):
    """For 0 <= q <= 1/2: (lower sum, upper sum) of e^q by the Taylor series."""
    total = F(0)
    term = F(1)
    for i in range(terms):
        total += term
        term = term * q / (i + 1)
    # tail sum_{i>=terms} q^i/i! <= 2 q^terms/terms! for q <= 1/2
    return total, total + 2 * term


def exp_bounds(q, terms=90):
    """Rational (lower, upper) bounds on e^q for a rational q."""
    if q < 0:
        lo, hi = exp_bounds(-q, terms)
        return 1 / hi, 1 / lo
    if q == 0:
        return F(1), F(1)
    m = 0
    r = q
    while r > F(1, 2):
        r /= 2
        m += 1
    lo, hi = exp_series(r, terms)
    return lo ** (2 ** m), hi ** (2 ** m)


def poly_pow(n, law):
    """Coefficients of (law[0] + law[1] x + law[2] x^2)^n as integers."""
    a = [1]
    l0, l1, l2 = law
    for _ in range(n):
        b = [0] * (len(a) + 2)
        for i, v in enumerate(a):
            b[i] += v * l0
            b[i + 1] += v * l1
            b[i + 2] += v * l2
        a = b
    return a


def chain_law(truth, letters=4):
    """Law of the (T,C) edge count on one four-letter chain.

    Polynomial transfer matrix: state = previous noisy letter, the entry
    prev -> cur carries the substitution weight and x when the edge is (T,C).
    """
    def w(cur, pos):
        return F(19, 20) if cur == truth[pos] else F(1, 60)

    # accumulate: vector over (previous noisy letter, pair-count degree)
    vec = [[F(0)] * 4 for _ in range(letters)]
    for cur in range(letters):
        vec[cur][0] = w(cur, 0)
    for pos in range(1, 4):
        new = [[F(0)] * 4 for _ in range(letters)]
        for prev in range(letters):
            for d in range(3):
                v = vec[prev][d]
                if v == 0:
                    continue
                for cur in range(letters):
                    edge = 1 if (prev == 3 and cur == 1) else 0
                    new[cur][d + edge] += v * w(cur, pos)
        vec = new
    return [sum(vec[cur][d] for cur in range(letters)) for d in range(3)]


def cumulants_from_moments(m, nmax):
    """Cumulants from raw moments by the moment-cumulant recursion."""
    kap = {}
    for n in range(1, nmax + 1):
        k = m[n]
        for j in range(1, n):
            k -= math.comb(n - 1, j - 1) * kap[j] * m[n - j]
        kap[n] = k
    return kap


# ---------------------------------------------------------------------------
# [A] chain laws and cumulants
# ---------------------------------------------------------------------------
def block_A():
    ga = chain_law((0, 0, 0, 0))
    gt = chain_law((3, 3, 3, 3))
    check(ga == [F(PA[0], DEN), F(PA[1], DEN), F(PA[2], DEN)], "gA_4")
    check(gt == [F(PG[0], DEN), F(PG[1], DEN), F(PG[2], DEN)], "gT_4")
    check(sum(ga) == 1 and sum(gt) == 1, "probability laws")
    # exact mean and variance of gA_4
    mean = F(PA[1] + 2 * PA[2], DEN)
    var = F(PA[1] + 4 * PA[2], DEN) - mean * mean
    check(mean == F(1, 1200), "mean 1/1200")
    check(var == F(10793, 12960000), "variance")
    check(var != F(1, 1200), "variance is not 1/1200")
    # 1/sigma <= 34.7  <=>  3600/sqrt(10793) <= 34.7
    check(10793 * 347 * 347 >= 12960000 * 100, "1/sigma <= 34.7")
    # cumulants by the moment recursion
    moments = {n: sum(F(pi, DEN) * F(i) ** n for i, pi in enumerate(PA))
               for n in range(1, 8)}
    kap = cumulants_from_moments(moments, 6)
    for n, value in NOTE_KAPPA.items():
        check(kap[n] == value, "kappa_%d" % n)
    check(kap[2] * F(12960000, 10793) == 1, "1/kappa_2 = 12960000/10793")


# ---------------------------------------------------------------------------
# [B] the Fisher identity and the uniform constant
# ---------------------------------------------------------------------------
def fisher_d(law):
    return sum((law[k] - law[k - 1]) ** 2 / law[k]
               for k in range(1, len(law)) if law[k] > 0)


def s1_of(law):
    return sum(law[k - 1] ** 2 / law[k]
               for k in range(1, len(law)) if law[k] > 0)


def block_B():
    p = [F(PA[0], DEN), F(PA[1], DEN), F(PA[2], DEN)]
    for n in (1, 2, 3, 5, 8, 12, 20):
        a = [F(v, DEN ** n) for v in poly_pow(n, PA)]
        check(s1_of(a) - 1 == fisher_d(a) + a[0] - 2 * a[-1],
              "Fisher identity at N=%d" % n)
        check(a[-1] != max(a), "A[-1] is not the maximal atom")
    ida = fisher_d(p)
    check(1 + ida + p[0] == NOTE_S1_CONST + 2 * p[2],
          "1 + I_d + p_0 = the displayed fraction + 2 p_2")
    check(1 + ida + p[0] != NOTE_S1_CONST,
          "the displayed fraction is NOT 1 + I_d + p_0")
    check(s1_of(p) == NOTE_S1_CONST,
          "the displayed fraction IS S_1(gA_4) = S_1 at N = 1")
    for n in range(1, 41):
        a = [F(v, DEN ** n) for v in poly_pow(n, PA)]
        check(s1_of(a) <= 1 + ida + p[0], "uniform S_1 bound at N=%d" % n)
    # Theorem 7.5(2) is FALSE: I_d(P*Q) <= min(I_d(P), I_d(Q)) with
    # I_d(P) = sum_{k>=1} (P_k-P_{k-1})^2/P_k fails for P = Q = (1/2,1/2):
    # I_d(P) = 0 but I_d(P*P) = 3/8.
    half = [F(1, 2), F(1, 2)]
    conv = lambda x, y: [sum(x[i] * y[k - i] for i in range(len(x))
                            if 0 <= k - i < len(y)) for k in range(len(x) + len(y) - 1)]
    check(fisher_d(half) == 0, "I_d(1/2,1/2) = 0")
    check(fisher_d(conv(half, half)) == F(3, 8), "I_d((1/2,1/2)^2) = 3/8")
    check(fisher_d(conv(half, half)) > min(fisher_d(half), fisher_d(half)),
          "counterexample to Theorem 7.5(2)")
    # the proof's Cauchy-Schwarz step also has a boundary gap: with P having
    # support {0,...,M} and Q_0 > 0, the term y = w-M-1 has P_{w-y} = 0 but
    # P_{w-y-1} > 0, so b_y = 0 while a_y != 0.  A one-line instance:
    # P = (1/4,1/4,1/2), Q = gT_4, w = 3, y = 0 (checked by the counterexample
    # above: the inequality fails there).  The note's I_d(P*Q) <= I_d(P)
    # is not merely unproved, it is false.


# ---------------------------------------------------------------------------
# [C] the Cramer rate function and the tail bound
# ---------------------------------------------------------------------------
def psi_w(w, law=PA):
    return (F(law[0]) + F(law[1]) * w + F(law[2]) * w * w) / DEN


def sqrt_bounds(q, scale=10 ** 20):
    """Rational (lower, upper) bounds on sqrt(q) for q >= 0."""
    n = q.numerator * scale * scale
    r = math.isqrt(n // q.denominator)
    return F(r, scale), F(r + 2, scale)


def optimal_w(u, law=PA):
    """Bounds (w_lo, w_hi) of the tilt e^s at which psi'/psi = u, u < 2."""
    p0, p1, p2 = F(law[0]), F(law[1]), F(law[2])
    a = p2 * (u - 2)
    b = p1 * (u - 1)
    c = p0 * u
    disc = b * b - 4 * a * c
    check(disc >= 0, "discriminant >= 0")
    lo, hi = sqrt_bounds(disc)
    w1 = (-b - hi) / (2 * a)
    w2 = (-b - lo) / (2 * a)
    return (w1, w2) if w1 <= w2 else (w2, w1)


def block_C():
    # I(u) = sup_{s>=0} (s u - log psi(s)); at the optimum w = e^s solves
    # p2(u-2) w^2 + p1(u-1) w + p0 u = 0, and the certified tail bound is
    # psi(s)^N / e^{s k} = psi_w(w)^N / w^k.
    for n in (3, 4, 5, 6):
        a = poly_pow(n, PA)
        d = DEN ** n
        for k in range(0, 2 * n + 1):
            u = F(k, n)
            if u >= 2:
                continue
            wlo, whi = optimal_w(u)
            bound = psi_w(whi) ** n / wlo ** k
            check(F(a[k], d) <= bound, "Cramer tail N=%d k=%d" % (n, k))
    for k in (12, 20, 23):
        n = 12
        a = poly_pow(n, PA)
        wlo, whi = optimal_w(F(k, n))
        check(F(a[k], DEN ** n) <= psi_w(whi) ** n / wlo ** k,
              "Cramer tail N=12 k=%d" % k)
    # I(u) > 0 for u > mu: w^u > psi(s) at the optimal w
    for u in (F(1), F(3, 2)):
        wlo, whi = optimal_w(u)
        wu = wlo ** (u.numerator // u.denominator)
        if u.denominator == 2:
            wu *= sqrt_bounds(wlo)[0]
        check(wu > psi_w(whi), "I(%s) > 0" % u)
    # at u = mu the optimum is w = 1: psi'/psi at w = 1 is mu
    w = F(1)
    check((F(PA[1]) * w + 2 * F(PA[2]) * w * w)
          / (F(PA[0]) + F(PA[1]) * w + F(PA[2]) * w * w) == F(1, 1200),
          "psi'/psi at w=1 is mu")
    # the pinned instance N = 12, k = 12 (u = 1): w^2 = p0/p2
    wlo, whi = optimal_w(F(1))
    check(wlo * wlo <= F(PA[0], PA[2]) <= whi * whi, "w^2 = p0/p2")
    check(psi_w(whi) ** 12 / wlo ** 12 < F(1, 10 ** 30),
          "N=12 k=12 certified below 1e-30")
    # the note's "optimal rational tilt 7.09" is log(p_0/p_1), not the tilt
    w = F(PA[0], PA[1])
    check((F(PA[1]) * w + 2 * F(PA[2]) * w * w)
          < (F(PA[0]) + F(PA[1]) * w + F(PA[2]) * w * w),
          "psi'/psi < 1 at w = p_0/p_1")
    check(exp_bounds(F(708, 100))[1] < w < exp_bounds(F(709, 100))[0],
          "log(p_0/p_1) in (7.08, 7.09)")
    check(exp_bounds(F(8188, 1000))[1] < wlo,
          "the optimal w at u=1 exceeds e^8.188")
    check(whi < exp_bounds(F(8189, 1000))[0],
          "the optimal w at u=1 is below e^8.189")


# ---------------------------------------------------------------------------
# [D] the Edgeworth coefficients and the explicit remainder
# ---------------------------------------------------------------------------
def hermite_even(n, x):
    if n == 2:
        return x * x - 1
    if n == 4:
        return x ** 4 - 6 * x * x + 3
    if n == 6:
        return x ** 6 - 15 * x ** 4 + 45 * x * x - 15
    raise ValueError(n)


def m_even(n, K, k2, sig_hi):
    """E|Z + a|^n exactly for even n (Z ~ N(0, 1/k2)); a <= K sig_hi."""
    sh = K * sig_hi
    total = F(0)
    for r in range(0, n + 1, 2):
        dfact = 1
        for i in range(1, r, 2):
            dfact *= i
        total += math.comb(n, r) * sh ** (n - r) * F(dfact) * k2 ** (-F(r, 2))
    return total


def sqrt_upper(q, scale=10 ** 12):
    r = math.isqrt(q.numerator * scale * scale // q.denominator) + 1
    return F(r, scale)


def m_bound(n, K, k2, sig_hi):
    if n % 2 == 0:
        return m_even(n, K, k2, sig_hi)
    return sqrt_upper(m_even(n - 1, K, k2, sig_hi)
                      * m_even(n + 1, K, k2, sig_hi))


def n_power_upper(n, k):
    """An exact rational upper bound of k^{1 - n/2} (k >= 1)."""
    if n % 2 == 0:
        return F(k) ** (1 - n // 2)
    return F(k) ** (1 - (n + 1) // 2) * sqrt_upper(F(k))


def edgeworth_remainder(n, K, nmax, factorial=True):
    k2 = NOTE_KAPPA[2]
    sig_hi = F(347, 10)
    total = F(0)
    for m in range(5, nmax + 1):
        total += abs(NOTE_KAPPA[m]) * n_power_upper(m, n) \
            * m_bound(m, K, k2, sig_hi) / math.factorial(m)
    c = F(1589, 1000) * F(1, 3 ** (nmax + 1)) * F(3, 2)
    term = c * n_power_upper(nmax + 1, n) * m_bound(nmax + 1, K, k2, sig_hi)
    if factorial:
        term /= math.factorial(nmax + 1)
    total += term
    # the |t| > 1 tail, relative to G_k
    cc = F(PA[1] * (PA[0] + PA[2]), 5 * DEN * DEN)
    total += exp_bounds(-cc * n, terms=400)[1] \
        * sqrt_upper(2 * F(22, 7) * n * k2) * exp_bounds(F(K * K, 2))[1]
    return total


def block_D():
    k2, k3, k4 = NOTE_KAPPA[2], NOTE_KAPPA[3], NOTE_KAPPA[4]
    c3 = k3 / (6 * k2 * sqrt_upper(k2))
    check(F(1400000) < 6 * c3 / (k2 * sqrt_upper(k2)) < F(1500000),
          "odd coefficient ~ 1.44*10^6")
    # q_4's kappa_3^2 coefficient is half the square of q_3's: the H6
    # coefficient of H3^2 is 1 (exact polynomial identity), so the H6
    # coefficient of q_3^2/2 is c_3^2/2 = kappa_3^2/(72 kappa_2^3), which is
    # exactly q_4's second coefficient.
    for x in (F(0), F(1), F(2), F(5, 2)):
        h3 = x ** 3 - 3 * x
        h6 = x ** 6 - 15 * x ** 4 + 45 * x * x - 15
        h4 = x ** 4 - 6 * x * x + 3
        h2 = x * x - 1
        check(h3 * h3 == h6 + 9 * h4 + 18 * h2 + 6,
              "H3^2 = H6 + 9H4 + 18H2 + 6 at %s" % x)
    # Proposition 7.2: the bracket (s-a)^3 + (s-a')^3 - s^3 with
    # s = (j+j')/sqrt(V), a = j/sqrt(V), a' = j'/sqrt(V) equals
    # -3 j j' (j+j') / V^{3/2}; the integer identity is exact.
    for j, jp in ((1, 1), (1, 2), (2, 3), (3, 4), (5, 7), (9, 9)):
        check(jp ** 3 + j ** 3 - (j + jp) ** 3 == -3 * j * jp * (j + jp),
              "odd-correction bracket identity at (%d,%d)" % (j, jp))
    # the exact N^2 coefficient at N = 1000 (Section 4) is in block [G]
    # Ee values claimed by the note
    check(edgeworth_remainder(60000, 1, 5) < F(3, 1000), "Ee(60000,1)<3e-3")
    check(edgeworth_remainder(10 ** 5, 1, 5) < F(4, 10000), "Ee(1e5,1)<4e-4")
    check(edgeworth_remainder(10 ** 6, 1, 5) < F(2, 100000), "Ee(1e6,1)<2e-5")
    # with the Cauchy remainder not divided by (nmax+1)! the bound is > 3e-3
    check(edgeworth_remainder(60000, 1, 5, factorial=False) > F(3, 1000),
          "Ee(60000,1) > 3e-3 without the factorial")
    check(edgeworth_remainder(60000, 1, 5, factorial=False)
          > 10 * edgeworth_remainder(60000, 1, 5),
          "the factorial term dominates")


# ---------------------------------------------------------------------------
# [E] the two-sided (MI) table on 3 <= N <= 200
# ---------------------------------------------------------------------------
def kernel_intervals(a, j, jp):
    """(lo, hi) bounds of sum_k A_{k-j} A_{k-j'} / A_k, as integer sums."""
    lo = 0
    hi = 0
    for k in range(max(j, jp), len(a)):
        q, r = divmod(a[k - j] * a[k - jp], a[k])
        lo += q
        hi += q + (1 if r else 0)
    return lo, hi


def exact_diagonal(a, j):
    d = sum(a)
    return sum(F(a[k - j] * a[k - j], a[k]) for k in range(j, len(a))) / d


def block_E(nmax=200, n_exact=40):
    laws = {"gA_4": PA, "gT_4": PG}
    sup_hi = {name: [F(0)] * 10 for name in laws}
    sup_lo = {name: [F(0)] * 10 for name in laws}
    arg = {name: [None] * 10 for name in laws}
    sup_exact = {name: [F(0)] * 10 for name in laws}
    sup_late = {name: [F(0)] * 10 for name in laws}
    table = []
    for name, law in laws.items():
        for n in range(3, nmax + 1):
            a = poly_pow(n, law)
            d = DEN ** n
            m = len(a) - 1
            pairs = []
            for j in range(10):
                for jp in range(j, 10):
                    if jp > m:
                        pairs.append((j, jp, None, None))
                        continue
                    lo, hi = kernel_intervals(a, j, jp)
                    pairs.append((j, jp, F(lo, d), F(hi, d)))
                    if j == jp:
                        for value, sup in ((F(lo, d), sup_lo[name]),
                                           (F(hi, d), sup_hi[name])):
                            if F(n) * (value - 1) > sup[j]:
                                sup[j] = F(n) * (value - 1)
                                arg[name][j] = n
                        if n > n_exact and F(n) * (F(hi, d) - 1) > sup_late[name][j]:
                            sup_late[name][j] = F(n) * (F(hi, d) - 1)
            table.append((name, n, m, pairs))
            if n <= n_exact:
                for j in range(min(10, m + 1)):
                    v = F(n) * (exact_diagonal(a, j) - 1)
                    if v > sup_exact[name][j]:
                        sup_exact[name][j] = v
    # the exact range determines the sup; the interval range must not exceed it
    for name in laws:
        for j in range(1, 10):
            check(sup_hi[name][j] >= sup_exact[name][j], "sup_hi >= exact")
            check(sup_late[name][j] < sup_exact[name][j],
                  "%s j=%d: N > %d does not exceed the exact sup" %
                  (name, j, n_exact))
            check(sup_hi[name][j] - sup_exact[name][j] < F(1, 10 ** 6),
                  "%s j=%d: the interval slack is small" % (name, j))
    b = [F(1)]
    for j in range(1, 10):
        x = sup_hi["gA_4"][j]
        r = math.isqrt(x.numerator // x.denominator)
        while F(r) ** 2 < x:
            r += 1
        b.append(F(r))
    # the note's displayed b_j are exactly these and its suprema cover them
    check([int(v) for v in b] == NOTE_B, "b_j reproduced")
    for j in range(1, 10):
        check(sup_hi["gA_4"][j] >= sup_hi["gT_4"][j],
              "gT_4 sup <= gA_4 sup at j=%d" % j)
        check(NOTE_SUP[j] >= sup_hi["gA_4"][j],
              "the note's displayed sup at j=%d is an upper bound" % j)
        want = max(3, (j + 1) // 2)
        check(arg["gA_4"][j] == want,
              "supremum of j=%d attained at N=%d" % (j, want))
    for name, n, m, pairs in table:
        for j, jp, lo, hi in pairs:
            tol = b[j] * b[jp] / n
            if lo is None:
                check(F(0) - 1 >= -tol,
                      "MI lower beyond support %s N=%d %d %d" % (name, n, j, jp))
                continue
            check(lo - 1 >= -tol, "MI lower %s N=%d %d %d" % (name, n, j, jp))
            check(hi - 1 <= tol, "MI upper %s N=%d %d %d" % (name, n, j, jp))
    print("  [E] b_j =", [int(v) for v in b])
    print("  [E] sup upper bounds =", [float(v) for v in sup_hi["gA_4"]])


# ---------------------------------------------------------------------------
# [F] the Gaussian-main-term obstruction
# ---------------------------------------------------------------------------
NOTE_B1SQ = F(1201323700, 10 ** 6)


def block_F():
    k2 = NOTE_KAPPA[2]
    margin = F(35) ** 2 - 1 / k2
    check(F(29763) < 1 / (2 * margin * k2 ** 2) < F(29764),
          "N_main in (29763, 29764) with b_1 = 35")
    margin2 = NOTE_B1SQ - 1 / k2
    check(F(1321801) < 1 / (2 * margin2 * k2 ** 2) < F(1321802),
          "N_main in (1321801, 1321802) with b_1^2 = 1201.3237")
    for n, ok in ((1321000, False), (1322000, True)):
        v = n * k2
        lhs = F(1) / v + F(1, 2) / v ** 2
        check((lhs < NOTE_B1SQ / n) if ok else (lhs > NOTE_B1SQ / n),
              "boundary instance N=%d" % n)
    # e^w >= 1 + w + w^2/2 for w >= 0 (series bound, exact)
    for w in (F(1, 10), F(1), F(5), F(100)):
        check(exp_bounds(w)[0] >= 1 + w + w * w / 2, "exp lower at %s" % w)
    # a sharper b_1 pushes the threshold UP, not down
    check(1 / (2 * margin2 * k2 ** 2) > 1 / (2 * margin * k2 ** 2),
          "sharper b_1 gives a larger N_main")
    # the exact supremum is above the Gaussian constant
    check(NOTE_B1SQ > 1 / k2, "b_1^2 > 1/Var")


# ---------------------------------------------------------------------------
# [G] the exact N^2 coefficient at N = 1000
# ---------------------------------------------------------------------------
def block_G():
    n = 1000
    a = poly_pow(n, PA)
    d = DEN ** n
    scale = 10 ** 30
    lo = 0
    for k in range(1, len(a)):
        lo += (a[k - 1] * a[k - 1] * scale) // (a[k] * d)
    hi = lo + len(a) - 1
    k2 = NOTE_KAPPA[2]
    g_lo = F(n * n) * (F(lo, scale) - 1 - F(1, n * k2))
    g_hi = F(n * n) * (F(hi, scale) - 1 - F(1, n * k2))
    check(F(121, 100) < g_lo and g_hi < F(122, 100),
          "N^2(S_1-1-1/V) in (1.21,1.22): [%s, %s]" % (float(g_lo), float(g_hi)))


# ---------------------------------------------------------------------------
# [H] the note text
# ---------------------------------------------------------------------------
NOTE = Path(__file__).resolve().parent / "x10-o4-law7-506.md"


def read_note():
    return " ".join(NOTE.read_text(encoding="utf-8").split())


def block_H():
    text = read_note()
    for needle in (
        "O4 stays **OPEN**",
        "stays a **conjecture**",
        "does **not** cancel",
        "1200.778282",
        "1.44*10^6",
        "This is evidence for the displayed range only, **not** a proof",
        "0 <= j, j' <= 9",
        "Ledger",
    ):
        check(needle in text, "note contains %r" % needle)


def run(quick=False):
    block_A()
    block_B()
    block_C()
    block_D()
    nmax = 30 if quick else 200
    block_E(nmax=nmax, n_exact=min(40, nmax))
    block_F()
    block_G()
    block_H()
    print("OK: %d exact checks passed" % CHECKS[0])
    print("peak RSS: %d MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024))


# ---------------------------------------------------------------------------
# mutation self-test
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("chain law p1", "PA = (12949201, 10798, 1)", "PA = (12949201, 10797, 1)"),
    ("kappa_2", "2: F(10793, 12960000),", "2: F(10794, 12960000),"),
    ("Fisher identity", "check(s1_of(a) - 1 == fisher_d(a) + a[0] - 2 * a[-1],",
     "check(s1_of(a) - 1 == fisher_d(a) + a[0] - 2 * a[0],"),
    ("uniform constant", "check(s1_of(p) == NOTE_S1_CONST,",
     "check(s1_of(p) == NOTE_S1_CONST + 1,"),
    ("convolution counterexample",
     "check(fisher_d(conv(half, half)) == F(3, 8),",
     "check(fisher_d(conv(half, half)) == F(1, 8),"),
    ("Cramer k=12", "check(psi_w(whi) ** 12 / wlo ** 12 < F(1, 10 ** 30),",
     "check(psi_w(whi) ** 12 / wlo ** 12 < F(1, 10 ** 40),"),
    ("Cauchy factorial", "check(edgeworth_remainder(60000, 1, 5) < F(3, 1000),",
     "check(edgeworth_remainder(60000, 1, 5, factorial=False) < F(3, 1000),"),
    ("Cauchy factorial other side",
     "check(edgeworth_remainder(60000, 1, 5, factorial=False) > F(3, 1000),",
     "check(edgeworth_remainder(60000, 1, 5, factorial=False) < F(3, 1000),"),
    ("b_j list", "check([int(v) for v in b] == NOTE_B,",
     "check([int(v) for v in b] == [1, 36] + NOTE_B[2:],"),
    ("MI upper side", "check(hi - 1 <= tol,", "check(hi - 1 <= tol / 1000,"),
    ("N_main", "check(F(29763) < 1 / (2 * margin * k2 ** 2) < F(29764),",
     "check(F(28763) < 1 / (2 * margin * k2 ** 2) < F(28764),"),
    ("N^2 coefficient", "check(F(121, 100) < g_lo and g_hi < F(122, 100),",
     "check(F(120, 100) < g_lo and g_hi < F(121, 100),"),
    ("scope text", '"O4 stays **OPEN**",', '"O4 stays **CLOSED**",'),
]


def mutations():
    here = Path(__file__).resolve()
    src = here.read_text(encoding="utf-8")
    code = src[:src.index("MUTATIONS = [")]
    caught = 0
    with tempfile.TemporaryDirectory() as td:
        for name, old, new in MUTATIONS:
            if code.count(old) != 1:
                raise SystemExit("mutation %r is not unique" % name)
            target = Path(td) / here.name
            target.write_text(code.replace(old, new) + src[len(code):],
                              encoding="utf-8")
            shutil.copy(here.parent / NOTE.name, Path(td) / NOTE.name)
            env = dict(os.environ)
            env.pop("PYTHONPATH", None)
            proc = subprocess.run([sys.executable, str(target), "--quick"],
                                  capture_output=True, text=True, env=env,
                                  cwd=str(td))
            if proc.returncode != 0:
                caught += 1
                last = (proc.stderr.strip().splitlines() or [""])[-1]
                print("caught   %-20s %s" % (name, last))
            else:
                print("SURVIVED %s" % name)
    print("%d of %d mutations caught" % (caught, len(MUTATIONS)))
    if caught != len(MUTATIONS):
        raise SystemExit(1)


if __name__ == "__main__":
    if "--mutations" in sys.argv:
        mutations()
    else:
        run(quick="--quick" in sys.argv)
