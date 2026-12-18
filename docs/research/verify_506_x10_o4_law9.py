#!/usr/bin/env python3
"""Exact/certified verifier for docs/research/x10-o4-law9-506.md.

Scope: #506 milestone 2, exactly eps = 1/20, the B = L information slice
(h = L), the e = L/4 family (L = 4e, m = 4, N = e - 3), gap-map leaf O4.
Nothing here is a general lower bound, nothing here proves the diagonal
bound, and nothing closes O4.

Standard library only (Decimal for the certified interval stream,
fractions.Fraction for every exact comparison); no randomness.

Blocks:

  [A] the m = 4 chain laws by exhaustive enumeration of 4^4 noisy words,
      the cumulants from the log series, and the log 2 brackets;
  [B] the exact reformulations at small N: S_1 = sum_k A_k^2/A_{k+1}, the
      chi-square identity S_1 - 1 = chi^2(A(. - 1) || A) = chi^2(A || A(. + 1)),
      E_A[rho] = 1 - A_M, the shift identity E_A[rho f] = E_A[f(X+1)]
      - A_M f(M+1), and the generating identity sum_k A_k t^k =
      (p0 + p1 t + p2 t^2)^N at an exact rational t (the mgf identity is
      this at t = e^c);
  [C] the certified sweep: exact all pairs on 3 <= N <= 40, the certified
      stream on [41, 3000] (the audited range) and the extension
      [3001, 4000], and the ladder 5000..10^5, both bulk laws, certifying
      the two-sided (MI) for every pair 0 <= j <= j' <= 9 with the
      displayed b_j; pins the b_j from the exact suprema and the certified
      values of N(S_1-1) at N = 1000 and 10^5;
  [D] the moment-generating side of the half-step saddle point: the exact
      bound B(N) = exp(-1/V + N log phi(2/V) - 2 N mu / V) with
      V = N kappa_2, compared with 1 + 1225/N by rational exp/log bounds
      at N = 100000, 110449 (above), 110450, 200000 (below): the crossover
      is N = 110450 (computed certified interval), so even granting the
      pointwise comparison the route closes only from there;
  [E] the pointwise comparison error log rho(k) - Phi(k),
      Phi(k) = (k - 1/2 - N mu)/V, at N = 3000 (exact integers), 10000 and
      30000 (certified stream): the maximum is positive, 0.1821... /
      0.0591... / 0.0199... at k = 3 / 8 / 25, so the first-order
      comparison is false, and N * max = 546 / 591 / 599 does not vanish;
  [F] the note text pins.

Run:

    python3 verify_506_x10_o4_law9.py             # the default run
    python3 verify_506_x10_o4_law9.py --quick     # short ranges
    python3 verify_506_x10_o4_law9.py --far N     # one large-N spot check
    python3 verify_506_x10_o4_law9.py --mutations # mutation test of this file
"""

import math
import os
import re
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, getcontext
from fractions import Fraction as F

# ---------------------------------------------------------------------------
# the m = 4 bulk chain laws (exact integers, common denominator 60^4)
# ---------------------------------------------------------------------------
P0, P1, P2 = 12949201, 10798, 1
G_T = (12347649, 609102, 3249)
DEN = 60 ** 4
JMAX = 9

KAPPA2 = F(10793, 12960000)
MU = F(P1 + 2 * P2, DEN)

# b_0 = 1 and b_j = ceil(sqrt(sup_{3<=N<=200} N(S_j-1))) for j = 1..9
# (computed exact in the law5-law8 notes and re-derived in [C]).
B = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
     1960195539707, 334804958323590, 8068046294131618]

QUICK = "--quick" in sys.argv
RANGE_MAX = 100 if QUICK else 3000      # the audited certified range
EXT_MAX = 200 if QUICK else 4000        # the extension of this note
LADDER = (1000, 5000) if QUICK else (5000, 10000, 20000, 50000, 100000)

PREC = 40
CHECKS = [0]


def check(cond, message=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check %d failed: %s" % (CHECKS[0], message))


def frac(x):
    """Exact Fraction of a Decimal."""
    return F(*x.as_integer_ratio())


# ---------------------------------------------------------------------------
# rigorous rational exp/log bounds
# ---------------------------------------------------------------------------
def exp_lower(x, terms=120):
    """Rational lower bound of e^x for rational x."""
    if x < 0:
        return 1 / exp_upper(-x, terms)
    if x > 1:
        m = int(x) + 1
        return exp_lower(x / m, terms) ** m
    tot, term = F(0), F(1)
    for i in range(terms):
        tot += term
        term = term * x / (i + 1)
    return tot


def exp_upper(x, terms=120):
    """Rational upper bound of e^x for rational x."""
    if x < 0:
        return 1 / exp_lower(-x, terms)
    if x > 1:
        m = int(x) + 1
        return exp_upper(x / m, terms) ** m
    tot, term = F(0), F(1)
    for i in range(terms):
        tot += term
        term = term * x / (i + 1)
    return tot + 2 * term


def log2_lower():
    """Rational lower bound of log 2 by the atanh series at 1/3."""
    y, y2 = F(1, 3), F(1, 9)
    tot, term = F(0), y
    for i in range(120):
        tot += term / (2 * i + 1)
        term *= y2
    return 2 * tot


def log2_upper():
    y, y2 = F(1, 3), F(1, 9)
    tot, term = F(0), y
    for i in range(120):
        tot += term / (2 * i + 1)
        term *= y2
    return 2 * (tot + 2 * term / (2 * 120 + 1))


LOG2_LO = log2_lower()
LOG2_UP = log2_upper()


def log_lower(z):
    """Rational lower bound of log z for rational z > 0."""
    if z <= 0:
        raise ValueError("log of a nonpositive number")
    k = 0
    while z >= 2:
        z /= 2
        k += 1
    while z < 1:
        z *= 2
        k -= 1
    # 1 <= z < 2: log z = 2 atanh((z-1)/(z+1)), remainder bounded by the
    # alternating-free positive series tail.
    y, y2 = (z - 1) / (z + 1), ((z - 1) / (z + 1)) ** 2
    tot, term = F(0), y
    for i in range(120):
        tot += term / (2 * i + 1)
        term *= y2
    lo = 2 * tot
    if k >= 0:
        return k * LOG2_LO + lo
    return k * LOG2_UP + lo


def log_upper(z):
    """Rational upper bound of log z for rational z > 0."""
    if z <= 0:
        raise ValueError("log of a nonpositive number")
    k = 0
    while z >= 2:
        z /= 2
        k += 1
    while z < 1:
        z *= 2
        k -= 1
    y = (z - 1) / (z + 1)
    y2 = y * y
    tot, term = F(0), y
    for i in range(120):
        tot += term / (2 * i + 1)
        term *= y2
    up = 2 * (tot + 2 * term / (2 * 120 + 1))
    if k >= 0:
        return k * LOG2_UP + up
    return k * LOG2_LO + up


# ---------------------------------------------------------------------------
# [A] the chain laws and the cumulants
# ---------------------------------------------------------------------------
def chain_law_exhaustive(truth):
    """Enumerate all 4^4 noisy words: law of the number of (T,C) edges."""
    good, bad = F(19, 20), F(1, 60)
    law = [F(0)] * 3
    for y in range(4 ** 4):
        ys = [(y >> (2 * i)) & 3 for i in range(4)]
        w = F(1)
        for i in range(4):
            w *= good if ys[i] == truth[i] else bad
        law[sum(1 for i in range(3) if ys[i] == 3 and ys[i + 1] == 1)] += w
    return law


def cumulants(nmax, law=(P0, P1, P2)):
    """kappa_n = n! [z^n] log(sum_i p_i e^{iz} / 60^4), exact (log series)."""
    series = [F(0)] * (nmax + 1)
    for n in range(nmax + 1):
        series[n] = sum(F(pi, DEN) * F(i) ** n for i, pi in enumerate(law)) \
            / math.factorial(n)
    u = list(series)
    u[0] -= 1
    out = [F(0)] * (nmax + 1)
    power = [F(1)] + [F(0)] * nmax
    for m in range(1, nmax + 1):
        new = [F(0)] * (nmax + 1)
        for i in range(nmax + 1):
            if power[i] == 0:
                continue
            for j in range(nmax + 1 - i):
                if u[j] != 0:
                    new[i + j] += power[i] * u[j]
        power = new
        for n in range(nmax + 1):
            out[n] += (-1) ** (m + 1) * power[n] / m
    return {n: out[n] * math.factorial(n) for n in range(1, nmax + 1)}


def block_A():
    gA = chain_law_exhaustive((0, 0, 0, 0))
    gT = chain_law_exhaustive((3, 3, 3, 3))
    check(gA == [F(P0, DEN), F(P1, DEN), F(P2, DEN)], "gA_4")
    check(gT == [F(G_T[0], DEN), F(G_T[1], DEN), F(G_T[2], DEN)], "gT_4")
    check(sum(gA) == 1 and sum(gT) == 1, "chain laws are probability laws")
    kap = cumulants(5)
    check(kap[1] == F(1, 1200), "kappa_1")
    check(kap[2] == KAPPA2, "kappa_2")
    check(kap[3] == F(1077901, 1296000000), "kappa_3")
    check(kap[3] > 0 and kap[4] > 0, "kappa_3, kappa_4 > 0")
    check(F(693147, 1000000) < LOG2_LO < LOG2_UP < F(693148, 1000000),
          "log 2 in (0.693147, 0.693148)")


# ---------------------------------------------------------------------------
# exact polynomial power and kernels
# ---------------------------------------------------------------------------
def poly_power(N, law=(P0, P1, P2)):
    A = [1]
    for _ in range(N):
        Bp = [0] * (len(A) + 2)
        for i, a in enumerate(A):
            Bp[i] += a * law[0]
            Bp[i + 1] += a * law[1]
            Bp[i + 2] += a * law[2]
        A = Bp
    return A


def exact_coefficients(N, law=(P0, P1, P2)):
    """Exact integer coefficients of law^N by the forward recurrence."""
    p0, p1, p2 = law
    out = [p0 ** N]
    cm2, cm1 = 0, p0 ** N
    for k in range(1, 2 * N + 1):
        ck = (p1 * (N - k + 1) * cm1 + p2 * (2 * N - k + 2) * cm2) // (k * p0)
        out.append(ck)
        cm2, cm1 = cm1, ck
    return out


def kernel_of(A, j, jp):
    """Exact T_{j,j'} = sum_k A_{k-j}A_{k-j'}/A_k (normalised by sum A)."""
    D = sum(A)
    M = len(A) - 1
    if max(j, jp) > M:
        return F(0)
    tot = F(0)
    for k in range(max(j, jp), M + 1):
        tot += F(A[k - j] * A[k - jp], A[k])
    return tot / D


# ---------------------------------------------------------------------------
# [B] the exact reformulations at small N
# ---------------------------------------------------------------------------
def block_B():
    for N in range(1, 9):
        A = poly_power(N)
        M = len(A) - 1
        D = sum(A)
        S1 = sum(F(A[k - 1] ** 2, A[k]) for k in range(1, M + 1)) / D
        alt = sum(F(A[k] ** 2, A[k + 1]) for k in range(0, M)) / D
        check(S1 == alt, "S_1 shifted identity N=%d" % N)
        chi1 = sum(F((A[k - 1] - A[k]) ** 2, A[k]) for k in range(1, M + 1)) / D
        chi2 = sum(F((A[k] - A[k + 1]) ** 2, A[k + 1]) for k in range(0, M)) / D
        check(chi1 == chi2, "chi-square translation N=%d" % N)
        check(chi1 == S1 - 1 + 2 * F(A[M], D) - F(A[0], D),
              "chi-square identity N=%d" % N)
        check(S1 - 1 == chi1 + F(A[0], D) - 2 * F(A[M], D),
              "S_1 - 1 = chi^2 + A_0 - 2 A_M N=%d" % N)
        rho = [F(0)] + [F(A[k - 1], A[k]) for k in range(1, M + 1)]
        check(sum(F(A[k], D) * rho[k] for k in range(M + 1)) == 1 - F(A[M], D),
              "E[rho] = 1 - A_M N=%d" % N)
        # shift identity: E[rho f] = E[f(X+1)] - A_M f(M+1) with f = rho on
        # [0, M] and f(M+1) = 0
        lhs = sum(F(A[k], D) * rho[k] * rho[k] for k in range(M + 1))
        rhs = sum(F(A[i], D) * rho[i + 1] for i in range(M))
        check(lhs == rhs, "shift identity N=%d" % N)
        # generating identity at an exact rational t (the mgf identity is
        # this at t = e^c, checked with rigorous brackets)
        t = F(5, 3)
        check(sum(F(A[k], D) * t ** k for k in range(M + 1))
              == (F(P0, DEN) + F(P1, DEN) * t + F(P2, DEN) * t * t) ** N,
              "generating identity N=%d" % N)
        c = F(1, 7)
        t_hi = exp_upper(c)
        lhs_lo = sum(F(A[k], D) * exp_lower(c * k) for k in range(M + 1))
        phi_hi = (F(P0, DEN) + F(P1, DEN) * t_hi + F(P2, DEN) * t_hi * t_hi) ** N
        check(lhs_lo <= phi_hi, "mgf identity (bracket) N=%d" % N)
        # the certified stream against the exact diagonal
        diag = kernel_diagonals(N)
        exact = sum(F(A[k - 1] ** 2, A[k]) for k in range(1, M + 1)) / D
        (an, ad), (bn, bd), _ = diag[1]
        check(exact.numerator * ad >= an * exact.denominator
              and exact.numerator * bd <= bn * exact.denominator,
              "stream contains the exact S_1 N=%d" % N)


# ---------------------------------------------------------------------------
# [C] the certified stream
# ---------------------------------------------------------------------------
def kernel_diagonals(N, law=(P0, P1, P2), prec=PREC):
    """Certified intervals for S_j = T_{j,j}, j = 0..9, and tau_j, for A = law^N.

    Coefficients c_k of (p0 + p1 x + p2 x^2)^N by the exact recurrence
        k p0 c_k = p1 (N-k+1) c_{k-1} + p2 (2N-k+2) c_{k-2}.
    For k <= N+1 every coefficient on the right is nonnegative, so the
    recurrence has no cancellation there; beyond N+1 the term
    p1 (N-k+1) is negative and the forward recurrence loses digits, so it
    is stopped at K = N+1.  The coefficients c_{M-l}, l <= 11, are
    computed exactly by the backward recurrence (integer division), and
    the omitted middle is bounded by the Cramer tail
        sum_{k>K} c_{k-j}^2/c_k <= R_j(M) P(X > K-j)
                                  <= R_j(M) (M+1) exp(-N I((K-j+1)/N)),
    since R_j is nondecreasing (log-concavity) and Theorem 7.4 (Cramer,
    imported audited) gives P(X > t) <= (M+1) exp(-N I((t+1)/N)).

    The stream carries `prec` significant digits with rounding unit
    u = 10^{1-prec}: at most K <= M steps with 4 roundings each (two
    multiplications, one addition, one division by the exact integer
    k p0), 4 per ratio term (two products, one division, one
    accumulation) over 9 terms, N for each of c_0 = p0^N and D = 60^{4N}
    (decimal powers are only almost always correctly rounded), and one
    for the final ratio: below 42 M u, well inside
    EPS(N) = 12 M 10^{-38} = 120 M u.
    """
    p0, p1, p2 = law
    ctx = getcontext()
    ctx.prec = prec
    ctx.Emax = 10 ** 9
    ctx.Emin = -(10 ** 9)
    d = Decimal(1).scaleb(-(prec - 2))
    M = 2 * N
    K = N + 1
    cm2, cm1 = Decimal(0), Decimal(p0) ** N
    win = [cm1]
    acc = [Decimal(0)] * (JMAX + 1)
    for k in range(1, K + 1):
        a = p1 * (N - k + 1)
        b = p2 * (2 * N - k + 2)
        ck = (Decimal(a) * cm1 + Decimal(b) * cm2) / (Decimal(k) * p0)
        win.insert(0, ck)
        if len(win) > JMAX + 1:
            win.pop()
        for j in range(1, min(JMAX, k) + 1):
            acc[j] += win[j] * win[j] / ck
        cm2, cm1 = cm1, ck
    L_TOP = JMAX + 2
    top = [p2 ** N, N * p1 * p2 ** (N - 1)] + [0] * (L_TOP - 1)
    for l in range(2, L_TOP + 1):
        k = M - l + 2
        top[l] = (k * p0 * top[l - 2] - p1 * (N - k + 1) * top[l - 1]) \
            // (p2 * (2 * N - k + 2))
    D = Decimal(DEN) ** N
    eps = 12 * M * d
    one = Decimal(1)
    out = []
    full = DEN ** N
    for j in range(JMAX + 1):
        if j > M:
            out.append(((0, 1), (0, 1), (1, 1)))
            continue
        # tau_j = sum of the last j atoms, as a raw pair over the full mass
        tn, td = sum(top[:j]), full
        if tn > td:
            tn, td = 1, 1        # tail of the middle, as a raw pair
        if K + 1 > N // 1200:
            ilow = max(F(0), cramer_rate_lower(F(K - j + 1, N), law))
            w = min(F(1), F(M + 1) * exp_neg_upper(N * ilow))
            tnum, tden = top[j] * w.numerator, top[0] * w.denominator
        else:
            tnum, tden = top[j], top[0]
        partial_lo = acc[j] * (one - eps) / (D * (one + eps))
        partial_hi = acc[j] * (one + eps) / (D * (one - eps))
        an, ad = partial_lo.as_integer_ratio()
        bn, bd = partial_hi.as_integer_ratio()
        out.append(((an, ad), (bn * tden + tnum * bd, bd * tden), (tn, td)))
    return out


_PSI8 = {}


def cramer_rate_lower(u, law=(P0, P1, P2)):
    """Rational lower bound of I(u) = sup_s (s u - log psi(s)).

    For any rational s >= 0, psi_hi(s) is an exact rational upper bound of
    psi(s) and log z <= z - 1, so I(u) >= s u - (psi_hi(s) - 1); the best of
    a small grid is used (R-O4L9-3: s = 8 alone is useless for gT_4, whose
    psi(8) = 2368.75... is enormous).
    """
    best = F(0)
    for s in (1, 2, 4, 8):
        key = (s, law)
        if key not in _PSI8:
            p0, p1, p2 = law
            es = exp_upper(F(s))
            _PSI8[key] = (F(p0) + F(p1) * es + F(p2) * es * es) / DEN
        best = max(best, s * u - (_PSI8[key] - 1))
    return best


def exp_neg_upper(a):
    """Rational upper bound of e^{-a}, a >= 0 (e > 2, and the quadratic)."""
    if a < 1:
        return 1 - a + a * a / 2
    n = min(int(a), 500)
    return F(1, 2 ** n)


def certify(N, law, sup, store=None, pairs=True):
    diag = kernel_diagonals(N, law)
    for j in range(1, JMAX + 1):
        (an, ad), (bn, bd), (tn, td) = diag[j]
        check((bn - bd) * N <= B[j] * B[j] * bd,
              "diagonal upper N=%d j=%d" % (N, j))
        check(2 * tn * N <= B[j] * B[j] * td,
              "diagonal lower N=%d j=%d" % (N, j))
        check(an >= 0 and bn >= 0, "kernel positive N=%d j=%d" % (N, j))
        # sup = max N (S_1 - 1), kept as a raw pair
        vn, vd = N * (bn - bd), bd
        if vn * sup[j][1] > sup[j][0] * vd:
            sup[j] = (vn, vd)
    var = []
    for j in range(1, JMAX + 1):
        (an, ad), (bn, bd), (tn, td) = diag[j]
        vn = bn * td * td - bd * (td - tn) ** 2
        vd = bd * td * td
        check(vn >= 0, "variance nonnegative N=%d j=%d" % (N, j))
        var.append((vn, vd))
    if not pairs:
        # the pair cross-products are too big beyond N = 10^5; the diagonal
        # checks above are linear in the size of the integers
        if store is not None:
            (an, ad), (bn, bd), (tn, td) = diag[1]
            store[N] = (an, ad, bn, bd)
        return
    for j in range(1, JMAX + 1):
        a, b = var[j - 1]
        (_, _, (tn, td)) = diag[j]
        for jp in range(j, JMAX + 1):
            c, d = var[jp - 1]
            (_, _, (tpn, tpd)) = diag[jp]
            R2 = B[j] * B[jp]
            check(a * c * N * N <= R2 * R2 * b * d,
                  "pair upper N=%d (%d,%d)" % (N, j, jp))
            check((tn * tpd + tpn * td) * N <= R2 * td * tpd,
                  "pair lower N=%d (%d,%d)" % (N, j, jp))
    if store is not None:
        (an, ad), (bn, bd), (tn, td) = diag[1]
        store[N] = (an, ad, bn, bd)


def exact_all_pairs():
    sup = {name: [F(0)] * (JMAX + 1) for name in ("gA_4", "gT_4")}
    for name, law in (("gA_4", (P0, P1, P2)), ("gT_4", G_T)):
        for N in range(3, 41):
            A = exact_coefficients(N, law)
            for j in range(JMAX + 1):
                for jp in range(j, JMAX + 1):
                    T = kernel_of(A, j, jp)
                    check(T - 1 <= F(B[j] * B[jp], N),
                          "exact pair upper %s N=%d (%d,%d)" % (name, N, j, jp))
                    if j == jp:
                        sup[name][j] = max(sup[name][j], N * (T - 1))
    return sup


S1_AT = {}


def block_C():
    t0 = time.time()
    sup = exact_all_pairs()
    gA = sup["gA_4"]
    check(F(1201323686, 10 ** 6) < gA[1] < F(1201323687, 10 ** 6),
          "exact supremum N(S_1-1) at N=3 in (1201.323686, 1201.323687)")
    check(F(2246, 100) < sup["gT_4"][1] < F(2247, 100),
          "gT_4 supremum N(S_1-1) = 22.46... at j=1")
    for j in range(1, JMAX + 1):
        check(sup["gT_4"][j] <= gA[j], "gT_4 supremum <= gA_4 at j=%d" % j)
        check(gA[j] <= F(B[j]) ** 2, "b_%d covers the exact supremum" % j)
        check(F(B[j] - 1) ** 2 < gA[j], "b_%d is the ceiling" % j)
    check(B == [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
                1960195539707, 334804958323590, 8068046294131618], "displayed b_j")
    supA = [(0, 1)] * (JMAX + 1)
    pinned = {EXT_MAX, 1000} | set(LADDER)
    for N in range(41, EXT_MAX + 1):
        certify(N, (P0, P1, P2), supA, store=S1_AT if N in pinned else None)
        certify(N, G_T, supA)
    for N in LADDER:
        certify(N, (P0, P1, P2), supA, store=S1_AT if N in pinned else None)
        certify(N, G_T, supA)
    for j in range(1, JMAX + 1):
        check(supA[j][0] <= B[j] * B[j] * supA[j][1],
              "swept supremum <= b_%d^2" % j)
    # exact pins at fixed N: a shortened range or ladder loses one of them
    windows = [(1000, F(1200779, 1000), F(1200780, 1000)),
               (EXT_MAX, F(1200784, 1000), F(1200785, 1000)) if EXT_MAX <= 1000
                else (EXT_MAX, F(1200778, 1000), F(1200780, 1000)),
               (LADDER[-1], F(1200778, 1000), F(1200780, 1000))]
    for N, lo, hi in windows:
        check(N in S1_AT, "N=%d certified" % N)
        an, ad, bn, bd = S1_AT[N]
        check(lo * ad < N * (an - ad) and N * (bn - bd) < hi * bd,
              "certified N(S_1-1) at N=%d in the displayed window" % N)
    print("certified sweep [41,%d] and ladder %s, both laws (%.1f s); "
          "N(S_1-1): 1000 -> %.6f, %d -> %.6f"
          % (EXT_MAX, list(LADDER), time.time() - t0,
             float(1000 * (F(S1_AT[1000][0], S1_AT[1000][1]) - 1)), EXT_MAX,
             float(EXT_MAX * (F(S1_AT[EXT_MAX][0], S1_AT[EXT_MAX][1]) - 1))))


# ---------------------------------------------------------------------------
# [D] the moment-generating side of the half-step saddle point
# ---------------------------------------------------------------------------
def mgf_exponent_interval(N, terms=16):
    """Rigorous [lo, hi] of E(N) = log B(N) = 1/V + N sum_{r>=3} kappa_r t^r/r!,
    t = 2/V, V = N kappa_2.

    The remainder uses the Cauchy bound |kappa_r| t^r/r! <= C (4t)^r with
    C = 7/10^4: log phi is analytic in |z| <= 1/4 (|phi - 1| <= (1/1200)
    (1/4) e^{1/2} < 1/2 there), so |[z^r] log phi| <= C 4^r with
    C = max |log phi| <= 2 max |phi - 1| <= 7/10^4.
    """
    V = N * KAPPA2
    t = 2 / V
    kap = cumulants(terms)
    S = sum(kap[r] * t ** r / math.factorial(r) for r in range(3, terms + 1))
    rem = F(7, 10 ** 4) * (4 * t) ** (terms + 1) / (1 - 4 * t)
    E = 1 / V + N * S
    return E - N * rem, E + N * rem


def block_D():
    for N, above in ((30000, True), (100000, True), (110449, True),
                     (110450, False), (200000, False)):
        e_lo, e_hi = mgf_exponent_interval(N)
        target = 1 + F(1225, N)
        if above:
            check(exp_lower(e_lo) > target, "half-step mgf bound above 1+1225/N at N=%d" % N)
        else:
            check(exp_upper(e_hi) < target, "half-step mgf bound below 1+1225/N at N=%d" % N)
    print("mgf route: bound above the target at N=110449, below at N=110450")


# ---------------------------------------------------------------------------
# [E] the pointwise comparison profile
# ---------------------------------------------------------------------------
def log_series(z, terms=40, upper=False):
    """Rational bracket of log z, z > 0, atanh series with `terms` terms."""
    if z <= 0:
        raise ValueError("log of a nonpositive number")
    k = 0
    while z >= 2:
        z /= 2
        k += 1
    while z < 1:
        z *= 2
        k -= 1
    y = (z - 1) / (z + 1)
    y2 = y * y
    tot, term = F(0), y
    for i in range(terms):
        tot += term / (2 * i + 1)
        term *= y2
    val = 2 * tot
    if upper:
        val += 2 * term / (2 * terms + 1)
    l2 = LOG2_UP if (upper or k >= 0) else LOG2_LO
    if k >= 0:
        return k * (LOG2_UP if upper else LOG2_LO) + val
    return k * (LOG2_LO if upper else LOG2_UP) + val


def err_profile_exact(N):
    """Comparison error log rho(k) - Phi(k) as Decimal floats.

    rho is propagated by the exact Riccati recurrence
        rho(1) = p0/(N p1),  rho(k) = k p0 / (p1 (N-k+1) + p2 (2N-k+2) rho(k-1))
    (Lemma Q1, imported audited) in 40-digit Decimal arithmetic; the
    relative error accumulates linearly in k, at most 4 M 10^{-39}, far
    below the 10^{-3} windows pinned in [E].  The exact integer A is
    returned for the rigorous pins at selected k.
    """
    A = exact_coefficients(N)
    V = N * KAPPA2
    M = 2 * N
    out = {}
    rho = Decimal(P0) / (Decimal(N) * Decimal(P1))
    for k in range(1, M + 1):
        if k > 1:
            rho = Decimal(k * P0) / (Decimal(P1 * (N - k + 1))
                                    + Decimal(P2 * (2 * N - k + 2)) * rho)
        if rho <= 0:
            break
        out[k] = float(rho.ln()) - float((k - F(1, 2) - N * MU) / V)
    return A, out


def err_at(A, k):
    """Rigorous bracket [lo, hi] of log rho(k) - Phi(k) at N = (M/2) for exact A."""
    N = (len(A) - 1) // 2
    V = N * KAPPA2
    Phi = (k - F(1, 2) - N * MU) / V
    z = F(A[k - 1], A[k])
    return log_series(z, upper=False) - Phi, log_series(z, upper=True) - Phi


def err_profile_stream(N):
    """Comparison error from the 60-digit stream; its error is ~1e-55, far
    below the 1e-3 windows pinned in [E]."""
    ctx = getcontext()
    ctx.prec = 60
    ctx.Emax = 10 ** 9
    ctx.Emin = -(10 ** 9)
    V = N * KAPPA2
    cm2, cm1 = Decimal(0), Decimal(P0) ** N
    out = {}
    for k in range(1, N + 2):
        ck = (Decimal(P1 * (N - k + 1)) * cm1 + Decimal(P2 * (2 * N - k + 2)) * cm2) \
            / (Decimal(k * P0))
        if ck <= 0:
            break
        Phi = (Decimal(k) - Decimal(1) / 2 - N * Decimal(MU.numerator) / MU.denominator) \
            / (N * Decimal(KAPPA2.numerator) / KAPPA2.denominator)
        out[k] = float(cm1.ln() - ck.ln() - Phi)
        cm2, cm1 = cm1, ck
    return out


def block_E():
    A, prof = err_profile_exact(3000)
    mx = max(prof.values())
    kx = max(prof, key=prof.get)
    check(kx == 3, "max of the comparison error at N=3000 is at k=3")
    lo2, hi2 = err_at(A, 2)
    lo3, hi3 = err_at(A, 3)
    check(F(182, 1000) < lo3 < hi3 < F(183, 1000),
          "max comparison error at N=3000 in (0.182,0.183)")
    check(lo2 > F(176, 1000), "comparison error at N=3000, k=2 > 0.176")
    for k in (1, 5):
        lo, hi = err_at(A, k)
        check(hi < 0, "comparison error negative at k=%d" % k)
    for N, lo_w, hi_w, kstar in ((10000, F(59, 1000), F(60, 1000), 8),
                                (30000, F(19, 1000), F(20, 1000), 25)):
        pr = err_profile_stream(N)
        mx = max(pr.values())
        kx = max(pr, key=pr.get)
        check(lo_w < F(str(mx)) < hi_w, "max comparison error at N=%d in range" % N)
        check(kx == kstar, "argmax at N=%d is k=%d" % (N, kstar))
        check(N * lo_w > 500, "N * max does not vanish at N=%d" % N)
    print("comparison profile: N=3000 max 0.1821... at k=3; N=10^4 0.0591... at k=8; "
          "N=3*10^4 0.0199... at k=25")


# ---------------------------------------------------------------------------
# [F] note text pins
# ---------------------------------------------------------------------------
NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "x10-o4-law9-506.md")

PINS = [
    "110450",
    "57401",
    "278 <= N",
    "0.182191863",
    "k_T = 46.21",
    "1200.779494",
    "1200.778294",
    "42 M u",
    "1.0003708",
    "1/kappa_2 = 1200.778282",
]


def block_F():
    if not os.path.exists(NOTE):
        check(False, "note missing: %s" % NOTE)
        return
    text = open(NOTE, encoding="utf-8").read()
    for pin in PINS:
        check(pin in text, "note pin %r" % pin)


# ---------------------------------------------------------------------------
# [G] the Riccati denominator bound: a proved finite range
# ---------------------------------------------------------------------------
C_SPLIT = F(1, 16)


def raw_moments(N, law=(P0, P1, P2)):
    """Exact (E X^2, E X^3, E X^4) for X = sum of N iid copies of `law`."""
    p0, p1, p2 = (F(x, DEN) for x in law)
    m1 = p1 + 2 * p2
    m2 = p1 + 4 * p2
    m3 = p1 + 8 * p2
    m4 = p1 + 16 * p2
    k2 = m2 - m1 ** 2
    k3 = m3 - 3 * m2 * m1 + 2 * m1 ** 3
    k4 = m4 - 4 * m3 * m1 - 3 * m2 ** 2 + 12 * m2 * m1 ** 2 - 6 * m1 ** 4
    K1, K2, K3, K4 = N * m1, N * k2, N * k3, N * k4
    return (K2 + K1 ** 2, K3 + 3 * K2 * K1 + K1 ** 3,
            K4 + 4 * K3 * K1 + 3 * K2 ** 2 + 6 * K2 * K1 ** 2 + K1 ** 4)


def moment_bound(N, law=(P0, P1, P2)):
    """Rigorous upper bound of S_1(N), for c = 1/16 and N >= 2.

    For 1 <= k <= N+1 the Riccati recurrence (Lemma Q1) gives
    rho(k) <= k p0/(p1 (N-k+1)) (the denominator is positive and the
    other terms nonnegative).  With K0 = floor(c N):
      sum_{k<=K0} A_k (k/(N-k+1))^2 <= (1/N^2) sum_{k<=K0} A_k k^2
        (1-k/N)^{-2} <= (1/N^2) [E X^2 + 2 E X^3/N + Q E X^4/N^2],
      Q = (3-2c)/(1-c)^2, since (1-x)^{-2} <= 1 + 2x + Q x^2 on [0,c];
    and, rho being nondecreasing with rho(M) = N p1/p2,
      sum_{k>K0} A_k rho(k)^2 <= (N p1/p2)^2 P(X > K0)
        <= (N p1/p2)^2 (M+1) exp(-N (4c - (psi(4)-1)))
    by Theorem 7.4 and the tilt s = 4.
    """
    p0, p1, p2 = (F(x, DEN) for x in law)
    EX2, EX3, EX4 = raw_moments(N, law)
    Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT) ** 2
    main = (p0 / p1) ** 2 * (EX2 / N ** 2 + 2 * EX3 / N ** 3 + Q * EX4 / N ** 4)
    e4 = exp_upper(F(4))
    psi4 = (F(law[0]) + F(law[1]) * e4 + F(law[2]) * e4 * e4) / DEN
    IL = 4 * C_SPLIT - (psi4 - 1)
    return main + (N * p1 / p2) ** 2 * (2 * N + 1) * exp_neg_upper(N * IL)


MOM_LO, MOM_HI = 278, 57401


def block_G():
    # the moment formulas against the exact coefficients at N = 3
    A = exact_coefficients(3)
    D = DEN ** 3
    direct = tuple(sum(F(A[k] * k ** s, D) for k in range(len(A))) for s in (2, 3, 4))
    check(direct == raw_moments(3), "raw moments at N=3")
    lo, hi = MOM_LO, MOM_HI
    rng = range(lo, lo + 200) if QUICK else range(lo, hi + 1)
    for N in rng:
        check(moment_bound(N) <= 1 + F(1225, N),
              "moment bound at N=%d" % N)
    if not QUICK:
        check(moment_bound(hi) <= 1 + F(1225, hi), "moment bound at N=hi")
    check(moment_bound(lo - 1) > 1 + F(1225, lo - 1), "moment bound fails at N=lo-1")
    check(moment_bound(hi + 1) > 1 + F(1225, hi + 1), "moment bound fails at N=hi+1")
    print("moment bound: (D1) proved for %d <= N <= %d" % (lo, hi))


# ---------------------------------------------------------------------------
# mutation mode
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("B = [1, 35, 1145", "B = [1, 34, 1145"),
    ("(30000, True), (100000, True)", "(30000, False), (100000, True)"),
    ("check(exp_lower(e_lo) > target,", "check(exp_lower(e_lo) > target + 1,"),
    ("for N in range(41, EXT_MAX + 1):", "for N in range(41, EXT_MAX + 1, 2):"),
    ("if K + 1 > N // 1200:", "if False:"),
    ("LADDER = (1000, 5000) if QUICK", "LADDER = (5000,) if QUICK"),
    ("check(kx == 3,", "check(kx == 2,"),
    ("check(lo2 > F(176, 1000),", "check(lo2 > F(177, 1000),"),
    ("check(F(182, 1000) < lo3 < hi3 < F(183, 1000),",
     "check(F(1821, 10000) < lo3 < hi3 < F(183, 1000),"),
    ("check(kap[2] == KAPPA2,", "check(kap[2] == KAPPA2 / 2,"),
    ("check(S1 == alt,", "check(S1 == alt + 1,"),
    ("ck = (Decimal(a) * cm1 + Decimal(b) * cm2) / (Decimal(k) * p0)",
     "ck = (Decimal(a) * cm1 + Decimal(b) * cm2) / (Decimal(k) * p0 + 1)"),
    ("MOM_LO, MOM_HI = 278, 57401", "MOM_LO, MOM_HI = 278, 5740"),
    ("Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT) ** 2", "Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT)"),
]


def run_mutations(start=0, end=None):
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    caught = 0
    end = len(MUTATIONS) if end is None else end
    for i, (old, new) in enumerate(MUTATIONS[start:end], start):
        if old not in src:
            raise AssertionError("mutation %d: pattern not found: %r" % (i, old))
        mutant = src.replace(old, new)
        # R-O4L9-4: the mutant must live next to the note, else block [F]
        # fails on the missing note and every mutant counts as caught
        with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False,
                                        dir=os.path.dirname(os.path.abspath(__file__))) as fh:
            fh.write(mutant)
            path = fh.name
        try:
            res = subprocess.run([sys.executable, path, "--quick"],
                                 capture_output=True, text=True, timeout=1800)
            ok = res.returncode != 0
        finally:
            os.unlink(path)
        if ok:
            caught += 1
        else:
            print("SURVIVED mutation %d: %r -> %r" % (i, old, new))
    print("%d of %d mutations caught" % (caught, end - start))
    if caught != end - start:
        raise SystemExit(1)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    if "--mutations" in sys.argv:
        i = sys.argv.index("--mutations")
        spec = sys.argv[i + 1] if len(sys.argv) > i + 1 and ":" in sys.argv[i + 1] else None
        if spec:
            a, b = spec.split(":")
            run_mutations(int(a), int(b))
        else:
            run_mutations()
        return
    if "--far" in sys.argv:
        N = int(sys.argv[sys.argv.index("--far") + 1])
        t0 = time.time()
        sup = [(0, 1)] * (JMAX + 1)
        pairs = N <= 100000
        for law in ((P0, P1, P2), G_T):
            certify(N, law, sup, pairs=pairs)
        print("far N=%d: diagonal bounds %s, both laws (%.1f s)"
              % (N, "and (MI) certified for every pair" if pairs
                 else "certified (pair cross-products skipped at this size)",
                 time.time() - t0))
        print("OK: %d exact checks passed" % CHECKS[0])
        return
    if "--sweep" in sys.argv:
        i = sys.argv.index("--sweep")
        a, b = (int(v) for v in sys.argv[i + 1].split(":"))
        t0 = time.time()
        sup = [(0, 1)] * (JMAX + 1)
        for N in range(a, b + 1):
            certify(N, (P0, P1, P2), sup)
            certify(N, G_T, sup)
        print("sweep [%d,%d]: (MI) certified for every pair, both laws (%.1f s)"
              % (a, b, time.time() - t0))
        print("OK: %d exact checks passed" % CHECKS[0])
        return
    if "--pin" in sys.argv:
        N = int(sys.argv[sys.argv.index("--pin") + 1])
        sup = [(0, 1)] * (JMAX + 1)
        for law in ((P0, P1, P2), G_T):
            certify(N, law, sup)
        vn, vd = sup[1]
        print("pin N=%d: N(S_1-1) = %.9f (upper), (MI) certified for every pair, both laws"
              % (N, float(F(vn, vd))))
        print("OK: %d exact checks passed" % CHECKS[0])
        return
    if "--mom" in sys.argv:
        i = sys.argv.index("--mom")
        a, b = (int(v) for v in sys.argv[i + 1].split(":"))
        t0 = time.time()
        for N in range(a, b + 1):
            check(moment_bound(N) <= 1 + F(1225, N), "moment bound at N=%d" % N)
        print("moment bound [%d,%d]: all <= 1 + 1225/N (%.1f s)" % (a, b, time.time() - t0))
        print("OK: %d exact checks passed" % CHECKS[0])
        return
    t0 = time.time()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_G()
    block_F()
    print("OK: %d exact checks passed in %.1f s" % (CHECKS[0], time.time() - t0))


if __name__ == "__main__":
    main()
