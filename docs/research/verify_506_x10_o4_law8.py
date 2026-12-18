#!/usr/bin/env python3
"""Exact/certified verifier for docs/research/x10-o4-law8-506.md.

Scope: #506 milestone 2, exactly eps = 1/20, the B = L information slice
(h = L), the e = L/4 family (L = 4e, m = 4, N = e - 3), gap-map leaf O4.
Nothing here is a general lower bound and nothing here closes O4.

Standard library only (Decimal for the certified interval stream,
fractions.Fraction for the exact comparisons); no randomness.

Blocks:

  [A] the m = 4 chain laws by exhaustive enumeration of 4^4 noisy words and
      the cumulants by the log-series of the moment generating polynomial;
  [B] the streaming kernel against a direct exact convolution for N <= 8
      (the exact rational interval must contain the streamed interval);
  [C] the certified sweep: for every N of the stated ranges the diagonal
      intervals S_j and the tail masses tau_j certify the two-sided (MI)
      for every pair 0 <= j <= j' <= 9, with the displayed b_j; pins the
      b_j, the location of the suprema and exact values of N(S_1-1);
  [D] the second-order Edgeworth constants: q_3, q_4, C_rem, the repaired
      Ee (no (nmax+1)! in the Cauchy term), the two N_main thresholds and
      their monotonicity in b_1, and the K-dependent floor of the central
      error against the tail requirement;
  [E] Theorem 7.5: the exact Fisher identity with the last atom, the exact
      counterexample to the convolution step, the exact constant and the
      finite computation 1 <= N <= 40;
  [F] the note text pins.

Run:

    python3 verify_506_x10_o4_law8.py            # about 5 minutes
    python3 verify_506_x10_o4_law8.py --quick    # short ranges
    python3 verify_506_x10_o4_law8.py --far N    # one large-N spot check
    python3 verify_506_x10_o4_law8.py --mutations
"""

import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, getcontext
from fractions import Fraction as F
from pathlib import Path

# ---------------------------------------------------------------------------
# the m = 4 bulk chain laws (exact integers, common denominator 60^4)
# ---------------------------------------------------------------------------
P0, P1, P2 = 12949201, 10798, 1
G_T = (12347649, 609102, 3249)
DEN = 60 ** 4
JMAX = 9

KAPPA2 = F(10793, 12960000)
KAPPA3 = F(1077901, 1296000000)
KAPPA4 = F(23222289553, 27993600000000)
KAPPA5 = F(6930521859041, 8398080000000000)

# b_0 = 1 and b_j = ceil(sqrt(sup_{3<=N<=200} N(S_j-1))) for j = 1..9
# (computed exact; pinned here and re-derived in block [C]).
B = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
     1960195539707, 334804958323590, 8068046294131618]
B1SQ = F(1201323700, 10 ** 6)          # ceil(sup * 1e6)/1e6, the exact bound used

PREC = 40                              # significant digits of the stream
QUICK = "--quick" in sys.argv
RANGE_MAX = 100 if QUICK else 3000
LADDER = (1000, 5000) if QUICK else (5000, 10000, 20000, 50000, 100000)

CHECKS = [0]


def check(cond, message=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check %d failed: %s" % (CHECKS[0], message))


def frac(x):
    """Exact Fraction of a Decimal."""
    return F(*x.as_integer_ratio())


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
    """kappa_n = n! [z^n] log(p0 + p1 e^z + p2 e^{2z}) / 60^4, exact."""
    # log of the normalized mgf: log(sum p_i e^{iz}) - log(DEN), series in z
    series = [F(0)] * (nmax + 1)
    for n in range(nmax + 1):
        series[n] = sum(F(pi, DEN) * F(i) ** n for i, pi in enumerate(law)) \
            / math.factorial(n)
    # log(series) with series[0] = 1
    u = list(series)
    u[0] -= 1                       # log(1 + u)
    out = [F(0)] * (nmax + 1)
    power = [F(1)] + [F(0)] * nmax   # u^m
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
    check(kap[2] == KAPPA2, "kappa_2")
    check(kap[3] == KAPPA3, "kappa_3")
    check(kap[4] == KAPPA4, "kappa_4")
    check(kap[5] == KAPPA5, "kappa_5")
    check(kap[1] == F(1, 1200), "kappa_1")
    for n in range(1, 6):
        check(kap[n] > 0, "kappa_%d > 0" % n)
    check(1 / KAPPA2 == F(12960000, 10793), "1/kappa_2 pinned")


# ---------------------------------------------------------------------------
# [B] the streaming certified kernel
# ---------------------------------------------------------------------------
def kernel_diagonals(N, law=(P0, P1, P2), prec=PREC):
    """Certified intervals for S_j = T_{j,j}, j = 0..9, and tau_j, for A = law^N.

    Coefficients c_k of (p0 + p1 x + p2 x^2)^N by the exact recurrence
        k p0 c_k = p1 (N-k+1) c_{k-1} + p2 (2N-k+2) c_{k-2}.
    For k <= N+1 every coefficient on the right is nonnegative, so the
    recurrence has no cancellation there; beyond N+1 the term
    p1 (N-k+1) is negative and the forward recurrence loses digits, so it
    is stopped at K = N+1.  The remaining coefficients c_{M-l}, l <= 11,
    are computed exactly by the backward recurrence (integer division),
    and the omitted middle is bounded by the proved Cramer tail
        sum_{k>K} c_{k-j}^2/c_k <= (c_{M-j}/c_M) * P(X > K-j)
                                  <= R_j(M) (M+1) exp(-N I((K-j+1)/N)),
    since R_j is nondecreasing (log-concavity) and Theorem 7.4 (Cramer).

    The stream carries `prec` significant digits.  Every value has the
    rigorous relative error bound EPS(N) = 12*M*d, M = 2N,
    d = 10^{-(prec-2)}: at most K <= M steps with 4 roundings each (two
    multiplications, one addition, one division by the exact integer
    k p0), two for c_0 = p0^N, one for a ratio, one for a product and one
    per accumulation; all terms are positive, so relative errors add and
    24 N d covers the chain c_k -> ratio -> product -> sum.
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
    # exact top coefficients c_{M-l} by the backward recurrence
    L_TOP = JMAX + 2
    top = [p2 ** N, N * p1 * p2 ** (N - 1)] + [0] * (L_TOP - 1)
    for l in range(2, L_TOP + 1):
        k = M - l + 2
        top[l] = (k * p0 * top[l - 2] - p1 * (N - k + 1) * top[l - 1]) \
            // (p2 * (2 * N - k + 2))
    D = Decimal(DEN) ** N
    eps = 12 * M * d
    one = Decimal(1)
    S_lo = [F(1)] * (JMAX + 1)
    S_hi = [F(1)] * (JMAX + 1)
    R = [F(top[j], top[0]) for j in range(JMAX + 1)]
    tau = [F(sum(top[:j]), sum(top)) for j in range(JMAX + 1)]
    for j in range(1, JMAX + 1):
        partial_lo = acc[j] * (one - eps) / (D * (one + eps))
        partial_hi = acc[j] * (one + eps) / (D * (one - eps))
        if K + 1 > N // 1200:
            ilow = max(F(0), cramer_rate_lower(F(K - j + 1, N)))
            tail = R[j] * F(M + 1) * exp_neg_upper(N * ilow)
        else:
            tail = R[j]
        S_lo[j] = frac(partial_lo)
        S_hi[j] = frac(partial_hi) + tail
    return S_lo, S_hi, tau


def poly_power(N, law=(P0, P1, P2)):
    """Exact integer coefficients of (p0 + p1 x + p2 x^2)^N, direct."""
    A = [1]
    for _ in range(N):
        B = [0] * (len(A) + 2)
        for i, a in enumerate(A):
            B[i] += a * law[0]
            B[i + 1] += a * law[1]
            B[i + 2] += a * law[2]
        A = B
    return A


def direct_kernel_interval(N, j, jp, law=(P0, P1, P2)):
    """Exact rational floor/ceil interval for T_{j,j'} = sum c_{k-j}c_{k-j'}/c_k / D."""
    A = poly_power(N, law)
    D = sum(A)
    M = len(A) - 1
    if max(j, jp) > M:
        return F(0), F(0)
    lo = hi = 0
    for k in range(max(j, jp), M + 1):
        q, r = divmod(A[k - j] * A[k - jp], A[k])
        lo += q
        hi += q + (1 if r else 0)
    return F(lo, D), F(hi, D)


def block_B():
    for N in range(1, 9):
        S_lo, S_hi, tau_hi = kernel_diagonals(N)
        A = poly_power(N)
        D = sum(A)
        M = len(A) - 1
        for j in range(1, JMAX + 1):
            dlo, dhi = direct_kernel_interval(N, j, j)
            # both intervals are rigorous, so they must intersect (the exact
            # interval is far wider than the streamed one; containment is not
            # expected)
            check(frac(S_lo[j]) <= dhi and dlo <= frac(S_hi[j]),
                  "streamed and exact diagonal intervals intersect N=%d j=%d" % (N, j))
        for j in range(JMAX + 1):
            exact_tau = sum(F(A[M - l], D) for l in range(min(j, M + 1)))
            check(tau_hi[j] >= exact_tau, "tau_%d upper N=%d" % (j, N))


# ---------------------------------------------------------------------------
# [C] the certified sweep
# ---------------------------------------------------------------------------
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


def exact_pair_interval(A, j, jp):
    """Exact floor/ceil interval of T_{j,j'} = sum A_{k-j}A_{k-j'}/A_k / D."""
    D = sum(A)
    M = len(A) - 1
    if max(j, jp) > M:
        return F(0), F(0)
    lo = hi = 0
    for k in range(max(j, jp), M + 1):
        q, r = divmod(A[k - j] * A[k - jp], A[k])
        lo += q
        hi += q + (1 if r else 0)
    return F(lo, D), F(hi, D)


NEXACT = 40


def exact_block():
    """3 <= N <= NEXACT: every pair exactly, both laws; returns the exact suprema."""
    sup = {name: [F(0)] * (JMAX + 1) for name in ("gA_4", "gT_4")}
    for name, law in (("gA_4", (P0, P1, P2)), ("gT_4", G_T)):
        for N in range(3, NEXACT + 1):
            A = exact_coefficients(N, law)
            M = len(A) - 1
            D = sum(A)
            tau = [F(sum(A[M - l] for l in range(min(j, M + 1))), D) for j in range(JMAX + 1)]
            for j in range(JMAX + 1):
                for jp in range(j, JMAX + 1):
                    lo, hi = exact_pair_interval(A, j, jp)
                    check(lo - 1 >= -F(B[j] * B[jp], N),
                          "exact pair lower %s N=%d (%d,%d)" % (name, N, j, jp))
                    check(hi - 1 <= F(B[j] * B[jp], N),
                          "exact pair upper %s N=%d (%d,%d)" % (name, N, j, jp))
                    if j == jp:
                        sup[name][j] = max(sup[name][j], N * (hi - 1))
            for j in range(JMAX + 1):
                check(tau[j] <= F(B[j], N), "exact tau %s N=%d j=%d" % (name, N, j))
            # the Cauchy-Schwarz variance reduction also on the exact interval
            S = [exact_pair_interval(A, j, j)[1] for j in range(JMAX + 1)]
            for j in range(1, JMAX + 1):
                varj = S[j] - (1 - tau[j]) ** 2
                for jp in range(j, JMAX + 1):
                    varjp = S[jp] - (1 - tau[jp]) ** 2
                    if varj >= 0 and varjp >= 0:
                        check(varj * varjp * N * N <= F(B[j] * B[jp]) ** 2,
                              "exact variance reduction N=%d (%d,%d)" % (N, j, jp))
    return sup


def certify(N, law, sup):
    """One N > NEXACT: certified intervals; checks (MI) for all pairs."""
    S_lo, S_hi, tau_hi = kernel_diagonals(N, law)
    S = S_hi
    tau = [min(t, F(1)) for t in tau_hi]
    for j in range(1, JMAX + 1):
        check(S[j] - 1 <= F(B[j] * B[j], N), "diagonal upper N=%d j=%d" % (N, j))
        check(tau[j] + tau[j] <= F(B[j] * B[j], N), "diagonal lower N=%d j=%d" % (N, j))
        sup[j] = max(sup[j], N * (S[j] - 1))
    for j in range(1, JMAX + 1):
        varj = S[j] - (1 - tau[j]) ** 2
        check(varj >= 0, "variance nonnegative N=%d j=%d" % (N, j))
        for jp in range(j, JMAX + 1):
            varjp = S[jp] - (1 - tau[jp]) ** 2
            check(varj * varjp * N * N <= F(B[j] * B[jp]) ** 2,
                  "pair upper N=%d (%d,%d)" % (N, j, jp))
            check(tau[j] + tau[jp] <= F(B[j] * B[jp], N),
                  "pair lower N=%d (%d,%d)" % (N, j, jp))


def block_C():
    t0 = time.time()
    sup = exact_block()
    exact_time = time.time() - t0
    gA = sup["gA_4"]
    for j in range(1, JMAX + 1):
        check(gA[j] <= F(B[j]) ** 2, "b_%d covers the exact supremum" % j)
        check(F(B[j] - 1) ** 2 < gA[j], "b_%d is the ceiling" % j)
        check(sup["gT_4"][j] <= gA[j], "gT_4 supremum <= gA_4 at j=%d" % j)
    check(F(2246, 100) < sup["gT_4"][1] < F(2247, 100),
          "gT_4 supremum N(S_1-1) = 22.46... at j=1")
    check(gA[1] <= B1SQ and B1SQ - gA[1] < F(1, 1000),
          "b_1^2 display covers the exact supremum")
    check(F(1201323686, 10 ** 6) < gA[1] < F(1201323687, 10 ** 6),
          "exact supremum N(S_1-1) at N=3 in (1201.323686, 1201.323687)")
    check(gA[1] > F(1201), "b_1^2 supremum > 1201")
    check(B == [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
                1960195539707, 334804958323590, 8068046294131618], "displayed b_j")
    t1 = time.time()
    supA = [F(0)] * (JMAX + 1)
    for N in range(NEXACT + 1, RANGE_MAX + 1):
        certify(N, (P0, P1, P2), supA)
        certify(N, G_T, supA)
    for N in LADDER:
        certify(N, (P0, P1, P2), supA)
        certify(N, G_T, supA)
    for j in range(1, JMAX + 1):
        check(supA[j] <= F(B[j]) ** 2, "ladder supremum <= b_%d^2" % j)
    print("exact all-pairs on [3,%d] (%.1f s); certified sweep on [%d,%d] and the ladder %s, "
          "both bulk laws (%.1f s)" % (NEXACT, exact_time, NEXACT + 1, RANGE_MAX,
                                      list(LADDER), time.time() - t1))


# ---------------------------------------------------------------------------
# [D] the second-order Edgeworth constants and the obstruction
# ---------------------------------------------------------------------------
def exp_upper(x, terms=80):
    """Rational upper bound of e^x for rational x."""
    if x < 0:
        return 1 / exp_lower(-x)
    if x > 1:
        m = int(x) + 1
        return exp_upper(x / m) ** m
    tot, term = F(0), F(1)
    for i in range(terms):
        tot += term
        term = term * x / (i + 1)
    return tot + 2 * term


def exp_lower(x, terms=80):
    if x > 1:
        m = int(x) + 1
        return exp_lower(x / m) ** m
    tot, term = F(0), F(1)
    for i in range(terms):
        tot += term
        term = term * x / (i + 1)
    return tot


LOG2_UP = F(694, 1000)          # log 2 < 0.694


def exp_neg_upper(a):
    """Rational upper bound of e^{-a} for a >= 0, cheap for large a.

    e^{-a} <= 2^{-floor(a)} since e > 2; the exponent is capped at 500
    (2^-500 < 10^-150), which is far below every bound it is used against.
    For a < 1 the alternating series gives e^{-a} <= 1 - a + a^2/2.
    """
    if a < 1:
        return 1 - a + a * a / 2
    n = min(int(a), 500)
    return F(1, 2 ** n)


def log_upper(z):
    """Rational upper bound of log z for rational z >= 1."""
    if z < 1:
        raise ValueError("log_upper needs z >= 1")
    if z <= 2:
        return z - 1
    if z <= 4:
        return LOG2_UP + (z - 2) / 2
    if z <= 8:
        return 2 * LOG2_UP + (z - 4) / 4
    return 3 * LOG2_UP + (z - 8) / 8


_PSI8 = {}


def cramer_rate_lower(u, law=(P0, P1, P2)):
    """Rational lower bound of I(u) = sup_s (s u - log psi(s)), using s = 8.

    psi_hi(8) is an exact rational upper bound of psi(8); log psi <= log_upper.
    """
    key = law
    if key not in _PSI8:
        p0, p1, p2 = law
        e8 = exp_upper(F(8))
        _PSI8[key] = (F(p0) + F(p1) * e8 + F(p2) * e8 * e8) / DEN
    return 8 * u - log_upper(_PSI8[key])


def sqrt_upper(q):
    """Rational upper bound of sqrt(q), q >= 0."""
    scale = 10 ** 9
    n = q.numerator * scale * scale
    r = math.isqrt(n // q.denominator) + 1
    return F(r, scale)


def block_D():
    kap = cumulants(5)
    check(kap[5] == KAPPA5, "kappa_5 pinned")
    # q_3, q_4 coefficients
    c3 = KAPPA3 / (6 * KAPPA2 * sqrt_upper(KAPPA2))
    q4a = KAPPA4 / (24 * KAPPA2 ** 2)
    q4b = KAPPA3 ** 2 / (72 * KAPPA2 ** 3)
    check(F(5) < c3 < F(6), "c_3 in (5,6)")
    check(F(49) < q4a < F(50), "q_4 H_4 coefficient in (49,50)")
    check(F(16) < q4b < F(17), "q_4 H_6 coefficient in (16,17)")
    # C_rem (repaired: the Cauchy bound, no (nmax+1)!)
    C_rem = F(1589, 1000) * F(1, 3 ** 6) * F(3, 2)
    check(C_rem < F(4, 1000), "C_rem < 4*10^-3")
    # the central floor at K: |kappa_5| M_5(K)/5! N^{-3/2} with
    # M_5(K) >= (K/sigma)^5 (the tilt shift), so it grows like K^5 N^{-3/2}
    margin = F(1225) - 1 / KAPPA2          # 24.22 available over 1/V
    check(F(1201) * KAPPA2 > 1, "kappa_2 > 1/1201")
    for K in (1, 2, 3, 4):
        floor5 = KAPPA5 * (F(K) / sqrt_upper(KAPPA2)) ** 5 / 120
        check(floor5 == KAPPA5 * F(K ** 5) / (120 * sqrt_upper(KAPPA2) ** 5),
              "the n=5 floor at K=%d" % K)
        # floor5 / N^{3/2} > margin / N  <=>  floor5^2 N > margin^2
        check(floor5 ** 2 * F(10 ** 4) > margin ** 2,
              "the K=%d central floor alone blocks N=10^4" % K)
    check(KAPPA5 * (F(4) / sqrt_upper(KAPPA2)) ** 5 / 120 > F(3 * 10 ** 5),
          "the K=4 floor coefficient > 3*10^5")
    # ... and N < N_central is blocked by the K=4 floor alone
    floor4 = KAPPA5 * (F(4) / sqrt_upper(KAPPA2)) ** 5 / 120
    N_central = (floor4 / margin) ** 2
    check(N_central > F(10 ** 8), "the K=4 floor blocks N < 10^8")
    floor1 = KAPPA5 * (F(1) / sqrt_upper(KAPPA2)) ** 5 / 120
    check(F(343) < floor1 < F(344), "the K=1 floor coefficient is 343.6")
    check(floor4 == floor1 * F(4 ** 5), "the K=4 floor is 4^5 times the K=1 floor")
    # the balance with the crude Cramer tail R_1(M)(M+1)e^{-NI}: for these N
    # no K in 1..20 closes (central + tail bound stays above the margin).
    # central = floor_5(K) N^{-3/2}; compare exactly without Fraction powers.
    for N in (10 ** 4, 10 ** 6, 10 ** 8):
        for K in range(1, 21):
            floor5 = KAPPA5 * (F(K) / sqrt_upper(KAPPA2)) ** 5 / 120
            u = F(1, 1200) + F(K) / sqrt_upper(N * KAPPA2)
            rate = max(F(0), cramer_rate_lower(u))
            tail = F(10798 * N) ** 2 * exp_neg_upper(N * rate)
            rest = margin - tail * N          # need floor5 N^{-3/2} > rest/N
            check(rest <= 0 or floor5 ** 2 * N > rest ** 2,
                  "no K=%d closes at N=%d" % (K, N))
    # N_main for both b_1 choices, and its monotonicity in b_1
    margin35 = F(35) ** 2 - 1 / KAPPA2
    N_main35 = 1 / (2 * margin35 * KAPPA2 ** 2)
    check(F(29763) < N_main35 < F(29764), "N_main = 29763.96 with b_1 = 35")
    marginS = B1SQ - 1 / KAPPA2
    N_mainS = 1 / (2 * marginS * KAPPA2 ** 2)
    check(F(1321801) < N_mainS < F(1321802), "N_main = 1321801.87 with b_1^2 = 1201.3237")
    check(N_main35 < N_mainS, "N_main increases when b_1 is sharpened")
    # the boundary instances of Proposition 7.3
    N = 1321000
    V = N * KAPPA2
    check(F(1) / V + F(1, 2) / V ** 2 > B1SQ / N, "main term exceeds at N=1321000")
    N = 1322000
    V = N * KAPPA2
    check(F(1) / V + F(1, 2) / V ** 2 < B1SQ / N, "main term fits at N=1322000")
    # the true N^2 coefficient at N = 1000, from the certified interval
    N = 1000
    S_lo, S_hi, _ = kernel_diagonals(N)
    inv = 1 / (N * KAPPA2)
    check(F(121, 100) < N * N * (S_lo[1] - 1 - inv), "N^2 coefficient > 1.21")
    check(N * N * (S_hi[1] - 1 - inv) < F(122, 100), "N^2 coefficient < 1.22")


# ---------------------------------------------------------------------------
# [E] Theorem 7.5, repaired and retired
# ---------------------------------------------------------------------------
def fisher_d(P):
    return sum((P[k] - P[k - 1]) ** 2 / P[k] for k in range(1, len(P)) if P[k] > 0)


def convolve(P, Q):
    R = [F(0)] * (len(P) + len(Q) - 1)
    for i, p in enumerate(P):
        for j, q in enumerate(Q):
            R[i + j] += p * q
    return R


def block_E():
    half = [F(1, 2), F(1, 2)]
    check(fisher_d(half) == 0, "I_d((1/2,1/2)) = 0")
    check(fisher_d(convolve(half, half)) == F(3, 8), "I_d((1/2,1/2)^2) = 3/8")
    check(convolve(half, half) == [F(1, 4), F(1, 2), F(1, 4)], "the convolution")
    # the boundary gap: support {0..M}, b_y = P_{w-y} = 0 while a_y != 0
    P = [F(1, 3), F(1, 3), F(1, 3)]
    M = len(P) - 1
    w, y = M + 1, 0

    def P_at(i):
        return P[i] if 0 <= i < len(P) else F(0)

    check(P_at(w - y) == 0 and P_at(w - y) - P_at(w - y - 1) == -P[M] != 0,
          "support boundary")
    # the identity with the last atom
    for N in (1, 2, 3, 5, 8, 12):
        A = [F(a, DEN ** N) for a in poly_power(N)]
        S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, len(A)))
        check(S1 - 1 == fisher_d(A) + A[0] - 2 * A[-1], "Fisher identity N=%d" % N)
    gA = [F(P0, DEN), F(P1, DEN), F(P2, DEN)]
    check(fisher_d(gA) + gA[0] + 1 == F(168940818849589, 139942080000),
          "1 + I_d + p_0 = 1207.219578625...")
    check(sum(gA[k - 1] ** 2 / gA[k] for k in range(1, 3)) == F(168940818827993, 139942080000),
          "S_1(gA_4) = 1207.219578471...")
    check(F(168940818849589, 139942080000) - F(168940818827993, 139942080000) == 2 * gA[2],
          "the two constants differ by exactly 2 p_2")
    Sg = F(168940818827993, 139942080000)
    prev = Sg
    for N in range(2, 41):
        A = [F(a, DEN ** N) for a in poly_power(N)]
        S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, len(A)))
        check(S1 <= prev, "S_1(gA_4^N) decreases at N=%d" % N)
        prev = S1


# ---------------------------------------------------------------------------
# [F] the note text
# ---------------------------------------------------------------------------
NOTE = Path(__file__).resolve().parent / "x10-o4-law8-506.md"


def block_F():
    text = " ".join(NOTE.read_text(encoding="utf-8").split())
    for needle in (
        "O4 stays **OPEN**",
        "`(Info-Upper)` stays a **conjecture**",
        "Theorem 7.5 is **retired**",
        "no (nmax+1)!",
        "1321801",
        "1200.778282",
        "Ledger",
    ):
        check(needle in text, "note contains %r" % needle)


def run():
    t0 = time.time()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print("OK: %d exact checks passed in %.1f s" % (CHECKS[0], time.time() - t0))


# ---------------------------------------------------------------------------
# mutation self-test (statement-level mutations of the verifier and the note)
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("chain law p1", "P0, P1, P2 = 12949201, 10798, 1",
     "P0, P1, P2 = 12949201, 10799, 1"),
    ("kappa2 pin", "check(kap[2] == KAPPA2,", "check(kap[2] == F(1, 1200),"),
    ("b1 display", "B1SQ = F(1201323700, 10 ** 6)", "B1SQ = F(1201324000, 10 ** 6)"),
    ("b1 tightness", "check(gA[1] <= B1SQ and B1SQ - gA[1] < F(1, 1000),",
     "check(gA[1] <= B1SQ and B1SQ - gA[1] < F(1, 10 ** 30),"),
    ("N_main monotonicity", "check(N_main35 < N_mainS,",
     "check(N_main35 > N_mainS,"),
    ("Fisher counterexample", "check(fisher_d(convolve(half, half)) == F(3, 8),",
     "check(fisher_d(convolve(half, half)) == F(1, 4),"),
    ("Fisher identity sign", "check(S1 - 1 == fisher_d(A) + A[0] - 2 * A[-1],",
     "check(S1 - 1 == fisher_d(A) + A[0] + 2 * A[-1],"),
    ("pair upper tolerance",
     'check(varj * varjp * N * N <= F(B[j] * B[jp]) ** 2,\n                  "pair upper',
     'check(varj * varjp * N * N <= F(B[j] * B[jp]) ** 2 / 1000,\n                  "pair upper'),
    ("exact range", "NEXACT = 40", "NEXACT = 3"),
    ("Cramer rate sign", "return 8 * u - log_upper(_PSI8[key])",
     "return log_upper(_PSI8[key]) - 8 * u"),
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
            target.write_text(code.replace(old, new) + src[len(code):], encoding="utf-8")
            shutil.copy(here.parent / NOTE.name, Path(td) / NOTE.name)
            env = dict(os.environ)
            env.pop("PYTHONPATH", None)
            proc = subprocess.run([sys.executable, str(target), "--quick"],
                                  capture_output=True, text=True, env=env, cwd=str(td))
            if proc.returncode != 0:
                caught += 1
                last = (proc.stderr.strip().splitlines() or [""])[-1]
                print("caught   %-24s %s" % (name, last))
            else:
                print("SURVIVED %s" % name)
    print("%d of %d mutations caught" % (caught, len(MUTATIONS)))
    if caught != len(MUTATIONS):
        raise SystemExit(1)


if __name__ == "__main__":
    if "--mutations" in sys.argv:
        mutations()
    elif "--far" in sys.argv:
        N = int(sys.argv[sys.argv.index("--far") + 1])
        for name, law in (("gA_4", (P0, P1, P2)), ("gT_4", G_T)):
            t = time.time()
            sup = [F(0)] * (JMAX + 1)
            certify(N, law, sup)
            print("N=%d %s: (MI) certified for every pair, %.1f s" % (N, name, time.time() - t))
            print("  N(S_1-1) = %.9f  N(S_2-1) = %.6f" % (float(N * (sup[1])), float(N * (sup[2]))))
    else:
        run()
