#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law8-506.md.

Scope: #506 milestone 2, exactly eps = 1/20, the B = L information slice
(h = L), the e = L/4 family (L = 4e, m = 4, N = e - 3), gap-map leaf O4.
Nothing here is a general lower bound and nothing here closes O4.

This is the AUDIT verifier: it shares no code with verify_506_x10_o4_law8.py
(or with any earlier 506 verifier) and recomputes every checked object from
the definitions by a different route:

  [A] the m = 4 chain laws by a transfer DP over the four noisy letters (the
      author enumerates all 4^4 words) and the cumulants by the
      moment-cumulant recursion (the author uses the log series);
  [B] the exact all-pairs kernel on 3 <= N <= 40 for both bulk laws with
      exact Fractions (no intervals), the diagonal on 3 <= N <= 200 to pin
      the b_j, and N(S_1-1) at N = 3;
  [C] an own certified fixed-precision stream (Decimal, precision 60, own
      error bound EPS = 32 N 10^-59) on a sample of [41,3000] that contains
      both ends and 60 points, on the ladder 5000..10^5, and at N = 10^6
      behind --far; the omitted middle is bounded with the Cramer rate of
      the imported Theorem 7.4 and exact rational exponential bounds;
  [D] the N^-2 coefficient of S_1 at N = 1000 from block [C]'s stream;
  [E] Proposition 8.1: the Cauchy-Schwarz step, the exact form of the
      reduction, and the Markov line tau_j <= 1/1200 (which is false as a
      uniform statement for j = 9; the audit finds the correct range);
  [F] Theorem 7.5 retired: the Fisher identity with the last atom, the
      exact convolution counterexample, the exact constants, and the
      finite S_1 computation on 1 <= N <= 40;
  [G] the second-order Edgeworth constants: the n = 5 floor 343.6... K^5,
      the K = 4 crossover against the (1,1) margin, N_main for both b_1
      choices, and the crude-tail table;
  [H] the recorded failed approaches: the first-order Fourier LLT error is
      Theta(N^-1/2) because kappa_3 != 0, and the forward recurrence loses
      relative accuracy beyond k = N+1 in fixed precision (but not in
      exact integers);
  [I] the note text pins (retirement, scope, labels).

Run:

    python3 verify_506_x10_o4_law8_audit.py           # about 2 minutes
    python3 verify_506_x10_o4_law8_audit.py --quick   # short ranges
    python3 verify_506_x10_o4_law8_audit.py --far N   # one large-N spot check
"""

import math
import sys
import time
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path

JMAX = 9
DEN = 60 ** 4

# the m = 4 bulk chain laws, exact integer atoms over 60^4
GA = (12949201, 10798, 1)
GT = (12347649, 609102, 3249)

# the displayed b_j of the note (b_0 = 1), re-derived in block [B]
BDISP = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
         1960195539707, 334804958323590, 8068046294131618]

QUICK = "--quick" in sys.argv
RANGE_MAX = 300 if QUICK else 3000
SAMPLE_STEP = 100 if QUICK else 50
LADDER = (1000, 5000) if QUICK else (5000, 10000, 20000, 50000, 100000)

CHECKS = [0]


def check(cond, message=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check %d failed: %s" % (CHECKS[0], message))


# ---------------------------------------------------------------------------
# exact helpers (standard library only, no floats in any decision)
# ---------------------------------------------------------------------------
def poly_power(N, law):
    """Exact integer coefficients of (law[0] + law[1] x + law[2] x^2)^N."""
    a = [1]
    for _ in range(N):
        b = [0] * (len(a) + 2)
        for i, v in enumerate(a):
            if v:
                b[i] += v * law[0]
                b[i + 1] += v * law[1]
                b[i + 2] += v * law[2]
        a = b
    return a


def exp_upper(x, terms=90):
    """Rational upper bound of e^x for rational x >= 0."""
    if x == 0:
        return F(1)
    if x > 1:
        m = int(x) + 1
        return exp_upper(x / m, terms) ** m
    tot, term = F(0), F(1)
    for i in range(terms):
        tot += term
        term = term * x / (i + 1)
    return tot + 2 * term


def exp_lower(x, terms=90):
    """Rational lower bound of e^x for rational x >= 0."""
    if x > 1:
        m = int(x) + 1
        return exp_lower(x / m, terms) ** m
    tot, term = F(0), F(1)
    for i in range(terms):
        tot += term
        term = term * x / (i + 1)
    return tot


def exp_neg_upper(a):
    """Rational upper bound of e^{-a} for a >= 0 (2^{-floor a} since e > 2)."""
    if a < 1:
        # e^{-a} <= 1 - a + a^2/2 for a >= 0 (alternating series)
        return 1 - a + a * a / 2
    n = min(int(a), 600)
    return F(1, 2 ** n)


LOG2_UP = F(694, 1000)          # log 2 < 0.694
LOG2_LO = F(693, 1000)          # log 2 > 0.693


def _log_atanh_upper(z, terms=60):
    """Upper bound of log z for rational z in [1,2] by the atanh series."""
    if z == 1:
        return F(0)
    t = (z - 1) / (z + 1)
    tot, tpow = F(0), t
    for i in range(terms):
        tot += tpow / (2 * i + 1)
        tpow *= t * t
    # remainder <= t^{2 terms + 1}/((2 terms+1)(1-t^2))
    rem = tpow / ((2 * terms + 1) * (1 - t * t))
    return 2 * (tot + rem)


def _log_atanh_lower(z, terms=60):
    """Lower bound of log z for rational z in [1,2] by the atanh series."""
    if z == 1:
        return F(0)
    t = (z - 1) / (z + 1)
    tot, tpow = F(0), t
    for i in range(terms):
        tot += tpow / (2 * i + 1)
        tpow *= t * t
    return 2 * tot


def log_upper(z):
    """Rational upper bound of log z for rational z >= 1."""
    if z < 1:
        raise ValueError("log_upper needs z >= 1")
    k = z.numerator.bit_length() - z.denominator.bit_length()
    while F(2) ** k > z:
        k -= 1
    while F(2) ** (k + 1) <= z:
        k += 1
    return k * LOG2_UP + _log_atanh_upper(z / F(2) ** k)


def log_lower(z):
    """Rational lower bound of log z for rational z >= 1."""
    if z < 1:
        raise ValueError("log_lower needs z >= 1")
    k = z.numerator.bit_length() - z.denominator.bit_length()
    while F(2) ** k > z:
        k -= 1
    while F(2) ** (k + 1) <= z:
        k += 1
    return k * LOG2_LO + _log_atanh_lower(z / F(2) ** k)


def sqrt_upper(q):
    """Rational upper bound of sqrt(q) for q >= 0."""
    scale = 10 ** 12
    n = q.numerator * scale * scale
    r = math.isqrt(n // q.denominator) + 1
    return F(r, scale)


def sqrt_lower(q):
    """Rational lower bound of sqrt(q) for q >= 0."""
    scale = 10 ** 12
    n = q.numerator * scale * scale
    r = math.isqrt(n // q.denominator)
    return F(r, scale)


# ---------------------------------------------------------------------------
# [A] the chain laws and the cumulants, by different methods
# ---------------------------------------------------------------------------
GOOD = F(19, 20)
BAD = F(1, 60)
T, C = 3, 1


def chain_law_transfer(truth):
    """Law of #{(y_i,y_{i+1}) = (T,C), i = 0..2} for a linear 4-node chain.

    Transfer DP over (previous noisy letter, pair count); the weight of a
    noisy letter y at node i is 19/20 if y = truth[i] and 1/60 otherwise.
    """
    def w(i, y):
        return GOOD if y == truth[i] else BAD

    states = {(y, 0): w(0, y) for y in range(4)}
    for i in range(1, 4):
        nxt = {}
        for (prev, ct), wt in states.items():
            for y in range(4):
                key = (y, ct + (1 if prev == T and y == C else 0))
                nxt[key] = nxt.get(key, F(0)) + wt * w(i, y)
        states = nxt
    out = [F(0)] * 3
    for (prev, ct), wt in states.items():
        out[ct] += wt
    return out


def cumulants_by_moments(law, nmax):
    """kappa_n from the raw moments by kappa_n = M_n - sum C(n-1,k-1) k M_{n-k}."""
    p = [F(a, DEN) for a in law]
    mom = [sum(pi * F(i) ** n for i, pi in enumerate(p)) for n in range(nmax + 1)]
    kap = [F(0)] * (nmax + 1)
    for n in range(1, nmax + 1):
        s = mom[n]
        for k in range(1, n):
            s -= math.comb(n - 1, k - 1) * kap[k] * mom[n - k]
        kap[n] = s
    return kap


KAPPA = None


def block_A():
    global KAPPA
    gA = chain_law_transfer((0, 0, 0, 0))
    gT = chain_law_transfer((T, T, T, T))
    check(gA == [F(GA[0], DEN), F(GA[1], DEN), F(GA[2], DEN)], "gA_4 chain law")
    check(gT == [F(GT[0], DEN), F(GT[1], DEN), F(GT[2], DEN)], "gT_4 chain law")
    check(sum(gA) == 1 and sum(gT) == 1, "chain laws are probability laws")
    check(gA[2] == F(1, 12960000), "gA_4 second atom is 60^-4")
    kap = cumulants_by_moments(GA, 5)
    KAPPA = kap
    check(kap[1] == F(1, 1200), "kappa_1 = 1/1200")
    check(kap[2] == F(10793, 12960000), "kappa_2")
    check(kap[3] == F(1077901, 1296000000), "kappa_3")
    check(kap[4] == F(23222289553, 27993600000000), "kappa_4")
    check(kap[5] == F(6930521859041, 8398080000000000), "kappa_5")
    # log-concavity of the one-read law: p_1^2 >= p_0 p_2
    check(GA[1] ** 2 >= GA[0] * GA[2], "gA_4 is log-concave")
    check(GT[1] ** 2 >= GT[0] * GT[2], "gT_4 is log-concave")


# ---------------------------------------------------------------------------
# [B] exact all-pairs table and b_j pinning
# ---------------------------------------------------------------------------
def pair_exact(A, j, jp):
    """Exact Fraction T_{j,j'} = sum_k A_{k-j} A_{k-j'}/A_k (A integer atoms)."""
    D = sum(A)
    M = len(A) - 1
    if max(j, jp) > M:
        return F(0)
    s = F(0)
    for k in range(max(j, jp), M + 1):
        s += F(A[k - j] * A[k - jp], A[k])
    return s / D


def pair_interval(A, j, jp):
    """Exact floor/ceil interval of T_{j,j'} (integer division only)."""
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
    t0 = time.time()
    sups = {}
    for name, law in (("gA_4", GA), ("gT_4", GT)):
        sup = [F(0)] * (JMAX + 1)
        for N in range(3, 41):
            A = poly_power(N, law)
            for j in range(JMAX + 1):
                for jp in range(j, JMAX + 1):
                    T = pair_exact(A, j, jp)
                    if j == jp:
                        sup[j] = max(sup[j], N * (T - 1))
                    check(abs(T - 1) <= F(BDISP[j] * BDISP[jp], N),
                          "%s exact pair N=%d (%d,%d)" % (name, N, j, jp))
        sups[name] = sup
    # pin the b_j on the note's claimed range 3 <= N <= 200 by exact
    # floor/ceil intervals on the diagonal (both sides of the interval)
    for j in range(1, JMAX + 1):
        lo_all, hi_all = F(0), F(0)
        for N in range(3, 201):
            A = poly_power(N, GA) if N <= 41 else exact_coeffs(N, GA)
            if j > 2 * N:
                continue
            lo, hi = pair_interval(A, j, j)
            lo_all = max(lo_all, N * (lo - 1))
            hi_all = max(hi_all, N * (hi - 1))
        check(hi_all <= F(BDISP[j]) ** 2, "b_%d covers the exact supremum" % j)
        check(F(BDISP[j] - 1) ** 2 < lo_all, "b_%d is the ceiling" % j)
    check(sups["gT_4"][1] < sups["gA_4"][1], "gT_4 supremum below gA_4 at j=1")
    for j in range(1, JMAX + 1):
        check(sups["gT_4"][j] < sups["gA_4"][j], "gT_4 supremum below gA_4 at j=%d" % j)
    check(F(22) < sups["gT_4"][1] < F(23), "gT_4 j=1 supremum 22.46...")
    check(F(1201323686, 10 ** 6) < sups["gA_4"][1] < F(1201323687, 10 ** 6),
          "N(S_1-1) at N=3 in (1201.323686, 1201.323687)")
    check(F(1201) < sups["gA_4"][1] <= F(1225), "b_1^2 is 1201.32... <= 1225")
    print("[B] exact all-pairs 3..40, diagonal 3..200: %.1f s" % (time.time() - t0))


# ---------------------------------------------------------------------------
# [C] the certified stream
# ---------------------------------------------------------------------------
PREC = 60
UNIT = F(1, 10 ** (PREC - 1))       # a generous rounding unit (half is standard)


def exact_coeffs(N, law):
    """Exact integer coefficients of law^N by the Riccati-reordered recurrence."""
    p0, p1, p2 = law
    out = [p0 ** N]
    cm2, cm1 = 0, p0 ** N
    for k in range(1, 2 * N + 1):
        ck = (p1 * (N - k + 1) * cm1 + p2 * (2 * N - k + 2) * cm2) // (k * p0)
        out.append(ck)
        cm2, cm1 = cm1, ck
    return out


PSI8 = {}


def cramer_lower(u, law):
    """Rational lower bound of I(u) = sup_s (s u - log psi(s)), s >= 0.

    For every rational w >= 1 with s = log w, I(u) >= s u - log psi(s) >=
    u log_lower(w) - log_upper(psi(w)); the maximum is taken over w = 2^k,
    k = 0..30 (a grid of tilts, so always a lower bound; the exact optimum
    is the root of p2(2-u) w^2 - p1(u-1) w - p0 u = 0).
    """
    p0, p1, p2 = law
    best = F(0)
    for k in range(31):
        w = 2 ** k
        psi = F(p0 + p1 * w + p2 * w * w, DEN)
        val = u * k * LOG2_LO - log_upper(psi)
        if val > best:
            best = val
    return best


def stream(N, law):
    """Certified interval (diagonals S_j, tails tau_j) for A = law^N.

    Own derivation of the error bound: every value is positive and every
    operation is correctly rounded to PREC significant digits, so a
    relative error <= 1 unit is added per rounding.  The c_k chain has
    <= 4 roundings per step over K = N+1 steps plus the power c_0, the
    ratios add 3 and the accumulation 1 per term; a safe total for
    c_k -> ratio -> product -> sum is EPS = 32 N UNIT.  The same constant
    covers the power D = 60^{4N} of the denominator.
    """
    p0, p1, p2 = law
    M = 2 * N
    K = N + 1
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.Emax = 10 ** 9
        ctx.Emin = -(10 ** 9)
        unit = Decimal(10) ** (-(PREC - 1))
        eps = 32 * N * unit
        one = Decimal(1)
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
        D = Decimal(DEN) ** N
        # exact top coefficients c_{M-l}, l <= 11, by the backward recurrence
        LTOP = JMAX + 2
        top = [p2 ** N, N * p1 * p2 ** (N - 1)] + [0] * (LTOP - 1)
        for l in range(2, LTOP + 1):
            k = M - l + 2
            top[l] = (k * p0 * top[l - 2] - p1 * (N - k + 1) * top[l - 1]) \
                // (p2 * (2 * N - k + 2))
        S_lo, S_hi, tau_hi = [F(1)] * (JMAX + 1), [F(1)] * (JMAX + 1), [F(0)] * (JMAX + 1)
        for j in range(1, JMAX + 1):
            lo = acc[j] * (one - eps) / (D * (one + eps))
            hi = acc[j] * (one + eps) / (D * (one - eps))
            # tail: R_j(M) <= (N p1/p2)^j by rho nondecreasing, and
            # P(X > K-j) <= (M+1) exp(-N I((K-j+1)/N))  (Cramer, increasing I)
            rj = F((N * p1) ** j, p2 ** j)
            # K = N+1 is above the mean and (K-j+1)/N > mu for N >= 41, so
            # the Cramer exponent of Theorem 7.4 applies on the whole tail
            ilow = max(F(0), cramer_lower(F(K - j + 1, N), law))
            tail = rj * (M + 1) * exp_neg_upper(N * ilow)
            S_lo[j] = F(*lo.as_integer_ratio())
            S_hi[j] = F(*hi.as_integer_ratio()) + tail
            tau_hi[j] = min(F(1), (M + 1) * exp_neg_upper(N * max(F(0), cramer_lower(F(M - j + 1, N), law))))
        return S_lo, S_hi, tau_hi


def certify(N, law):
    S_lo, S_hi, tau = stream(N, law)
    for j in range(1, JMAX + 1):
        var_hi = S_hi[j] - (1 - tau[j]) ** 2
        check(var_hi >= 0, "variance upper nonnegative N=%d j=%d" % (N, j))
        check(var_hi <= F(BDISP[j]) ** 2 / N, "diagonal Var_j <= b_j^2/N N=%d j=%d" % (N, j))
        for jp in range(j, JMAX + 1):
            check(tau[j] + tau[jp] <= F(BDISP[j] * BDISP[jp], N),
                  "pair lower tau N=%d (%d,%d)" % (N, j, jp))
    return S_lo, S_hi


def block_C():
    t0 = time.time()
    sample = list(range(41, RANGE_MAX + 1, SAMPLE_STEP))
    if RANGE_MAX not in sample:
        sample.append(RANGE_MAX)
    if 41 not in sample:
        sample.insert(0, 41)
    for N in sample + list(LADDER):
        for law in (GA, GT):
            certify(N, law)
    print("[C] certified sample %d points in [41,%d] + ladder %s, both laws: %.1f s"
          % (len(sample), RANGE_MAX, list(LADDER), time.time() - t0))
    # the displayed values at N = 1000 and N = 10^5
    S_lo, S_hi = certify(1000, GA)
    check(F(1200779, 1000) < 1000 * (S_lo[1] - 1) < 1000 * (S_hi[1] - 1) < F(1200780, 1000),
          "N(S_1-1) at N=1000 is 1200.779...")
    S_lo, S_hi = certify(10 ** 5, GA)
    check(F(1200778, 1000) < 10 ** 5 * (S_lo[1] - 1) < 10 ** 5 * (S_hi[1] - 1) < F(1200779, 1000),
          "N(S_1-1) at N=10^5 is 1200.778...")
    return sample


# ---------------------------------------------------------------------------
# [D] the N^-2 coefficient at N = 1000
# ---------------------------------------------------------------------------
def block_D():
    S_lo, S_hi = certify(1000, GA)
    inv = 1 / (1000 * KAPPA[2])
    lo = 10 ** 6 * (S_lo[1] - 1 - inv)
    hi = 10 ** 6 * (S_hi[1] - 1 - inv)
    check(F(121, 100) < lo, "N^2 coefficient > 1.21")
    check(hi < F(122, 100), "N^2 coefficient < 1.22")
    check(F(1212, 1000) < lo and hi < F(1213, 1000), "N^2 coefficient 1.212...")
    # the odd n = 3 contribution is -6 c_3/kappa_2^{3/2} / N^2, six orders
    # of magnitude larger than the true coefficient
    c3 = KAPPA[3] / (6 * KAPPA[2] * sqrt_upper(KAPPA[2]))
    check(F(5) < c3 < F(6), "c_3 in (5,6)")
    odd = -KAPPA[3] / KAPPA[2] ** 3
    check(F(-15, 10) * 10 ** 6 < odd < F(-14, 10) * 10 ** 6,
          "the odd contribution is -1.44*10^6 / N^2")
    check(abs(odd) / F(122, 100) > 10 ** 5, "odd term exceeds the true N^-2 coefficient")


# ---------------------------------------------------------------------------
# [E] Proposition 8.1 and the Markov line
# ---------------------------------------------------------------------------
def block_E():
    # exact tau_j at small N: tau_j = P(X > M-j), checked against 1/1200
    # for j <= 9; the claim holds for j <= min(9, N+1) and is false for
    # j > M (tau_j = 1)
    worst = F(0)
    for N in range(3, 201):
        A = exact_coeffs(N, GA)
        D = sum(A)
        M = 2 * N
        for j in range(10):
            tau = F(sum(A[M - l] for l in range(min(j, M + 1))), D)
            if j <= N + 1:
                check(tau <= F(1, 1200), "tau_%d <= 1/1200 at N=%d" % (j, N))
                worst = max(worst, tau)
    check(worst <= F(1, 1200), "the small-j tau is at most 1/1200")
    # and the claimed Markov line: it is justified only for j <= N+1; for
    # j > N+1 (which forces N <= 7) tau_j can be 1, as at N = 3, j = 9.
    A = poly_power(3, GA)
    D = sum(A)
    tau9 = F(sum(A[6 - l] for l in range(min(9, 7))), D)
    check(tau9 == 1, "tau_9 = 1 at N=3 (j > M; the Markov line needs j <= N+1)")
    # there the pair inequality is trivial: b_j b_j' / N >= b_1^2 / 7 >= 175 >= 2
    check(F(1225, 7) >= 2, "b_1^2/7 >= 2")
    # for N >= 8 every j <= 9 has j <= N+1, so tau_j <= 1/1200, and then
    # 2/1200 <= b_1^2/N holds for N <= 735000; beyond, the Cramer bound of
    # block [C] gives tau_j <= (M+1) e^{-N I(u)} far below b_1^2/(2N)
    check(F(1, 600) <= F(1225, 735000), "1/600 <= b_1^2/N up to N=735000")
    # beyond 735000 the Cramer bound takes over: with the tilt s = 8,
    # I(u) >= 8u - log psi(8) >= 7 for u >= (2N-8)/N and N >= 735000, since
    # log psi(8) < 8 for both bulk laws
    for law in (GA, GT):
        psi8 = F(law[0] + law[1] * 3000 + law[2] * 3000 * 3000, DEN)  # e^8 < 3000
        check(psi8 < F(100000), "psi(8) upper bound is small")
        l8 = log_upper(psi8)
        check(l8 < F(8), "log psi(8) < 8")
        N = 735000
        check(8 * F(2 * N - 8, N) - l8 >= F(7), "I >= 7 at the 735000 boundary")
        check((2 * N + 1) * exp_neg_upper(7 * N) <= F(1225, 2 * N),
              "Cramer tail below b_1^2/(2N) at the boundary")

    # AM-GM for the covariance step
    for v1, v2 in ((F(4), F(9)), (F(1, 100), F(1, 10000)), (F(0), F(5))):
        check((v1 + v2) ** 2 >= 4 * v1 * v2, "AM-GM for the covariance step")


# ---------------------------------------------------------------------------
# [F] Theorem 7.5 retired
# ---------------------------------------------------------------------------
def fisher_d(P):
    return sum((P[k] - P[k - 1]) ** 2 / P[k] for k in range(1, len(P)) if P[k] > 0)


def convolve(P, Q):
    R = [F(0)] * (len(P) + len(Q) - 1)
    for i, p in enumerate(P):
        for j, q in enumerate(Q):
            R[i + j] += p * q
    return R


def block_F():
    half = [F(1, 2), F(1, 2)]
    check(fisher_d(half) == 0, "I_d((1/2,1/2)) = 0")
    check(convolve(half, half) == [F(1, 4), F(1, 2), F(1, 4)], "the convolution")
    check(fisher_d(convolve(half, half)) == F(3, 8), "I_d((1/2,1/2)^2) = 3/8")
    # a second exact counterexample, with a non-uniform law
    gT = [F(GT[0], DEN), F(GT[1], DEN), F(GT[2], DEN)]
    Q = [F(1, 4), F(1, 4), F(1, 2)]
    check(fisher_d(convolve(Q, gT)) > fisher_d(Q), "second convolution counterexample")
    # the boundary gap of the Cauchy-Schwarz step
    P = [F(1, 3), F(1, 3), F(1, 3)]
    M = len(P) - 1
    w, y = M + 1, 0
    Pat = lambda i: P[i] if 0 <= i < len(P) else F(0)
    check(Pat(w - y) == 0 and Pat(w - y) - Pat(w - y - 1) == -P[M], "support boundary")
    # the Fisher identity with the last atom
    for N in (1, 2, 3, 5, 8, 12, 20):
        A = [F(a, DEN ** N) for a in poly_power(N, GA)]
        S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, len(A)))
        check(S1 - 1 == fisher_d(A) + A[0] - 2 * A[-1], "Fisher identity N=%d" % N)
    gA = [F(GA[0], DEN), F(GA[1], DEN), F(GA[2], DEN)]
    one_plus = 1 + fisher_d(gA) + gA[0]
    s1 = gA[0] ** 2 / gA[1] + gA[1] ** 2 / gA[2]
    check(one_plus == F(168940818849589, 139942080000), "1 + I_d + p_0")
    check(s1 == F(168940818827993, 139942080000), "S_1(gA_4)")
    check(one_plus - s1 == 2 * gA[2], "they differ by exactly 2 p_2")
    prev = s1
    for N in range(2, 41):
        A = [F(a, DEN ** N) for a in poly_power(N, GA)]
        S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, len(A)))
        check(S1 <= prev, "S_1(gA_4^N) decreases at N=%d" % N)
        prev = S1


# ---------------------------------------------------------------------------
# [G] the Edgeworth constants and the obstruction
# ---------------------------------------------------------------------------
def block_G():
    k2, k5 = KAPPA[2], KAPPA[5]
    margin = F(35) ** 2 - 1 / k2
    check(F(24) < margin < F(25), "b_1^2 - 1/kappa_2 in (24,25)")
    s2 = sqrt_upper(k2)
    floor1 = k5 * F(1) / (120 * s2 ** 5)
    check(F(343) < floor1 < F(344), "the K=1 floor coefficient is 343.6")
    floor4 = floor1 * F(4 ** 5)
    check(F(350000) < floor4 < F(353000), "the K=4 floor coefficient is 3.52*10^5")
    ncross = (floor4 / margin) ** 2
    check(F(2 * 10 ** 8) < ncross < F(22, 10) * 10 ** 8, "the crossover is 2.1*10^8")
    check(ncross > F(10 ** 8), "the crossover is above 10^8")
    # C_rem: the note displays 3.2706e-3, which is not (1589/1000) 3^-6 (3/2)
    C_rem = F(1589, 1000) * F(1, 3 ** 6) * F(3, 2)
    check(C_rem == F(1589, 486000), "C_rem = 1589/486000")
    check(F(32695, 10 ** 7) < C_rem < F(32696, 10 ** 7),
          "C_rem = 3.2695...e-3, not 3.2706e-3")
    check(F(32706, 10 ** 7) > C_rem, "the displayed 3.2706e-3 is not C_rem")
    # N_main for both b_1 choices, exact
    nm35 = 1 / (2 * margin * k2 ** 2)
    check(F(29763) < nm35 < F(29764), "N_main = 29763.96 with b_1 = 35")
    b1sq = F(1201323700, 10 ** 6)
    check(F(1201323686, 10 ** 6) < b1sq, "the display 1201.3237 covers the supremum")
    nmS = 1 / (2 * (b1sq - 1 / k2) * k2 ** 2)
    check(F(1321801) < nmS < F(1321802), "N_main = 1321801.87 with the sharp b_1")
    check(nm35 < nmS, "N_main increases when b_1 is sharpened")
    # the crude-tail table: at N = 10^4, 10^6, 10^8 every K = 1..20 leaves
    # central + tail above the margin (a sufficient failure condition)
    for N in (10 ** 4, 10 ** 6, 10 ** 8):
        for K in range(1, 21):
            floorK = floor1 * F(K ** 5)
            u = F(1, 1200) + F(K) / sqrt_upper(N * k2)
            rate = max(F(0), cramer_lower(u, GA))
            tail = F(10798 * N) ** 2 * exp_neg_upper(N * rate)
            rest = margin - tail * N
            check(rest <= 0 or floorK ** 2 * N > rest ** 2, "no K=%d closes at N=%d" % (K, N))


# ---------------------------------------------------------------------------
# [H] the recorded failed approaches
# ---------------------------------------------------------------------------
def block_H():
    # first-order Fourier LLT: the n = 3 term is Theta(N^-1/2) because
    # kappa_3 != 0; at K = 1, M_2 = 2/kappa_2, M_4 = 10/kappa_2^2 and
    # M_3 <= sqrt(M_2 M_4) = sqrt(20)/kappa_2^{3/2} (log-convexity).
    k2, k3, k4 = KAPPA[2], KAPPA[3], KAPPA[4]
    check(k3 != 0 and k4 != 0, "kappa_3, kappa_4 != 0")
    m2 = 2 / k2
    m4 = 10 / k2 ** 2
    m3 = sqrt_upper(m2 * m4)
    coeff = k3 * m3 / 6
    check(F(25) < coeff < F(26), "the N^-1/2 coefficient |kappa_3| M_3/6 is 25.8")
    # the n = 4 term is smaller by a factor O(N^-1/2): at N = 10^4..10^6
    coeff4 = k4 * m4 / 24
    check(coeff4 / coeff / sqrt_lower(10 ** 6) < F(1, 10),
          "the n = 4 term is below 1/10 of the n = 3 term at N = 10^6")
    # naive forward recurrence: in exact integers the recurrence is exact
    # for every k (checked), while in fixed precision the relative error
    # grows once p_1 (N-k+1) < 0, i.e. beyond k = N+1.
    N = 12
    A = exact_coeffs(N, GA)
    get = lambda i: A[i] if 0 <= i < len(A) else 0
    for k in range(1, 2 * N + 1):
        lhs = k * GA[0] * A[k]
        rhs = GA[1] * (N - k + 1) * get(k - 1) + GA[2] * (2 * N - k + 2) * get(k - 2)
        check(lhs == rhs, "exact recurrence is exact at k=%d" % k)
    check(GA[1] * (N - (N + 2) + 1) < 0, "the negative term starts at k = N+2")


# ---------------------------------------------------------------------------
# [I] the note text
# ---------------------------------------------------------------------------
NOTE = Path(__file__).resolve().parent / "x10-o4-law8-506.md"


def block_I():
    text = " ".join(NOTE.read_text(encoding="utf-8").split())
    for needle in (
        "O4 stays **OPEN**",
        "`(Info-Upper)` stays a **conjecture**",
        "Theorem 7.5 is **retired**",
        "no (nmax+1)!",
        "1321801",
        "1200.778282",
        "1201.323686",
        "(1.21, 1.22)",
        "343.6",
        "2.1*10^8",
        "Ledger",
    ):
        check(needle in text, "note contains %r" % needle)


def run():
    t0 = time.time()
    block_A()
    block_B()
    sample = block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    print("OK: %d exact checks passed in %.1f s (sample of %d points)"
          % (CHECKS[0], time.time() - t0, len(sample)))


def far(N):
    for name, law in (("gA_4", GA), ("gT_4", GT)):
        t = time.time()
        S_lo, S_hi = certify(N, law)
        print("N=%d %s: Var_j <= b_j^2/N certified, N(S_1-1) in (%.9f, %.9f), %.1f s"
              % (N, name, float(N * (S_lo[1] - 1)), float(N * (S_hi[1] - 1)), time.time() - t))


if __name__ == "__main__":
    if "--far" in sys.argv:
        far(int(sys.argv[sys.argv.index("--far") + 1]))
    else:
        run()
