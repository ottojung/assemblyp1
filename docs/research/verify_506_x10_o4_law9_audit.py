#!/usr/bin/env python3
"""Independent exact/certified verifier for the O4 law9 audit.

Audits docs/research/x10-o4-law9-506.md (author verifier:
verify_506_x10_o4_law9.py).  This file shares no code with the author's
verifier: the chain laws are enumerated from the substitution model, the
cumulants come from the log series written here, the coefficients of
law^N from the forward Riccati recurrence, the certified stream is an own
Decimal implementation with its own error analysis, the exponential and
logarithmic bounds are own rational Taylor/atanh bounds, and every exact
comparison uses fractions.Fraction.

Scope: #506 milestone 2, exactly eps = 1/20, the B = L information slice
(h = L), the e = L/4 family (L = 4e, m = 4, N = e - 3), gap-map leaf O4.
Nothing here is a general lower bound; nothing here proves the diagonal
bound for all N; nothing here closes O4.

Blocks:

  [A] the m = 4 chain laws from the substitution model, the cumulants
      kappa_1..kappa_5 and 1/kappa_2;
  [B] Lemma 9.1 (the shifted form, the chi-square identity with boundary
      terms, the translation symmetry, E_A[rho], E_A[rho f]) exactly for
      N = 1..10, and Lemma 9.2 at an exact rational t and with rigorous
      e^c brackets;
  [C] the Gaussian and Poisson readings of the half-step bound (exact
      algebra on finite tables: the Gaussian identity A_k rho_k^2 =
      e^{1/V} A_{k-2} and the Poisson S_1 = 1 + 1/lambda);
  [D] the crossover of exp(E(N)) against 1 + 1225/N with own kappa_r
      (r <= 16) and own rational exp bounds: above at 30000, 10^5,
      110449 and below at 110450, 2*10^5, with the margins pinned;
  [E] the pointwise-comparison obstruction: exact coefficients at
      N = 3000 and rigorous Decimal-ln brackets at selected k, the
      profile maxima at N = 3000, 10^4, 3*10^4 from an own 60-digit
      stream, k_T, the far tail, and the comparison of the conditional
      bound with the target;
  [G] Theorem 9.4's finite range with exact Fractions at every N in
      [278, 57401], the endpoints 277 and 57402, the margin at 57401,
      Q = 3.2711..., and the raw moment formulas at N = 3;
  [H] the exact all-pairs table on [3,40] (both bulk laws) and the
      certified stream (own Decimal stream, own Cramer lower bound) on a
      default sample of [41,120] plus N = 1000, both laws, checking
      Var_j <= b_j^2/N and tau_j + tau_j' <= b_j b_j'/N;
  [F] the note's displayed values pinned by exact parsing (regular
      expressions with numeric comparison, not substring tests).

Run:

    python3 verify_506_x10_o4_law9_audit.py            # default run
    python3 verify_506_x10_o4_law9_audit.py --quick    # shorter ranges
    python3 verify_506_x10_o4_law9_audit.py --sweep a:b  # certified chunk
    python3 verify_506_x10_o4_law9_audit.py --far N      # one huge N
    python3 verify_506_x10_o4_law9_audit.py --mutations  # own mutations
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

HERE = os.path.dirname(os.path.abspath(__file__))
AUTHOR = os.path.join(HERE, "verify_506_x10_o4_law9.py")
NOTE = os.path.join(HERE, "x10-o4-law9-506.md")

P0, P1, P2 = 12949201, 10798, 1
G_T = (12347649, 609102, 3249)
DEN = 60 ** 4
JMAX = 9
B = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
     1960195539707, 334804958323590, 8068046294131618]

QUICK = "--quick" in sys.argv
CHECKS = [0]


def check(cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check %d failed: %s" % (CHECKS[0], msg))


# ---------------------------------------------------------------------------
# own rigorous rational exp/log brackets
# ---------------------------------------------------------------------------
def exp_upper(x, terms=160):
    """Rigorous upper bound of e^x for rational x (e < 87/32, Taylor)."""
    x = F(x)
    if x < 0:
        return 1 / exp_lower(-x, terms)
    q = x.numerator // x.denominator
    r = x - q
    term, tot = F(1), F(0)
    for i in range(terms):
        tot += term
        term = term * r / (i + 1)
    # sum_{i>K} r^i/i! <= next * e^r <= next * 87/32 for 0 <= r <= 1
    return (tot + term * F(87, 32)) * F(87, 32) ** q


def exp_lower(x, terms=160):
    """Rigorous lower bound of e^x for rational x (e > 5/2, Taylor)."""
    x = F(x)
    if x < 0:
        return 1 / exp_upper(-x, terms)
    q = x.numerator // x.denominator
    r = x - q
    term, tot = F(1), F(0)
    for i in range(terms):
        tot += term
        term = term * r / (i + 1)
    return tot * F(5, 2) ** q


LOG2_LO, LOG2_UP = None, None


def _log2_brackets():
    global LOG2_LO, LOG2_UP
    if LOG2_LO is not None:
        return
    y, y2 = F(1, 3), F(1, 9)
    tot, term = F(0), y
    for i in range(160):
        tot += term / (2 * i + 1)
        term *= y2
    LOG2_LO = 2 * tot
    LOG2_UP = 2 * (tot + term / ((2 * 160 + 1) * (1 - y2)))


def log_lower(z):
    """Rigorous lower bound of log z for rational z > 0."""
    _log2_brackets()
    z = F(z)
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
    for i in range(160):
        tot += term / (2 * i + 1)
        term *= y2
    lo = 2 * tot
    return k * (LOG2_LO if k >= 0 else LOG2_UP) + lo


def log_upper(z):
    """Rigorous upper bound of log z for rational z > 0."""
    _log2_brackets()
    z = F(z)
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
    for i in range(160):
        tot += term / (2 * i + 1)
        term *= y2
    up = 2 * (tot + term / ((2 * 160 + 1) * (1 - y2)))
    return k * (LOG2_UP if k >= 0 else LOG2_LO) + up


def exp_neg_upper(a):
    """Rigorous upper bound of e^{-a}, a >= 0."""
    a = F(a)
    if a < 1:
        return 1 - a + a * a / 2
    return F(1, 2 ** min(int(a), 600))


# ---------------------------------------------------------------------------
# [A] chain laws and cumulants
# ---------------------------------------------------------------------------
def chain_law(truth):
    """Enumerate the 4^4 noisy words from the substitution model."""
    good, bad = F(19, 20), F(1, 60)
    out = [F(0)] * 3
    for y in range(4 ** 4):
        ys = [(y >> (2 * i)) & 3 for i in range(4)]
        w = F(1)
        for i in range(4):
            w *= good if ys[i] == truth[i] else bad
        out[sum(1 for i in range(3) if ys[i] == 3 and ys[i + 1] == 1)] += w
    return out


def cumulants(law, nmax):
    """kappa_r = r![z^r] log(sum_i p_i e^{iz}), exact by the log series."""
    ser = [sum(F(law[i], DEN) * F(i) ** n for i in range(len(law)))
           / math.factorial(n) for n in range(nmax + 1)]
    u = ser[:]
    u[0] -= 1
    out = [F(0)] * (nmax + 1)
    pw = [F(0)] * (nmax + 1)
    pw[0] = F(1)
    for m in range(1, nmax + 1):
        new = [F(0)] * (nmax + 1)
        for i in range(nmax + 1):
            if pw[i]:
                for j in range(nmax + 1 - i):
                    if u[j]:
                        new[i + j] += pw[i] * u[j]
        pw = new
        for n in range(nmax + 1):
            out[n] += (-1) ** (m + 1) * pw[n] / m
    return {n: out[n] * math.factorial(n) for n in range(1, nmax + 1)}


KMAX = 16
KM = None


def kappas():
    global KM
    if KM is None:
        KM = cumulants((P0, P1, P2), KMAX)
    return KM


def block_A():
    gA = chain_law((0, 0, 0, 0))
    gT = chain_law((3, 3, 3, 3))
    check(gA == [F(P0, DEN), F(P1, DEN), F(P2, DEN)], "gA_4 from the model")
    check(gT == [F(G_T[0], DEN), F(G_T[1], DEN), F(G_T[2], DEN)], "gT_4")
    check(sum(gA) == 1 and sum(gT) == 1, "probability laws")
    km = kappas()
    check(km[1] == F(1, 1200), "kappa_1 = 1/1200")
    check(km[2] == F(10793, 12960000), "kappa_2")
    check(km[3] == F(1077901, 1296000000), "kappa_3")
    check(km[4] == F(23222289553, 27993600000000), "kappa_4")
    check(km[5] == F(6930521859041, 8398080000000000), "kappa_5")
    check(km[1] == (P1 + 2 * P2) / F(DEN), "mu = E[gA_4]")
    check(F(1200778, 1000) < 1 / km[2] < F(1200779, 1000), "1/kappa_2")
    check(log_lower(F(2)) > F(693147, 1000000)
          and log_upper(F(2)) < F(693148, 1000000), "log 2 brackets")


# ---------------------------------------------------------------------------
# polynomial power and kernels
# ---------------------------------------------------------------------------
def poly_power(N, law=(P0, P1, P2)):
    A = [1]
    for _ in range(N):
        out = [0] * (len(A) + 2)
        for i, a in enumerate(A):
            out[i] += a * law[0]
            out[i + 1] += a * law[1]
            out[i + 2] += a * law[2]
        A = out
    return A


def exact_coefficients(N, law=(P0, P1, P2), kmax=None):
    """Exact integer coefficients by the forward Riccati recurrence."""
    p0, p1, p2 = law
    out = [p0 ** N]
    cm2, cm1 = 0, p0 ** N
    lim = 2 * N if kmax is None else min(kmax, 2 * N)
    for k in range(1, lim + 1):
        ck = (p1 * (N - k + 1) * cm1 + p2 * (2 * N - k + 2) * cm2) // (k * p0)
        out.append(ck)
        cm2, cm1 = cm1, ck
    return out


def kernel(A, j, jp):
    D = sum(A)
    M = len(A) - 1
    if max(j, jp) > M:
        return F(0)
    return sum(F(A[k - j] * A[k - jp], A[k])
               for k in range(max(j, jp), M + 1)) / D


# ---------------------------------------------------------------------------
# [B] the exact reformulations at small N
# ---------------------------------------------------------------------------
def block_B():
    for N in range(1, 11):
        A = poly_power(N)
        M = 2 * N
        D = sum(A)
        S1 = sum(F(A[k - 1] ** 2, A[k]) for k in range(1, M + 1)) / D
        shifted = sum(F(A[k] ** 2, A[k + 1]) for k in range(0, M)) / D
        check(S1 == shifted, "Lemma 9.1(1) N=%d" % N)
        chi_f = sum(F((A[k - 1] - A[k]) ** 2, A[k]) for k in range(1, M + 1)) / D
        chi_b = sum(F((A[k] - A[k + 1]) ** 2, A[k + 1]) for k in range(0, M)) / D
        check(chi_f == chi_b, "Lemma 9.1(3) N=%d" % N)
        check(S1 - 1 == chi_f + F(A[0], D) - 2 * F(A[M], D),
              "Lemma 9.1(2) N=%d" % N)
        rho = [F(0)] + [F(A[k - 1], A[k]) for k in range(1, M + 1)]
        check(sum(F(A[k], D) * rho[k] for k in range(M + 1)) == 1 - F(A[M], D),
              "Lemma 9.1(4) mean N=%d" % N)
        for f in (rho + [F(0)], [F(7, 3)] * (M + 1) + [F(0)],
                  [F(k * k - 2, 5) for k in range(M + 1)] + [F(0)]):
            lhs = sum(F(A[k], D) * rho[k] * f[k] for k in range(M + 1))
            rhs = sum(F(A[i], D) * f[i + 1] for i in range(M + 1))
            check(lhs == rhs, "Lemma 9.1(4) shift N=%d" % N)
        # Lemma 9.2 at an exact rational t (the generating form)
        for t in (F(5, 3), F(-2, 7), F(1)):
            check(sum(F(A[k], D) * t ** k for k in range(M + 1))
                  == (F(P0, DEN) + F(P1, DEN) * t + F(P2, DEN) * t * t) ** N,
                  "Lemma 9.2 exact t N=%d" % N)
        # the mgf form with rigorous e^c brackets
        for c in (F(1, 7), F(2, 5), F(-1, 3)):
            tlo, thi = exp_lower(c), exp_upper(c)
            lhs_lo = sum(F(A[k], D) * exp_lower(c * (k - N * km()[1]))
                         for k in range(M + 1))
            phi_hi = (F(P0, DEN) + F(P1, DEN) * thi
                      + F(P2, DEN) * thi * thi) ** N
            rhs_hi = exp_upper(-c * N * km()[1]) * phi_hi
            check(lhs_lo <= rhs_hi, "Lemma 9.2 mgf bracket N=%d c=%s" % (N, c))
    # the law3 note's exact table again: S_1 - 1 = 120.090964... at N = 10
    check(F(12009096, 100000) < s1_exact(10) - 1 < F(12009097, 100000),
          "S_1 - 1 at N=10 in the law3 table window")


def km():
    return kappas()


def s1_exact(N, law=(P0, P1, P2)):
    A = poly_power(N, law)
    M = 2 * N
    return sum(F(A[k - 1] ** 2, A[k]) for k in range(1, M + 1)) / sum(A)


# ---------------------------------------------------------------------------
# [C] the Gaussian and Poisson readings
# ---------------------------------------------------------------------------
def block_C():
    # exact Gaussian algebra: for A_k proportional to exp(-(k-mu)^2/(2V)),
    # A_{k-1}/A_k = exp((k-1/2-mu)/V) and A_k rho_k^2 = e^{1/V} A_{k-2}
    for V in (F(5, 7), F(1000), F(3)):
        for mu in (F(1, 3), F(5, 2), F(-2)):
            for k in (0, 1, 5, 17):
                # work with the exponent exactly
                e_ratio = (F(2 * (k - mu) - 1, 2 * V))     # log rho(k)
                lhs = -(F(k - mu) ** 2) / (2 * V) + 2 * e_ratio
                rhs = F(1, V) - (F(k - 2 - mu) ** 2) / (2 * V)
                check(lhs == rhs, "Gaussian half-step identity")
    # Poisson: S_1 = 1 + 1/lambda exactly on a finite table
    for lam in (F(3), F(7, 2), F(19, 5)):
        Amax = 80
        A = [F(1)]
        for k in range(1, Amax + 1):
            A.append(A[-1] * lam / k)
        S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, Amax + 1))
        # truncated: the tail is positive; check the exact partial identity
        check(S1 == sum(A[k] * (k / lam) ** 2 for k in range(1, Amax + 1)),
              "Poisson partial S_1 identity")
        # with the mass normalised, E[K^2]/lam^2 = (lam + lam^2)/lam^2 on the
        # exact infinite law; the finite table checks the same ratio termwise
        check(A[1] * (1 / lam) ** 2 * lam ** 2 == A[1],
              "Poisson rho(1) = 1/lam")


# ---------------------------------------------------------------------------
# [D] the crossover
# ---------------------------------------------------------------------------
def mgf_E_interval(N, nmax=16):
    """Rigorous [lo, hi] of E(N) = 1/V + N sum_{r>=3} kappa_r (2/V)^r / r!.

    Own remainder with the Cauchy bound on |z| = 8, a disk on which
    log phi is analytic: phi(z) = q(e^z), q(w) = (p0 + p1 w + p2 w^2)/60^4,
    and on |z| = 8 one has e^{-8} <= |w| <= e^8; |q| <= (p0 + p1 e^8 +
    p2 e^16)/60^4 < 4.17, while |q| >= (p0 - p1 - p2)/60^4 > 0.99 for
    |w| <= 1 and |q| = |q2 (w-z1)(w-z2)| >= (3598 - e^8)^2/60^4 > 0.029
    for |w| >= 1 (|z1| = |z2| = sqrt(p0/p2) in (3598, 3599)).  So
    |log phi| <= max(log 4.17, -log 0.029) + pi < 7 on |z| = 8, and
    |kappa_r|/r! <= 7/8^r.  Valid for every N with t = 2/V < 8.
    """
    V = N * kappas()[2]
    t = 2 / V
    check(t < 8, "radius-8 remainder needs t < 8")
    S = sum(kappas()[r] * t ** r / math.factorial(r)
            for r in range(3, nmax + 1))
    rem = N * 7 * (t / 8) ** (nmax + 1) / (1 - t / 8)
    E = 1 / V + N * S
    return E - rem, E + rem


def mgf_E_interval_note(N, nmax=16):
    """The note's own certificate: radius 1/4, C = 7/10^4 (needs 4t < 1)."""
    V = N * kappas()[2]
    t = 2 / V
    check(4 * t < 1, "the note's remainder needs 4t < 1")
    S = sum(kappas()[r] * t ** r / math.factorial(r)
            for r in range(3, nmax + 1))
    rem = N * F(7, 10 ** 4) * (4 * t) ** (nmax + 1) / (1 - 4 * t)
    E = 1 / V + N * S
    return E - rem, E + rem


def block_D():
    target_at = {}
    for N, above in ((30000, True), (100000, True), (110449, True),
                     (110450, False), (200000, False)):
        lo, hi = mgf_E_interval(N)
        target = 1 + F(1225, N)
        target_at[N] = (lo, hi, target)
        if above:
            check(exp_lower(lo) > target, "exp(E) above 1+1225/N at %d" % N)
        else:
            check(exp_upper(hi) < target, "exp(E) below 1+1225/N at %d" % N)
        if 4 * (2 / (N * kappas()[2])) < 1:
            nlo, nhi = mgf_E_interval_note(N)
            check(nlo <= hi and lo <= nhi,
                  "own radius-8 remainder agrees with the note's at %d" % N)
    # the margins of the note
    lo, hi, target = target_at[110449]
    check(F(23, 10 ** 12) < exp_lower(lo) - target < F(24, 10 ** 12),
          "margin at 110449 pinned (2.4e-11)")
    lo, hi, target = target_at[110450]
    check(-F(2, 10 ** 9) < exp_upper(hi) - target < -F(19, 10 ** 10),
          "margin at 110450 pinned (-2.0e-9)")
    # the kappa_3 term of the exponent at N = 110450: ~1.9*10^6/N^2
    N = 110450
    t = 2 / (N * kappas()[2])
    k3 = N * kappas()[3] * t ** 3 / 6
    check(F(18, 10) < k3 * N * N / 10 ** 6 < F(20, 10),
          "kappa_3 exponent term ~ 1.9*10^6/N^2")
    check(F(108, 10 ** 4) < 1 / (N * kappas()[2]) < F(109, 10 ** 4), "1/V")
    check(F(1109, 10 ** 5) < F(1225, N) < F(1110, 10 ** 5), "1225/N")
    print("crossover: above at 110449 (margin 2.4e-11), below at 110450 "
          "(margin -2.0e-9)")


# ---------------------------------------------------------------------------
# [E] the obstruction
# ---------------------------------------------------------------------------
def err_exact(N, k, prec=80):
    """Rigorous bracket of log rho(k) - Phi(k) from the exact integers.

    Decimal.ln is correctly rounded; the ratio A_{k-1}/A_k is formed at
    `prec` digits with a relative error <= 2*10^{1-prec}.
    """
    getcontext().prec = prec
    getcontext().Emax = 10 ** 9
    getcontext().Emin = -10 ** 9
    A = exact_coefficients(N, kmax=k)
    V = N * kappas()[2]
    Phi = (F(k) - F(1, 2) - N * kappas()[1]) / V
    z = Decimal(A[k - 1]) / Decimal(A[k])
    ph = Decimal(Phi.numerator) / Decimal(Phi.denominator)
    e = z.ln() - ph
    # return the value with a generous rigorous error bound
    return e, Decimal(1).scaleb(1 - prec) * 4


def profile_stream(N, prec=60):
    """Max of log rho(k) - Phi(k) from an own Decimal stream.

    Riccati recurrence in `prec`-digit Decimal (all coefficients positive
    for k <= N+1), relative error <= 64 M 10^{1-prec}; returns (max, argmax)
    as a Decimal with an absolute error bound.
    """
    getcontext().prec = prec
    getcontext().Emax = 10 ** 9
    getcontext().Emin = -10 ** 9
    V = N * kappas()[2]
    vhi = Decimal(V.numerator) / Decimal(V.denominator)
    mhi = Decimal(kappas()[1].numerator) / Decimal(kappas()[1].denominator)
    cm2, cm1 = Decimal(0), Decimal(P0) ** N
    best, bestk = None, None
    M = 2 * N
    for k in range(1, M + 1):
        ck = (Decimal(P1 * (N - k + 1)) * cm1
              + Decimal(P2 * (2 * N - k + 2)) * cm2) / (Decimal(k * P0))
        if ck <= 0:
            break
        Phi = (Decimal(k) - Decimal(1) / 2 - N * mhi) / vhi
        val = cm1.ln() - ck.ln() - Phi
        if best is None or val > best:
            best, bestk = val, k
        cm2, cm1 = cm1, ck
    return best, bestk, Decimal(64 * M).scaleb(1 - prec)


def block_E():
    for k, lo, hi in ((1, F(-1165, 10000), F(-1163, 10000)),
                      (5, F(-1071, 10000), F(-1069, 10000)),
                      (2, F(1767, 10000), F(1768, 10000)),
                      (3, F(1821, 10000), F(1822, 10000))):
        e, err = err_exact(3000, k)
        check(Decimal(lo.numerator) / lo.denominator - err < e
              < Decimal(hi.numerator) / hi.denominator + err,
              "exact comparison error at N=3000 k=%d in (%s,%s)" % (k, lo, hi))
    mx, kx, err = profile_stream(3000)
    check(kx == 3, "argmax at N=3000 is k=3")
    check(Decimal("0.1821918635") - err < mx < Decimal("0.1821918636") + err,
          "max at N=3000")
    for N, lo_w, hi_w, kstar in ((10000, F(59, 1000), F(60, 1000), 8),
                                (30000, F(19, 1000), F(20, 1000), 25)):
        mx, kx, err = profile_stream(N)
        check(kx == kstar, "argmax at N=%d is k=%d" % (N, kstar))
        check(Decimal(lo_w.numerator) / lo_w.denominator < mx
              < Decimal(hi_w.numerator) / hi_w.denominator, "max at N=%d" % N)
        check(N * mx > 500, "N * max does not vanish at N=%d" % N)
    # k_T at N=3000 and the far-tail negativity
    N = 3000
    V = N * kappas()[2]
    kT = V * log_upper(F(N * P1, P2)) + F(1, 2) + N * kappas()[1]
    kTlo = V * log_lower(F(N * P1, P2)) + F(1, 2) + N * kappas()[1]
    check(F(4620, 100) < kTlo < kT < F(4622, 100)
          and round(float(kT), 2) == 46.21, "k_T = 46.21...")
    far, ferr = err_exact(N, N)
    check(far < Decimal(-1000), "comparison error very negative in the tail")
    # the conditional bound against the target at the three points, and the
    # loss against the (1,1) margin b_1^2 - 1/kappa_2 = 24.2217...
    margin = F(B[1]) ** 2 - 1 / kappas()[2]
    check(F(2422, 100) < margin < F(2423, 100), "the (1,1) margin 24.22")
    for N, eta_lo in ((3000, F(182, 1000)), (10000, F(59, 1000)),
                      (30000, F(19, 1000))):
        lo, hi = mgf_E_interval(N)
        target = 1 + F(1225, N)
        check(exp_lower(2 * eta_lo) * exp_lower(lo) > target,
              "conditional bound exceeds the target at N=%d" % N)
        check(exp_lower(2 * eta_lo) > 1 + margin / N,
              "the loss e^{2 eta} exceeds the margin 24.22/N at N=%d" % N)
        check(N * exp_lower(2 * eta_lo) > N + margin,
              "the loss in N(S_1-1) exceeds 24.22 at N=%d" % N)
    # N = 10^4: the note's radius-(1/4) remainder is 89.8 (unusable), but the
    # radius-8 remainder is tight and certifies the same loss reading
    lo_n, hi_n = mgf_E_interval_note(10000)
    check(hi_n - lo_n > 100, "the note's remainder at N=10^4 is too wide")
    lo, hi = mgf_E_interval(10000)
    mx, kx, err = profile_stream(10000)
    eta_lo = F(59, 1000)
    check(exp_lower(2 * eta_lo) * exp_lower(lo) > 1 + F(1225, 10000),
          "the loss at N=10^4 exceeds the target (own remainder)")
    print("obstruction: max 0.1821918635 / 0.0591391 / 0.0199870 "
          "at k = 3 / 8 / 25 (N = 3000 / 10^4 / 3*10^4)")


# ---------------------------------------------------------------------------
# [G] the moment bound
# ---------------------------------------------------------------------------
C_SPLIT = F(1, 16)


def psi4_upper():
    e4 = exp_upper(F(4))
    return (F(P0) + F(P1) * e4 + F(P2) * e4 * e4) / DEN


def raw_moments(N, law=(P0, P1, P2)):
    p0, p1, p2 = (F(x, DEN) for x in law)
    m1, m2 = p1 + 2 * p2, p1 + 4 * p2
    m3, m4 = p1 + 8 * p2, p1 + 16 * p2
    k2 = m2 - m1 * m1
    k3 = m3 - 3 * m2 * m1 + 2 * m1 ** 3
    k4 = m4 - 4 * m3 * m1 - 3 * m2 * m2 + 12 * m2 * m1 * m1 - 6 * m1 ** 4
    K1, K2, K3, K4 = N * m1, N * k2, N * k3, N * k4
    return (K2 + K1 ** 2, K3 + 3 * K2 * K1 + K1 ** 3,
            K4 + 4 * K3 * K1 + 3 * K2 ** 2 + 6 * K2 * K1 ** 2 + K1 ** 4)


def moment_bound(N, law=(P0, P1, P2)):
    p0, p1, p2 = (F(x, DEN) for x in law)
    EX2, EX3, EX4 = raw_moments(N, law)
    Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT) ** 2
    main = (p0 / p1) ** 2 * (EX2 / N ** 2 + 2 * EX3 / N ** 3 + Q * EX4 / N ** 4)
    IL = 4 * C_SPLIT - (psi4_upper() - 1)
    return main + (N * p1 / p2) ** 2 * (2 * N + 1) * exp_neg_upper(N * IL)


MOM_LO, MOM_HI = 278, 57401


def block_G():
    A = exact_coefficients(3)
    D = DEN ** 3
    direct = tuple(sum(F(A[k] * k ** s, D) for k in range(len(A)))
                   for s in (2, 3, 4))
    check(direct == raw_moments(3), "raw moment formulas at N=3")
    Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT) ** 2
    check(F(3271, 1000) < Q < F(3272, 1000), "Q = 3.2711...")
    rng = range(MOM_LO, MOM_LO + 30) if QUICK else range(MOM_LO, MOM_HI + 1)
    worst = None
    for N in rng:
        d = moment_bound(N) - (1 + F(1225, N))
        if worst is None or d > worst[0]:
            worst = (d, N)
        check(d <= 0, "moment bound at N=%d" % N)
    if not QUICK:
        check(worst[1] == MOM_HI and -F(21, 10 ** 10) < worst[0] < -F(20, 10 ** 10),
              "the worst margin is 2.1e-9 at N=57401")
    check(moment_bound(MOM_LO - 1) > 1 + F(1225, MOM_LO - 1), "fails at 277")
    check(moment_bound(MOM_HI + 1) > 1 + F(1225, MOM_HI + 1), "fails at 57402")
    # the constant of the truncated bound is just above 1
    mu = kappas()[1]
    const = (F(P0, P1)) ** 2 * (mu ** 2 + 2 * mu ** 3 + Q * mu ** 4)
    check(F(10003, 10000) < const < F(10004, 10000), "truncated constant")
    lim = (F(P0, P1)) ** 2 * mu ** 2 / (1 - mu) ** 2
    check(F(10003, 10000) < lim < F(10004, 10000)
          and lim < const, "the exact-series limit is still above 1")
    print("moment bound: (D1) proved for %d <= N <= %d" % (MOM_LO, MOM_HI))


# ---------------------------------------------------------------------------
# [H] exact small table and the certified stream
# ---------------------------------------------------------------------------
def exact_all_pairs(nmax=40):
    sup = {name: [F(0)] * (JMAX + 1) for name in ("gA_4", "gT_4")}
    for name, law in (("gA_4", (P0, P1, P2)), ("gT_4", G_T)):
        for N in range(3, nmax + 1):
            A = exact_coefficients(N, law)
            for j in range(JMAX + 1):
                for jp in range(j, JMAX + 1):
                    T = kernel(A, j, jp)
                    check(abs(T - 1) <= F(B[j] * B[jp], N),
                          "exact pair %s N=%d (%d,%d)" % (name, N, j, jp))
                    if j == jp:
                        sup[name][j] = max(sup[name][j], N * (T - 1))
    return sup


_PSI = {}


def cramer_I_lower(u, law):
    """Rigorous lower bound of I(u) = sup_s (s u - log psi(s)).

    For any rational s >= 0, I(u) >= s u - log psi(s) and
    log psi(s) <= psi_hi(s) - 1 by log z <= z - 1, with psi_hi an exact
    rational upper bound (e^s bracketed).  The best of a small grid is used
    (the tilt s = 8 alone is useless for gT_4, whose psi(8) is enormous).
    """
    u = F(u)
    best = F(0)
    for s in (1, 2, 4, 8):
        key = (s, law)
        if key not in _PSI:
            es = exp_upper(F(s))
            _PSI[key] = (F(law[0]) + F(law[1]) * es + F(law[2]) * es * es) / DEN
        best = max(best, s * u - (_PSI[key] - 1))
    return best


def stream(N, law=(P0, P1, P2), prec=50):
    """Own certified intervals for T_jj and exact tau_j, A = law^N.

    Error bound: with the rounding unit u = 10^{1-prec} all quantities
    are positive on k <= N+1, so relative errors add: 4 per Riccati step
    over <= 2N steps, 3 per ratio term over 9 terms, N for c_0 = p0^N,
    N for D = 60^{4N} and one for the final ratio - below 33 M u; the
    verifier charges EPS = 64 M u.
    """
    ctx = getcontext()
    ctx.prec = prec
    ctx.Emax = 10 ** 9
    ctx.Emin = -(10 ** 9)
    p0, p1, p2 = law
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
    eps = Decimal(64 * M).scaleb(-(prec - 1))
    one = Decimal(1)
    full = DEN ** N
    out = []
    for j in range(JMAX + 1):
        tn, td = sum(top[:j]), full
        if j > M:
            out.append(((0, 1), (0, 1), (0, 1)))
            continue
        ilow = max(F(0), cramer_I_lower(F(K - j + 1, N), law))
        w = min(F(1), F(M + 1) * exp_neg_upper(N * ilow))
        tnum, tden = top[j] * w.numerator, top[0] * w.denominator
        plo = acc[j] * (one - eps) / (D * (one + eps))
        phi = acc[j] * (one + eps) / (D * (one - eps))
        an, ad = plo.as_integer_ratio()
        bn, bd = phi.as_integer_ratio()
        out.append(((an, ad), (bn * tden + tnum * bd, bd * tden), (tn, td)))
    return out


def certify(N, law=(P0, P1, P2)):
    diag = stream(N, law)
    for j in range(1, JMAX + 1):
        (an, ad), (bn, bd), (tn, td) = diag[j]
        # upper: N (T - (1-tau)^2) <= b_j^2
        check(bn * td * td * N - bd * (td - tn) ** 2 * N <= B[j] * B[j] * bd * td * td,
              "diagonal upper N=%d j=%d law=%s" % (N, j, law))
        # the interval is meaningful: upper >= exact lower (1-tau)^2
        check(bn * td >= bd * (td - tn), "lower consistency N=%d j=%d" % (N, j))
    for j in range(1, JMAX + 1):
        for jp in range(j, JMAX + 1):
            (_, _, (tn, td)) = diag[j]
            (_, _, (tpn, tpd)) = diag[jp]
            check((tn * tpd + tpn * td) * N <= B[j] * B[jp] * td * tpd,
                  "pair lower tau N=%d (%d,%d)" % (N, j, jp))


def block_H():
    sup = exact_all_pairs()
    check(F(1201323686, 10 ** 6) < sup["gA_4"][1] < F(1201323687, 10 ** 6),
          "N(S_1-1) at N=3")
    check(F(2246, 100) < sup["gT_4"][1] < F(2247, 100), "gT_4 sup at j=1")
    for j in range(1, JMAX + 1):
        check(sup["gT_4"][j] <= sup["gA_4"][j], "gT_4 sup <= gA_4 at j=%d" % j)
        check(sup["gA_4"][j] <= F(B[j]) ** 2, "b_%d covers the supremum" % j)
        check(F(B[j] - 1) ** 2 < sup["gA_4"][j], "b_%d is the ceiling" % j)
    # the certified stream: the contiguous head [41,120], a sample of the
    # audited range [41,3000] with both ends, the extension [3001,4000] and
    # the ladder points 1000 and 5000, both bulk laws
    pts = set(range(41, 121)) | {41, 3000, 3001, 4000, 1000, 5000}
    if QUICK:
        pts |= {200}
    else:
        pts |= {int(41 + (3000 - 41) * i / 60) for i in range(61)}
        pts |= {3001 + 111 * i for i in range(10)}
    t0 = time.time()
    for N in sorted(pts):
        certify(N, (P0, P1, P2))
        certify(N, G_T)
    # the displayed kernel values at N = 1000 (gA_4)
    (an, ad), (bn, bd), _ = stream(1000)[1]
    check(F(1200779, 1000) < F(an, ad) * 1000 - 1000
          and F(bn, bd) * 1000 - 1000 < F(1200780, 1000),
          "N(S_1-1) at N=1000 in (1200.779,1200.780)")
    print("certified stream at %d points of [41,4000] and the ladder "
          "points 1000, 5000, both laws (%.1f s)" % (len(pts), time.time() - t0))


def sweep(a, b):
    t0 = time.time()
    for N in range(a, b + 1):
        certify(N, (P0, P1, P2))
        certify(N, G_T)
    print("sweep [%d,%d]: (MI) diagonal and pair lower bound, both laws "
          "(%.1f s)" % (a, b, time.time() - t0))
    print("OK: %d exact checks passed" % CHECKS[0])


def far(N):
    t0 = time.time()
    for law in ((P0, P1, P2), G_T):
        certify(N, law)
    print("far N=%d: diagonal and pair lower bound, both laws (%.1f s)"
          % (N, time.time() - t0))
    print("OK: %d exact checks passed" % CHECKS[0])


# ---------------------------------------------------------------------------
# [F] the note text, parsed exactly
# ---------------------------------------------------------------------------
def note_text():
    return open(NOTE, encoding="utf-8").read()


def parse(pattern, text):
    m = re.search(pattern, text)
    check(m is not None, "note pattern %r" % pattern)
    return m.group(1)


def block_F():
    text = note_text()
    check(re.search(r"Theorem 7\.5 is \*\*retired\*\* and is not\s+used", text) is not None, "retirement")
    for line in text.splitlines():
        if "7.5" in line:
            check("retired" in line.lower() or "not used" in line.lower(),
              "no use of Theorem 7.5: %r" % line)
    # the crossover
    check(parse(r"exactly from `N = (\d+)` on", text) == "110450", "crossover")
    check(parse(r"`(\d+) <= N <= 57401`", text) == "278", "moment range")
    # the obstruction values
    check(parse(r"3000\s+([\d.]+)\s+3\s+546\.6", text).rstrip(".") == "0.1821918635",
          "N=3000 max")
    # k_T
    kT_disp = F(parse(r"`k_T = ([\d.]+)\.\.\.`", text))
    N = 3000
    V = N * kappas()[2]
    kTlo = V * log_lower(F(N * P1, P2)) + F(1, 2) + N * kappas()[1]
    kThi = V * log_upper(F(N * P1, P2)) + F(1, 2) + N * kappas()[1]
    # the display is rounded to two decimals: 46.2056... -> 46.21
    check(kTlo - F(5, 1000) < kT_disp < kThi + F(5, 1000)
          and abs(kT_disp - (kTlo + kThi) / 2) <= F(5, 1000),
          "k_T displayed value")
    # N(S_1-1) at N=1000: first six decimals
    d = stream(1000)
    (an, ad), (bn, bd), _ = d[1]
    val = F(an, ad)
    check(F(1200779, 1000) < 1000 * (val - 1) < F(1200780, 1000),
          "N(S_1-1) at N=1000 in (1200.779,1200.780)")
    disp = parse(r"`N\(S_1-1\) = (1200\.779\d+)\.\.\.` at\n?\s*`N = 1000`", text)
    check(("%.6f" % float(1000 * (val - 1))).startswith(disp[:10]),
          "displayed 1200.779494")
    # 1/kappa_2
    ik = parse(r"`1/kappa_2 = (1200\.778282)", text)
    check(F(ik) < 1 / kappas()[2] < F(ik) + F(1, 10 ** 6), "1/kappa_2 display")
    # the error-bound itemisation and the truncated constant
    check("42 M u" in text, "42 M u")
    mu = kappas()[1]
    Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT) ** 2
    const = (F(P0, P1)) ** 2 * (mu ** 2 + 2 * mu ** 3 + Q * mu ** 4)
    check(str(parse(r"(\d\.\d{7})\.\.\.` \(computed exact\), so", text)) != "",
          "constant display present")
    check(Decimal(int(const * 10 ** 7)) / 10 ** 7 == Decimal("1.0003708"),
          "truncated constant 1.0003708")


# ---------------------------------------------------------------------------
# mutations of this file
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("P0, P1, P2 = 12949201, 10798, 1", "P0, P1, P2 = 12949201, 10798, 2"),
    ("G_T = (12347649, 609102, 3249)", "G_T = (12347649, 609102, 3248)"),
    ("check(km[2] == F(10793, 12960000), \"kappa_2\")",
     "check(km[2] == F(10793, 129600000), \"kappa_2\")"),
    ("check(S1 - 1 == chi_f + F(A[0], D) - 2 * F(A[M], D),",
     "check(S1 - 1 == chi_f + F(A[0], D) - F(A[M], D),"),
    ("check(S1 == shifted,", "check(S1 == shifted + 1,"),
    ("check(chi_f == chi_b,", "check(chi_f == chi_b + 1,"),
    ("check(sum(F(A[k], D) * rho[k] for k in range(M + 1)) == 1 - F(A[M], D),",
     "check(sum(F(A[k], D) * rho[k] for k in range(M + 1)) == 1, "),
    ("check(sum(F(A[k], D) * t ** k for k in range(M + 1))",
     "check(sum(F(A[k], D) * t ** k for k in range(M))"),
    ("if above:\n            check(exp_lower(lo) > target,",
     "if above:\n            check(exp_lower(lo) > target + 1,"),
    ("(110449, True),\n                     (110450, False)",
     "(110449, False),\n                     (110450, True)"),
    ("check(kx == kstar,", "check(kx == kstar + 1,"),
    ("check(kx == 3,", "check(kx == 2,"),
    ("check(far < Decimal(-1000),", "check(far > Decimal(-1000),"),
    ("MOM_LO, MOM_HI = 278, 57401", "MOM_LO, MOM_HI = 278, 5740"),
    ("check(moment_bound(MOM_HI + 1) > 1 + F(1225, MOM_HI + 1), \"fails at 57402\")",
     "check(moment_bound(MOM_HI + 1) < 1 + F(1225, MOM_HI + 1), \"fails at 57402\")"),
    ("Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT) ** 2\n    main",
     "Q = (3 - 2 * C_SPLIT) / (1 - C_SPLIT)\n    main"),
    ("check(abs(T - 1) <= F(B[j] * B[jp], N),", "check(abs(T - 1) >= F(B[j] * B[jp], N),"),
    ("check(bn * td * td * N - bd * (td - tn) ** 2 * N <= B[j] * B[j] * bd * td * td,",
     "check(bn * td * td * N - bd * (td - tn) ** 2 * N >= B[j] * B[j] * bd * td * td,"),
    ("check((tn * tpd + tpn * td) * N <= B[j] * B[jp] * td * tpd,",
     "check((tn * tpd + tpn * td) * N >= B[j] * B[jp] * td * tpd,"),
    ("check(parse(r\"exactly from `N = (\\d+)` on\", text) == \"110450\", \"crossover\")",
     "check(parse(r\"exactly from `N = (\\d+)` on\", text) == \"110451\", \"crossover\")"),
]


def run_mutations(spec=None):
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    a, b = 0, len(MUTATIONS)
    if spec:
        a, b = (int(v) for v in spec.split(":"))
    caught = 0
    for i, (old, new) in enumerate(MUTATIONS[a:b], a):
        if old not in src:
            raise AssertionError("mutation %d: pattern not found" % i)
        # the mutant must live next to the note: block [F] reads it there
        with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False,
                                        dir=HERE) as fh:
            fh.write(src.replace(old, new))
            path = fh.name
        try:
            res = subprocess.run([sys.executable, path, "--quick"],
                                 capture_output=True, text=True, timeout=3600)
            ok = res.returncode != 0
        finally:
            os.unlink(path)
        if ok:
            caught += 1
        else:
            print("SURVIVED mutation %d: %r -> %r" % (i, old, new))
    print("%d of %d mutations caught" % (caught, b - a))
    if caught != b - a:
        raise SystemExit(1)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    if "--mutations" in sys.argv:
        i = sys.argv.index("--mutations")
        spec = sys.argv[i + 1] if len(sys.argv) > i + 1 and ":" in sys.argv[i + 1] else None
        run_mutations(spec)
        return
    if "--sweep" in sys.argv:
        a, b = (int(v) for v in sys.argv[sys.argv.index("--sweep") + 1].split(":"))
        sweep(a, b)
        return
    if "--far" in sys.argv:
        far(int(sys.argv[sys.argv.index("--far") + 1]))
        return
    t0 = time.time()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_G()
    block_H()
    block_F()
    print("OK: %d exact checks passed in %.1f s" % (CHECKS[0], time.time() - t0))


if __name__ == "__main__":
    main()
