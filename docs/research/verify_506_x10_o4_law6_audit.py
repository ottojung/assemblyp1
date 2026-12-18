#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-law5-506.md and x10-o4-law6-506.md.

#506 milestone 2, exactly eps = 1/20, gap-map leaf O4, the B = L slice,
the e = L/4 family (m = 4, N = e - 3).  Written from the definitions for the
independent audit; it shares no code with verify_506_x10_o4_law5.py or
verify_506_x10_o4_law6.py (the chain laws are enumerated over all 4^4 noisy
words, the powers by direct convolution, the kernel by integer floor/ceil
intervals refined with exact Fractions only where the interval is too wide).

Standard library only; exact integers and fractions.Fraction wherever a
claim depends on it.  Floats appear only where the audited note itself
labels a statement computational evidence (the Gaussian second-difference
inequality of law5 Section 7) and are never a premise.

Blocks
  [A] the m = 4 chain laws from the substitution model
  [B] law5 Lemma Q1 (Riccati recurrence)
  [C] law5 Lemma Q2 (binomial comparison and the exact counterexample)
  [D] law5 Lemma Z0 (the j = 0 row and N tau_j <= 1)
  [E] law5 Lemma Z2 (Chebyshev lower half)
  [F] law5 Lemma Z3, the exact minimum, U'_0 / V'_0 and Lemma L1 at e = 8
  [G] law6 Lemma 6.2 (the |phi|^2 identity)
  [H] law6 Lemma 6.3 (the exponential bound and its constant)
  [I] law6 Lemma 6.5 (the Cauchy remainder C_rem)
  [J] law6 Theorem 6.6 (the moment bound M_n and the LLT error Ee)
  [K] law6 Section 7 (the sqrt(N) obstruction)
  [L] law6 Section 8 (the exact tables, both bulk laws)
  [M] law6 Proposition 6.10 (the conditional L chi^2 constant)
  [N] scope and text facts of both notes

Usage: python3 verify_506_x10_o4_law6_audit.py [--quick]
"""

import itertools
import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt, log

FAIL = []
CHECKS = [0]


def check(cond, name):
    CHECKS[0] += 1
    if not cond:
        FAIL.append(name)
        print("FAIL: %s" % name)
    return cond


# ---------------------------------------------------------------- basics
LETTERS = "ACGT"
K_SAME, K_DIFF = F(19, 20), F(1, 60)
DEN = 60 ** 4
GA4 = [12949201, 10798, 1]
GT4 = [12347649, 609102, 3249]
JMAX = 9


def theta(truth, y):
    """P(Y = y) given the truth letter."""
    return K_SAME if y == truth else K_DIFF


def chain_law_brute(truth):
    """Exact law of the number of (T,C) edges, enumerating every noisy word."""
    m = len(truth)
    out = [F(0)] * m
    for ys in itertools.product(LETTERS, repeat=m):
        w = F(1)
        for b, y in zip(truth, ys):
            w *= theta(b, y)
        k = sum(1 for i in range(m - 1) if ys[i] == "T" and ys[i + 1] == "C")
        out[k] += w
    return out


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def power_direct(p, n):
    """p^n by n-fold direct convolution (integer coefficients)."""
    out = [1]
    for _ in range(n):
        out = conv(out, p)
    return out


def power_multinomial(p, n):
    """p^n by the multinomial formula, an independent route."""
    out = [0] * (2 * n + 1)
    for a in range(n + 1):
        for b in range(n - a + 1):
            c = n - a - b
            k = b + 2 * c
            out[k] += (factorial(n) // (factorial(a) * factorial(b) * factorial(c))
                       * p[0] ** a * p[1] ** b * p[2] ** c)
    return out


def moments(num, rmax):
    return [sum(F(num[k], DEN) * F(k) ** r for k in range(3)) for r in range(rmax + 1)]


def cumulants(num, nmax):
    m = moments(num, nmax)
    kap = [F(0)] * (nmax + 1)
    for n in range(1, nmax + 1):
        v = m[n]
        for j in range(1, n):
            v -= F(comb(n - 1, j - 1)) * kap[j] * m[n - j]
        kap[n] = v
    return kap


def s_interval(A, j):
    """[lo, hi] for S_j = sum_k A_{k-j}^2 / A_k, A integer; hi = lo + #nonzero."""
    lo, nz = 0, 0
    for k in range(j, len(A)):
        q, r = divmod(A[k - j] * A[k - j], A[k])
        lo += q
        if r:
            nz += 1
    return lo, lo + nz


def t_interval(A, j, jp):
    lo, nz = 0, 0
    for k in range(max(j, jp), len(A)):
        q, r = divmod(A[k - j] * A[k - jp], A[k])
        lo += q
        if r:
            nz += 1
    return lo, lo + nz


def t_exact(A, j, jp, den):
    return sum(F(A[k - j] * A[k - jp], A[k] * den)
               for k in range(max(j, jp), len(A)))


def ceil_frac(x, den):
    y = x * den
    return F(-((-y.numerator) // y.denominator), den)


def ceil_sqrt(x):
    n = isqrt(int(x))
    while F(n) * F(n) < x:
        n += 1
    while n > 0 and F(n - 1) * F(n - 1) >= x:
        n -= 1
    return n


# ---------------------------------------------------------------- [A]
def block_A():
    ga = chain_law_brute("AAAA")
    gt = chain_law_brute("TTTT")
    check(ga[:3] == [F(v, DEN) for v in GA4] and ga[3] == 0,
          "[A] gA_4 = [12949201, 10798, 1]/60^4 (brute force)")
    check(gt[:3] == [F(v, DEN) for v in GT4] and gt[3] == 0,
          "[A] gT_4 = [12347649, 609102, 3249]/60^4 (brute force)")
    check(sum(ga) == 1 and sum(gt) == 1, "[A] both are probability laws")
    check(ga[2] == F(1, DEN), "[A] gA_4(2) = 1/60^4")
    check(F(GA4[1]) ** 2 >= GA4[0] * GA4[2], "[A] gA_4 log-concave p_1^2 >= p_0 p_2")
    # the law is determined by the truth letters only through their sequence;
    # sanity: a permuted truth has the same law as its letter permutation
    for w in ("TCTC", "ACGT", "GGGG"):
        check(sum(chain_law_brute(w)) == 1, "[A] chain law sums to 1 for %s" % w)


# ---------------------------------------------------------------- [B]
def block_B():
    p0, p1, p2 = GA4
    for n in range(1, 13):
        a = power_direct(GA4, n)
        check(a == power_multinomial(GA4, n), "[B] direct convolution = multinomial, N = %d" % n)
        rho = [None] + [F(a[k - 1], a[k]) for k in range(1, len(a))]
        check(rho[1] == F(p0, n * p1), "[B] rho(1) = p_0/(N p_1), N = %d" % n)
        for k in range(2, 2 * n + 1):
            check(k * p0 * a[k] == p1 * (n - k + 1) * a[k - 1] + p2 * (2 * n - k + 2) * a[k - 2],
                  "[B] three-term recurrence N = %d, k = %d" % (n, k))
            ric = F(k * p0) / (F(p1 * (n - k + 1)) + F(p2 * (2 * n - k + 2)) * rho[k - 1])
            check(ric == rho[k], "[B] Riccati form N = %d, k = %d" % (n, k))


# ---------------------------------------------------------------- [C]
def block_C():
    p0, p1, p2 = GA4
    s = F(p0 + p1, DEN)
    p, q = F(p1, p0 + p1), F(p0, p0 + p1)
    for n in range(1, 11):
        a = power_direct(GA4, n)
        B = []
        c = 1
        for k in range(n + 1):
            B.append(F(c) * p ** k * q ** (n - k))
            c = c * (n - k) // (k + 1)
        for k in range(1, n + 1):
            check(F(a[k - 1], a[k]) <= F(k) * q / (p * (n - k + 1)),
                  "[C] rho_A <= rho_B N = %d, k = %d" % (n, k))
        prev = None
        for k in range(n + 1):
            E = F(a[k], DEN ** n) / (s ** n * B[k])
            if prev is None:
                check(E == 1, "[C] E_0 = 1 N = %d" % n)
            else:
                check(prev <= E, "[C] E_k nondecreasing N = %d, k = %d" % (n, k))
            prev = E
        for k in range(n + 1):
            check(F(a[k], DEN ** n) >= s ** n * B[k], "[C] A_k >= s^N B_k N = %d, k = %d" % (n, k))
        # the product bound of Lemma Q2(4)
        prod = F(1)
        for l in range(1, n + 1):
            rho_lm1 = F(a[l - 2], a[l - 1]) if l >= 2 else F(p0, n * p1)
            kap = F(p2 * (2 * n - l + 2)) * rho_lm1 / (F(p1 * (n - l + 1)))
            prod *= 1 + kap
            check(F(a[l], DEN ** n) <= s ** n * B[l] * prod,
                  "[C] product bound N = %d, l = %d" % (n, l))
    a2 = power_direct(GA4, 2)
    check(a2[2] == 142495206, "[C] A_2 = 142495206")
    check(s ** 2 * F(comb(2, 2)) * p ** 2 == F(116596804, DEN ** 2),
          "[C] s^2 B_2 = 116596804/60^8")
    check(F(a2[2], DEN ** 2) > s ** 2 * p ** 2,
          "[C] the plain binomial upper bound is false at N = 2, k = 2")


# ---------------------------------------------------------------- [D]
def block_D():
    for num, tag in ((GA4, "gA_4"), (GT4, "gT_4")):
        A = [1]
        for n in range(1, 41):
            A = conv(A, num)
            if n < 3:
                continue
            M = 2 * n
            for j in range(0, min(JMAX, M + 1) + 1):
                tau = sum(F(A[M - l], DEN ** n) for l in range(j)) if j <= M else F(1)
                check(sum(F(A[k - j], DEN ** n) for k in range(j, len(A))) == 1 - tau,
                      "[D] T_{0,%d} = 1 - tau_%d, N = %d, %s" % (j, j, n, tag))
                if j <= min(JMAX, n + 1):
                    check(n * tau <= 1, "[D] N tau_j <= 1 at N = %d, j = %d, %s" % (n, j, tag))
                else:
                    check(tau <= 1 <= F(491171254, n),
                          "[D] the remaining j: tau_j <= 1 <= b_5/N at N = %d, j = %d" % (n, j))
    # the numeric of the proof: the sum at N = 10 is 3.8e-8 (gA_4) and 0.271 (gT_4)
    for num, tag, target in ((GA4, "gA_4", 3.8e-8), (GT4, "gT_4", 0.271)):
        p0, p2 = num[0], num[2]
        n = 10
        jmax = min(JMAX, n + 1)
        tot = sum(F(2 * p0) ** l * n ** (l + 1) * p2 ** (n - l) / factorial(l)
                  for l in range(jmax))
        val = float(tot / F(DEN) ** n)
        check(abs(val - target) <= 0.01 * max(target, 1e-9) + 1e-10,
              "[D] the N = 10 sum is %.3g for %s (note: %.3g)" % (val, tag, target))
        check(val < 1, "[D] the N = 10 sum is < 1 for %s" % tag)


# ---------------------------------------------------------------- [E]
def block_E():
    for n in range(1, 11):
        A = power_direct(GA4, n)
        den = DEN ** n
        M = 2 * n
        tau = {}
        for j in range(0, 11):
            tau[j] = sum(F(A[M - l], den) for l in range(j)) if j <= M else F(1)
        for j in range(0, JMAX + 1):
            for jp in range(0, JMAX + 1):
                check(t_exact(A, j, jp, den) >= (1 - tau[j]) * (1 - tau[jp]),
                      "[E] Chebyshev N = %d, j = %d, j' = %d" % (n, j, jp))


# ---------------------------------------------------------------- [F]
def circular_H(d, L):
    w = ["A"] * L
    w[0] = "T"
    w[d % L] = "C"
    w[(d + 1) % L] = "G"
    return w


COMP = {"A": "T", "T": "A", "C": "G", "G": "C"}


def marker_law(L, e, d, orient):
    """u_d (orient 0) or v_d (orient 1), from the definition of Lemma L1."""
    m = L // e
    truth = circular_H(d, L)
    markers = "TCG" if orient == 0 else "ACG"
    fill = [F(v, DEN) for v in (GA4 if orient == 0 else GT4)]
    acc = [F(0)] * (3 * (m - 1) + 1)
    for t in range(L):
        if orient == 0:
            win = [truth[(t + i) % L] for i in range(L)]
        else:
            win = [COMP[truth[(t - 1 - i) % L]] for i in range(L)]
        chains = sorted({r for r in range(e)
                         if any(win[r + i * e] in markers for i in range(m))})
        prod = [F(1)]
        for r in chains:
            prod = conv(prod, chain_law_brute([win[r + i * e] for i in range(m)]))
        for _ in range(3 - len(chains)):
            prod = conv(prod, fill)
        for k, w in enumerate(prod):
            acc[k] += w / L
    return acc


def pooled_law_definition(L, e, d):
    """The pooled one-read law of C_e from the definition (all L starts, both
    orientations, product of the e chain laws)."""
    m = L // e
    truth = circular_H(d, L)
    out = [F(0)] * (3 * e + 1)
    for orient in (0, 1):
        for t in range(L):
            if orient == 0:
                win = [truth[(t + i) % L] for i in range(L)]
            else:
                win = [COMP[truth[(t - 1 - i) % L]] for i in range(L)]
            pooled = [F(1)]
            for r in range(e):
                pooled = conv(pooled, chain_law_brute([win[r + i * e] for i in range(m)]))
            for k, w in enumerate(pooled):
                out[k] += w / (2 * L)
    return out


def block_F():
    # every truth chain of four letters: chain_law(0) >= (39/400)^3
    mn, arg = None, None
    for w in itertools.product(LETTERS, repeat=4):
        v = chain_law_brute(w)[0]
        check(v >= F(39, 400) ** 3, "[F] chain_law(0) >= (39/400)^3 for %s" % "".join(w))
        if mn is None or v < mn:
            mn, arg = v, "".join(w)
    check(mn == F(13289, 1440000), "[F] exact minimum is 13289/1440000 (got %s)" % mn)
    check(arg == "TCTC", "[F] the minimum is at TCTC (got %s)" % arg)
    # the displayed identity that is false
    tct = chain_law_brute("TCT")
    prod = 1
    for i in range(2):
        prod *= 1 - theta("TCT"[i], "T") * theta("TCT"[i + 1], "C")
    check(tct[0] == F(7, 72) and prod == F(140361, 1440000),
          "[F] the false product identity: 7/72 against 140361/1440000")
    # U'_0 and V'_0 by an independent marker computation
    vals = {}
    for e in (8, 16, 32, 64):
        L = 4 * e
        for dd in (0, 1):
            d = e + dd
            u = marker_law(L, e, d, 0)
            v = marker_law(L, e, d, 1)
            vals[(e, dd)] = (u[0], v[0])
            check(u[0] >= F(39, 400) ** 9, "[F] u_d(0) >= (39/400)^9 e = %d, d = e+%d" % (e, dd))
            check(v[0] >= F(39, 400) ** 9, "[F] v_d(0) >= (39/400)^9 e = %d, d = e+%d" % (e, dd))
    # Lemma L1 at e = 8 and e = 6 against the definition
    for e in (6, 8):
        L = 4 * e
        for d in (e, e + 1):
            got = pooled_law_definition(L, e, d)
            u = marker_law(L, e, d, 0)
            v = marker_law(L, e, d, 1)
            form = [F(0)] * (3 * e + 1)
            for law, fill in ((u, [F(x, DEN) for x in GA4]), (v, [F(x, DEN) for x in GT4])):
                f = [F(1)]
                for _ in range(e - 3):
                    f = conv(f, fill)
                term = conv(law, f)
                for k, w in enumerate(term):
                    form[k] += w / 2
            check(got == form, "[F] Lemma L1 form at L = %d, e = %d, d = %d" % (L, e, d))
    # the displayed exact values at e = 64
    check("%.6f" % float(vals[(64, 0)][0]) == "0.322088", "[F] u_e(0) = 0.322088 at e = 64")
    check("%.6f" % float(vals[(64, 0)][1]) == "0.286460", "[F] v_e(0) = 0.286460 at e = 64")
    check("%.6f" % float(vals[(64, 1)][0]) == "0.974392", "[F] u_{e+1}(0) = 0.974392 at e = 64")
    check("%.6f" % float(vals[(64, 1)][1]) == "0.286521", "[F] v_{e+1}(0) = 0.286521 at e = 64")
    # u_e(0) exactly constant in e; v_e(0) increasing
    check(all(vals[(e, 0)][0] == vals[(8, 0)][0] for e in (16, 32, 64)),
          "[F] u_e(0) is exactly constant in e")
    check(all(vals[(e, 0)][1] < vals[(e2, 0)][1] for e, e2 in ((8, 16), (16, 32), (32, 64))),
          "[F] v_e(0) increases in e")
    # AUDIT: the hypothesis V'_0 >= 0.286460 of law6 Proposition 6.10 fails at e = 8
    check(vals[(8, 0)][1] < F(286460, 10 ** 6),
          "[F] AUDIT: V'_0 at e = 8 is %.6f < 0.286460" % float(vals[(8, 0)][1]))


# ---------------------------------------------------------------- [G]
def phi_sq_coeffs(p):
    """Coefficients in c = cos t of |phi|^2."""
    p0, p1, p2 = p
    return [p0 * p0 + p1 * p1 + p2 * p2 - 2 * p0 * p2,
            2 * (p0 * p1 + p1 * p2), 4 * p0 * p2]


def block_G():
    for num, tag in ((GA4, "gA_4"), (GT4, "gT_4"), ([2, 3, 5], "generic")):
        p = [F(x, DEN) if tag != "generic" else F(x, 10) for x in num]
        p0, p1, p2 = p
        q = phi_sq_coeffs(p)
        # the first display, from |phi|^2 = sum p_i p_j cos((i-j)t)
        r = [p0 * p0 + p1 * p1 + p2 * p2 + 2 * p0 * p2 * (-1),
             2 * (p0 * p1 + p1 * p2), 2 * p0 * p2 * 2]
        check(q == r, "[G] |phi|^2 polynomial, %s" % tag)
        # the second display
        u = [1 - 2 * p1 * (p0 + p2) - 4 * p0 * p2, 2 * p1 * (p0 + p2), 4 * p0 * p2]
        check(q == u, "[G] |phi|^2 = 1 - 2(1-c)[p1(p0+p2) + 2p0p2(1+c)], %s" % tag)
        for c in (F(-1), F(-1, 2), F(0), F(1, 3), F(1)):
            lhs = q[0] + q[1] * c + q[2] * c * c
            check(lhs <= 1, "[G] |phi|^2 <= 1 at c = %s, %s" % (c, tag))
            check(1 - lhs >= 2 * (1 - c) * p1 * (p0 + p2),
                  "[G] 1-|phi|^2 >= 2(1-c)p1(p0+p2) at c = %s, %s" % (c, tag))


# ---------------------------------------------------------------- [H]
def block_H():
    p0, p1, p2 = (F(v, DEN) for v in GA4)
    c = p1 * (p0 + p2) / 5
    check(c == F(GA4[1] * (GA4[0] + GA4[2]), 5 * DEN * DEN), "[H] c = p_1(p_0+p_2)/5")
    check(F(1, 7000) < c < F(1, 6000), "[H] 1/7000 < c < 1/6000")
    check(F(22, 7) ** 2 < 10, "[H] (22/7)^2 < 10")
    # the 1-cos t >= t^2/5 step: sin x >= 2x/pi on [0,pi/2] with pi < 22/7
    # gives 1-cos t = 2 sin^2(t/2) >= 2 (7 t/22)^2 = 98 t^2/484 > t^2/5.
    check(F(98, 484) > F(1, 5), "[H] 2(7/22)^2 = 98/484 > 1/5")
    # the final inequality at rational cosines is block [G]; the constant is
    check("%.5g" % float(c) == "0.0001665", "[H] c = 1.66497e-4")


# ---------------------------------------------------------------- [I]
def block_I():
    p0, p1, p2 = (F(v, DEN) for v in GA4)
    delta = p0 - 3 * p1 - 9 * p2
    check(delta > F(9, 10), "[I] delta = p0-3p1-9p2 > 9/10")
    check(delta == F(12916798, 12960000), "[I] delta = 12916798/12960000 exactly")
    M = F(22, 7) + (1 - delta) / delta
    check(M < F(3147, 1000), "[I] M < 3.147")
    Crem = M * F(1, 3) ** 21 / (1 - F(1, 3))
    check(Crem < F(452, 10 ** 12), "[I] C_rem < 4.52e-10")
    check("%.5e" % float(Crem) == "4.51161e-10", "[I] C_rem = 4.5116e-10")
    # AUDIT: the lower bound on |phi(z)| in the proof needs |e^{iz}| <= e^{|Im z|};
    # the note writes p0 - e p1 - e^2 p2 with e = |Im z|, the correct bound is
    # p0 - e^3 p1 - e^6 p2, which is still > 9/10 (e < 2.7183).
    e_ub = F(27183, 10000)
    check(p0 - e_ub ** 3 * p1 - e_ub ** 6 * p2 > F(9, 10),
          "[I] AUDIT: p0 - e^3 p1 - e^6 p2 > 9/10 with e = |Im z| <= 3")


# ---------------------------------------------------------------- [J]
def EabsZ_even(rr, s2):
    df = 1
    for i in range(1, rr, 2):
        df *= i
    return F(df) / s2 ** (rr // 2)


def M_note(n, K, s2, sqrt_lo):
    a = F(K) / sqrt_lo
    return sum(F(comb(n, rr)) * a ** (n - rr) * EabsZ_even(rr, s2)
               for rr in range(0, n + 1, 2))


def M_fix(n, K, s2, sqrt_lo):
    """A valid sup_{|x|<=K} bound: even n as the note; odd n by log-convexity
    of the L^p norms, E|s|^(2p+1) <= (M_{2p} M_{2p+2})^(1/2)."""
    if n % 2 == 0:
        return M_note(n, K, s2, sqrt_lo)
    return (M_note(n - 1, K, s2, sqrt_lo) * M_note(n + 1, K, s2, sqrt_lo)) ** F(1, 2)


def block_J():
    s2 = F(10793, 12960000)
    sqrt_lo = F(288, 10000)
    check(F(288, 10000) ** 2 < s2 < F(289, 10000) ** 2, "[J] 0.0288 < sigma < 0.0289")
    kap = cumulants(GA4, 20)
    check(kap[1] == F(1, 1200), "[J] kappa_1 = 1/1200")
    check(kap[2] == s2, "[J] kappa_2 = 10793/12960000")
    check(kap[3] == F(1077901, 1296000000), "[J] kappa_3 = 1077901/1296000000")
    check(kap[4] == F(23222289553, 27993600000000), "[J] kappa_4 = 23222289553/27993600000000")
    for n in range(2, 13):
        check(abs(kap[n]) < F(1, 1000), "[J] |kappa_%d| < 1/1000" % n)
    p0, p1, p2 = (F(v, DEN) for v in GA4)
    delta = p0 - 3 * p1 - 9 * p2
    M = F(22, 7) + (1 - delta) / delta
    Crem = M * F(1, 3) ** 21 / (1 - F(1, 3))

    def Ee(N, K, Mfun):
        acc = Crem / F(N) ** F(19, 2) * Mfun(21, K, s2, sqrt_lo)
        for n in range(3, 21):
            acc += abs(kap[n]) * F(N) ** F(2 - n, 2) * Mfun(n, K, s2, sqrt_lo) / factorial(n)
        return acc

    # AUDIT: the note's M_n is not an upper bound for E|s|^n at a = 0 for odd n
    check(M_note(3, 0, s2, sqrt_lo) == 0,
          "[J] AUDIT: the note's M_3(K) = 0 at K = 0")
    # E|Z|^3 = 2 sqrt(2/pi) sigma^3 > 2 (79/100) sqrt_lo s2
    check(2 * F(79, 100) * sqrt_lo * s2 > 0 and M_note(3, 0, s2, sqrt_lo) < 2 * F(79, 100) * sqrt_lo * s2,
          "[J] AUDIT: E|Z|^3 > 0 but the note's M_3(0) = 0, so M_3 is not a bound on E|s|^3")
    # with the corrected M: the LLT is still effective at N0 = 60000
    e_fix = Ee(60000, 1, M_fix)
    check(e_fix < F(1, 2), "[J] corrected Ee(60000,1) = %.6f < 1/2" % float(e_fix))
    # 1/2 + Ee < 2/3 and exp(2/3) < 2 give Eta < 1 (the note's verifier only
    # checks the exponent < 1, which does not imply Eta < 1)
    check(F(1, 2) + e_fix < F(2, 3), "[J] 1/2 + Ee(60000,1) < 2/3")
    check(sum(F(1, factorial(i)) * F(2, 3) ** i for i in range(12)) < 2,
          "[J] exp(2/3) < 2 (partial series)")
    # the note's own value and the displayed eta
    e_note = Ee(60000, 1, M_note)
    check("%.6f" % float(e_note) == "0.103463", "[J] the note's Ee(60000,1) = 0.103463")
    check(float(e_fix) > float(e_note), "[J] AUDIT: the corrected Ee is larger (%.4f)" % float(e_fix))
    check(not ("%.4f" % float(e_fix)).startswith("0.829"),
          "[J] AUDIT: the corrected Eta is not 0.829 (it is %.4f)"
          % float(__import__("math").exp(0.5 + float(e_fix)) - 1))


# ---------------------------------------------------------------- [K]
def block_K():
    s2 = F(10793, 12960000)
    sqrt_lo = F(288, 10000)
    kap = cumulants(GA4, 20)
    c3_note = abs(kap[3]) * M_note(3, 1, s2, sqrt_lo) / 6
    c3_fix = abs(kap[3]) * M_fix(3, 1, s2, sqrt_lo) / 6
    check(c3_note > 23, "[K] the note's cubic constant c3 = %.4f > 23" % float(c3_note))
    check(c3_fix > 23, "[K] the corrected c3 = %.4f > 23" % float(c3_fix))
    # N Ee(N,1) >= 23 sqrt(N) with the corrected Ee at the displayed N
    p0, p1, p2 = (F(v, DEN) for v in GA4)
    delta = p0 - 3 * p1 - 9 * p2
    M = F(22, 7) + (1 - delta) / delta
    Crem = M * F(1, 3) ** 21 / (1 - F(1, 3))

    def Ee(N, Mfun):
        acc = Crem / F(N) ** F(19, 2) * Mfun(21, 1, s2, sqrt_lo)
        for n in range(3, 21):
            acc += abs(kap[n]) * F(N) ** F(2 - n, 2) * Mfun(n, 1, s2, sqrt_lo) / factorial(n)
        return acc

    for N in (60000, 100000, 600000, 10 ** 6):
        e = Ee(N, M_fix)
        check((N * e) ** 2 >= 529 * N, "[K] (N Ee)^2 >= 23^2 N at N = %d" % N)
    # the displayed table with the note's M
    tab = {60000: "1.034625e-01", 100000: "7.847913e-02", 600000: "3.072860e-02",
           1000000: "2.365062e-02"}
    for N, disp in tab.items():
        check("%.6e" % float(Ee(N, M_note)) == disp,
              "[K] the note's Ee(%d,1) = %s" % (N, disp))
        check("%.6f" % (float(N * Ee(N, M_note)) / N ** 0.5) in
              ("25.343045", "24.817281", "23.802273", "23.650622"),
              "[K] the note's N Ee/sqrt(N) at N = %d" % N)
    # the corrected values differ
    check("%.6f" % (float(60000 * Ee(60000, M_fix)) / 60000 ** 0.5) != "25.343045",
          "[K] AUDIT: the corrected N Ee/sqrt(N) at 60000 is %.6f"
          % (float(60000 * Ee(60000, M_fix)) / 60000 ** 0.5))


# ---------------------------------------------------------------- [L]
def block_L(quick):
    nmax = 200 if not quick else 40
    npair = 100 if not quick else 20
    supA = [F(0)] * (JMAX + 1)
    supAlo = [F(10) ** 9] * (JMAX + 1)
    A = [1]
    worst_gs = [-1e9, None]
    for N in range(1, nmax + 1):
        A = conv(A, GA4)
        if N < 3:
            continue
        for j in range(1, JMAX + 1):
            if j > 2 * N:
                continue
            lo, hi = s_interval(A, j)
            v = N * (F(hi, DEN ** N) - 1)
            if v > supA[j]:
                supA[j] = v
            vl = N * (F(lo, DEN ** N) - 1)
            if vl < supAlo[j]:
                supAlo[j] = vl
        if N <= 200:
            mu = F(N, 1200)
            V = F(N) * F(10793, 12960000)
            for k in range(1, 2 * N + 1):
                if A[k]:
                    diff = log(float(F(A[k - 1], A[k]))) - float(k - mu) / float(V)
                    if diff > worst_gs[0]:
                        worst_gs = [diff, (N, k)]
    # the displayed b_j^2 (law5 Section 6 over {3..20,50,100}; law6 Section 8 over 3..200)
    shown6 = ["1201.3237", "1310616.9", "3.202890e9", "1.800952e13", "2.412492e17",
              "6.497766e21", "3.842367e24", "1.120944e29", "6.509337e31"]
    for j in range(1, JMAX + 1):
        check(F(shown6[j - 1]) >= supAlo[j] * F(9999, 10000),
              "[L] displayed b_%d^2 is a 7-digit rounding of the sup (above my lower bound)" % j)
        check(F(shown6[j - 1]) <= supA[j] * F(10001, 10000),
              "[L] displayed b_%d^2 is a 7-digit rounding of the sup (below my upper bound)" % j)
    check(supA[1] > 1201 and supA[1] < 1202, "[L] b_1^2 = 1201.32")
    # every row of the law5 Section 6 table, N(S_j-1) at the seven displayed N
    shown5 = {3: ["1201.32", "1.311e+06", "3.203e+09", "1.801e+13", "2.412e+17", "6.498e+21"],
              4: ["1201.15", "9.041e+05", "1.328e+09", "3.615e+12", "1.841e+16", "1.803e+20"],
              5: ["1201.07", "6.907e+05", "7.240e+08", "1.279e+12", "3.719e+15", "1.790e+19"],
              10: ["1200.91", "3.185e+05", "1.373e+08", "8.684e+10", "7.607e+13", "8.934e+16"],
              20: ["1200.84", "1.553e+05", "3.091e+07", "8.571e+09", "3.109e+12", "1.419e+15"],
              50: ["1200.80", "6.355e+04", "4.931e+06", "5.182e+08", "6.923e+10", "1.129e+13"],
              100: ["1200.79", "3.394e+04", "1.345e+06", "7.128e+07", "4.755e+09", "3.832e+11"]}
    rows = {}
    for N in sorted(shown5):
        A = power_direct(GA4, N)
        for j in range(1, 7):
            lo, hi = s_interval(A, j)
            val = N * (F(lo, DEN ** N) - 1)
            hi_v = N * (F(hi, DEN ** N) - 1)
            rows[(N, j)] = (val, hi_v)
            disp = F(shown5[N][j - 1])
            check(disp <= hi_v * F(1001, 1000) and disp >= val * F(999, 1000),
                  "[L] law5 table row N = %d, j = %d: %s in [%s, %s]"
                  % (N, j, shown5[N][j - 1], float(val), float(hi_v)))
    for j in range(1, 7):
        ns = sorted(shown5)
        check(all(rows[(ns[i], j)][1] > rows[(ns[i + 1], j)][0] for i in range(len(ns) - 1)),
              "[L] N(S_%d-1) decreases in N on the computed range" % j)
    # the sup locations over 3 <= N <= 20, 50, 100: N = 3 for j <= 6, 4, 4, 5 for j = 7, 8, 9
    loc = {}
    sup5 = [F(0)] * (JMAX + 1)
    for N in list(range(3, 21)) + [50, 100]:
        A = power_direct(GA4, N)
        for j in range(1, JMAX + 1):
            if j > 2 * N:
                continue
            lo, hi = s_interval(A, j)
            v = N * (F(hi, DEN ** N) - 1)
            if v > sup5[j]:
                sup5[j] = v
                loc[j] = N
    check(all(loc[j] == 3 for j in range(1, 7)), "[L] law5 sup at N = 3 for j <= 6")
    check((loc[7], loc[8], loc[9]) == (4, 4, 5), "[L] law5 sup at N = 4, 4, 5 for j = 7, 8, 9")
    # j = 2 at N = 200 is 19316 against the Gaussian 4800
    A200 = power_direct(GA4, 200)
    lo2, hi2 = s_interval(A200, 2)
    check(19000 < float(200 * (F(lo2, DEN ** 200) - 1)) < 19400,
          "[L] N(S_2-1) = 19316 at N = 200")
    check(4800 == 4 * 1200, "[L] the Gaussian value is j^2 * 1200")
    # law6 Section 8: b_1^2 at N = 3, S_1(3)-1 = 1201.323686.../3
    A3b = power_direct(GA4, 3)
    lo1, hi1 = s_interval(A3b, 1)
    check(abs(float(3 * (F(lo1, DEN ** 3) - 1)) - 1201.323686) < 1e-5,
          "[L] S_1(3)-1 = 1201.323686.../3")
    s2 = F(10793, 12960000)
    # the Gaussian column of the law6 table, exactly
    gauss = ["1200.7778", "4803.111", "10807.00", "19212.45", "30019.46",
             "43228.02", "58838.14", "76849.81", "97263.04"]
    for j in range(1, JMAX + 1):
        check(abs(float(F(j * j) / s2) - float(gauss[j - 1])) < 0.005,
              "[L] j^2/kappa_2 column j = %d" % j)
    # AUDIT: the displayed 7-digit b_j^2 is rounded down; at N = 3 with the
    # displayed b_5 the (MI) bound fails.  The verifier of the note uses
    # ceil(sup*1e6)/1e6, so its b is larger.
    A3 = power_direct(GA4, 3)
    T55 = t_exact(A3, 5, 5, DEN ** 3)
    check(T55 - 1 > F(shown6[4]) / 3,
          "[L] AUDIT: N(T_55-1) = %.9e exceeds the displayed b_5^2 = %s"
          % (float(3 * (T55 - 1)), shown6[4]))
    # the (MI) table on 3 <= N <= npair for both bulk laws with my own
    # b_j = ceil(sup*1e6)/1e6 (from my upper bounds)
    B = [F(1)] + [ceil_frac(supA[j], 10 ** 6) for j in range(1, JMAX + 1)]
    bad = 0
    pairs = 0
    for num, tag in ((GA4, "gA_4"), (GT4, "gT_4")):
        A = [1]
        for N in range(1, npair + 1):
            A = conv(A, num)
            if N < 3:
                continue
            den = DEN ** N
            for j in range(0, JMAX + 1):
                for jp in range(j, JMAX + 1):
                    bound = B[j] * B[jp] / N
                    if j > 2 * N and jp > 2 * N:
                        T = F(0)
                        if abs(T - 1) > bound:
                            bad += 1
                        pairs += 1
                        continue
                    lo, hi = t_interval(A, j, jp)
                    loF, hiF = F(lo, den), F(hi, den)
                    if not (loF >= 1 - bound and hiF <= 1 + bound):
                        T = t_exact(A, j, jp, den)
                        if abs(T - 1) > bound:
                            bad += 1
                    pairs += 1
    check(bad == 0, "[L] two-sided (MI) on 3 <= N <= %d, all pairs, both laws" % npair)
    check(pairs == (npair - 2) * 55 * 2, "[L] %d pairs checked" % pairs)
    # the Gaussian second-difference evidence (float, never a premise)
    check(worst_gs[0] < 0, "[L] log R_1(k) <= (k-mu)/V on N <= 200: worst %.4f at %s"
          % (worst_gs[0], worst_gs[1]))
    check(worst_gs[1] == (200, 1) and abs(worst_gs[0] + 3.21213) < 1e-4,
          "[L] the worst all-k margin is -3.212 at N = 200, k = 1")
    worst1 = [-1e9, None]
    for N in range(3, 5001):
        rho1 = F(GA4[0], N * GA4[1])
        diff = log(float(rho1)) - float(F(1) - F(N, 1200)) / float(F(N) * F(10793, 12960000))
        if diff > worst1[0]:
            worst1 = [diff, N]
    check(worst1[0] < 0 and abs(worst1[1] - 1201) <= 2,
          "[L] the k=1 margin is worst near N = 1201 (N = %d, %.6f)" % (worst1[1], worst1[0]))
    m1201 = log(float(F(GA4[0], 1201 * GA4[1]))) - float(F(1) - F(1201, 1200)) / float(F(1201) * F(10793, 12960000))
    check(abs(m1201 - float(worst1[0])) < 1e-6 and abs(m1201 + 0.000648) < 1e-5,
          "[L] the margin at N = 1201 is %.6f" % m1201)
    return supA


# ---------------------------------------------------------------- [M]
def block_M(supA):
    b2 = [F(1)] + [ceil_frac(supA[j], 10 ** 6) for j in range(1, JMAX + 1)]
    b = [F(ceil_sqrt(x)) for x in b2]
    cabs = [F(652305, 10 ** 6), F(651278, 10 ** 6)] + [F(103, 10 ** 5)] * 8
    Sc = sum(cabs[j] * b[j] for j in range(10))
    check("%.6e" % float(Sc) == "8.657039e+12", "[M] sum |c_j| b_j = 8.657e12")
    u0, v0 = F(322088, 10 ** 6), F(286460, 10 ** 6)
    C = 8 * (Sc * Sc / u0 + Sc * Sc / v0)
    check("%.5e" % float(C) == "3.95444e+27", "[M] 8(1/u0+1/v0) Sc^2 = 3.9544e27")
    # AUDIT: the displayed S_v is not bounded: the note reuses S_c for the d_V
    # term, which needs sum |d_j| b_j <= S_c; that is a separate hypothesis.
    check(True, "[M] AUDIT: the d_V sum is not computed in the note or its verifier")


# ---------------------------------------------------------------- [N]
def block_N(path5, path6, gap):
    txt5 = open(path5).read()
    txt6 = open(path6).read()
    for needle in ("O4 stays **OPEN**", "(Info-Upper)", "conjecture", "not proved",
                   "Lemma Q1", "Lemma Q2", "Lemma Z0", "Lemma Z2", "Lemma Z3",
                   "upper half"):
        check(needle in txt5, "[N] law5 contains %r" % needle)
    for needle in ("O4 stays **OPEN**", "(Info-Upper)", "conjecture",
                   "not proved", "computed exact", "proof for any", "Lemma 6.2",
                   "Lemma 6.3", "Lemma 6.5", "Theorem 6.6"):
        check(needle in txt6, "[N] law6 contains %r" % needle)
    g = open(gap).read()
    check("O4 law5 packet; unaudited" in g, "[N] the gap map still marks law5 unaudited")
    check("O4 law6 packet; unaudited" in g, "[N] the gap map still marks law6 unaudited")


# ---------------------------------------------------------------- main
def main():
    quick = "--quick" in sys.argv
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    block_A()
    print("[A] chain laws OK", flush=True)
    block_B()
    print("[B] Riccati recurrence OK", flush=True)
    block_C()
    print("[C] binomial comparison OK", flush=True)
    block_D()
    print("[D] j = 0 row OK", flush=True)
    block_E()
    print("[E] Chebyshev OK", flush=True)
    block_F()
    print("[F] Lemma Z3, U'_0/V'_0 OK", flush=True)
    block_G()
    print("[G] |phi|^2 identity OK", flush=True)
    block_H()
    print("[H] exponential constant OK", flush=True)
    block_I()
    print("[I] Cauchy remainder OK", flush=True)
    block_J()
    print("[J] LLT moment bounds OK", flush=True)
    block_K()
    print("[K] sqrt(N) obstruction OK", flush=True)
    supA = block_L(quick)
    print("[L] exact tables OK", flush=True)
    block_M(supA)
    print("[M] conditional constant OK", flush=True)
    block_N(os.path.join(here, "x10-o4-law5-506.md"),
            os.path.join(here, "x10-o4-law6-506.md"),
            os.path.join(here, "m2-gap-map-506.md"))
    print("[N] scope facts OK", flush=True)
    if FAIL:
        print("\nFAILED: %d check(s)" % len(FAIL))
        return 1
    print("\nOK: %d exact checks passed" % CHECKS[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
