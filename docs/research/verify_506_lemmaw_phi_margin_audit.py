#!/usr/bin/env python3
"""Independent audit verifier for docs/research/lemmaw-phi-margin-506.md
(#506 milestone 2, leaf O7).

Written for the audit review lemmaw-phi-margin-506-review.md; no code is
shared with the packet verifier verify_506_lemmaw_phi_margin.py.  Standard
library only; exact integers and Fractions; no randomness; no floating
point in any decision.

Blocks (each check recomputes the claim from its definition):

  [A] Definitions and the Phi_d table.  P_d(k) from the double binomial
      sum (match/mismatch positions), Phi_d = (59/56)^L sum_{k>K} P_d(k)
      (-1/59)^k by two independent formulas; the full alternating sum at
      z = -1/59; the K_L = 0 closed forms; identity (ID); |Phi_d| <= eta_L.
  [B] Theorem T1.  Four-word spectrum difference, distance quadruples,
      tested margins, closed forms V0/V1, all-window maxima over
      (D,alpha,gamma), word-type brute force, monotonicity and the note's
      table, the L >= 21 crossover.
  [C] Theorem T2.  Ratio bound (Lemma 4.1), Chernoff (Lemma 4.2), the
      rational case-split arithmetic, and a full exact scan of
      max_d |a_d| at L = 5000 in the integer scaled form
      a_d = -T_d/(20^{L-d} 60^d), d >= 1.
  [D] Theorem T3.  n_L <= 5121 max(C0,1) L^5, the L0(C0) sufficient
      chain with rational logarithm bounds, L_D(C0) >= L0(C0), the
      constant C_* = 182080000/33 (and the packet's displayed
      40000*5121*8/33 is 9 C_* > 10^7), and a concrete threshold
      comparison at L = 10^6.
  [E] Blind pairs.  2^{L-2} > 2L+12 for L >= 8; near-event arithmetic at
      own B; the corrected non-decision inequality (threshold upper bound
      from the J3 lower bound on n, not the J5 upper bound).
"""

from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb, isqrt

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# --------------------------------------------------------------- definitions
def eta(L):
    """eta_L = (59/56)^L 59^{-(K_L+1)}, K_L = floor(L/25)."""
    return F(59, 56) ** L / F(59) ** (L // 25 + 1)


def pd(k, L, d):
    """P_d(k) = Pr[Bin(L-d,1/20) + Bin(d,59/60) = k], exact double sum."""
    if k < 0 or k > L:
        return F(0)
    total = F(0)
    for j in range(max(0, k - (L - d)), min(d, k) + 1):
        total += (comb(d, j) * comb(L - d, k - j)
                  * F(59, 60) ** j * F(1, 60) ** (d - j)
                  * F(1, 20) ** (k - j) * F(19, 20) ** (L - d - k + j))
    return total


def pd_int_num(k, L, d):
    """Integer numerator of P_d(k) over 3^d 20^L (same law, scaled form)."""
    if k < 0 or k > L:
        return 0
    num = 0
    for j in range(max(0, k - (L - d)), min(d, k) + 1):
        num += (comb(d, j) * comb(L - d, k - j)
                * 59 ** j * 19 ** (L - d - k + j))
    return num


def phi_pmf(L, d):
    """Phi_d by the defining truncated tail with P_d from the double sum.

    With P_d(k) = num(k)/(3^d 20^L),
    Phi_d = sum_{k>K} num(k) (-1)^k 59^{L-k} / (56^L 3^d 20^L).
    """
    K = L // 25
    S = sum((-1) ** k * pd_int_num(k, L, d) * 59 ** (L - k)
            for k in range(K + 1, L + 1))
    return F(S, 56 ** L * 3 ** d * 20 ** L)


def phi_poly(L, d):
    """Phi_d from the integer coefficient polynomial (19+z)^{L-d}(1+59z)^d."""
    coeffs = [1]
    for _ in range(L - d):
        nxt = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] += 19 * c
            nxt[i + 1] += c
        coeffs = nxt
    for _ in range(d):
        nxt = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] += c
            nxt[i + 1] += 59 * c
        coeffs = nxt
    K = L // 25
    total = F(0)
    for k in range(K + 1, L + 1):
        total += coeffs[k] * F(-1, 59) ** k
    return F(59, 56) ** L * total / F(20 ** (L - d) * 60 ** d)


def cyclic_windows(x, L):
    h = len(x)
    return ["".join(x[(i + t) % h] for t in range(L)) for i in range(h)]


def spec(x, L):
    return Counter(cyclic_windows(x, L))


def hamming(a, b):
    return sum(1 for p, q in zip(a, b) if p != q)


def phi_word(x, w):
    L = len(w)
    h = len(x)
    counts = Counter(hamming(v, w) for v in cyclic_windows(x, L))
    return sum(c * phi_pmf(L, d) for d, c in counts.items()) / h


def delta(S, g, w):
    return phi_word(g, w) - phi_word(S, w)


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def sqrt_frac_bounds(x, scale=10 ** 7):
    """Rational lo <= sqrt(x) <= hi for a nonnegative Fraction x."""
    root = isqrt(x.numerator * x.denominator * scale * scale)
    return F(root, x.denominator * scale), F(root + 1, x.denominator * scale)


def bernstein_bounds(n, nT):
    """Rational lo/hi for (s_H(n) + s_B(n,nT)) / eta_L (R-CH-1 quantiles).

    lo bounds s_H/eta from below, hi bounds (s_H+s_B)/eta from above,
    from ln 64 in [33/8, 42/10] and ln nT <= ln 64 + bitlen(nT) ln 2.
    """
    ln64_hi, ln64_lo = F(42, 10), F(33, 8)
    lnT_hi = ln64_hi + F(7, 10) * nT.bit_length()
    _, s64hi = sqrt_frac_bounds(ln64_hi)
    _, sThi = sqrt_frac_bounds(lnT_hi)
    s64lo, _ = sqrt_frac_bounds(ln64_lo)
    snlo, snhi = sqrt_frac_bounds(F(n))
    return 3 * s64lo / snhi, 3 * (s64hi + sThi) / snlo


# --------------------------------------------------------------------- [A]
def block_A():
    for L in range(2, 25):
        for d in range(L + 1):
            check(phi_pmf(L, d) == phi_poly(L, d),
                  "Phi_d: pmf tail and polynomial expansion agree")
    for L in range(2, 25):
        beta = F(1121, 1120) ** L
        check(phi_pmf(L, 0) == 1 - beta, "K_L=0: Phi_0 = 1 - beta")
        for d in range(1, L + 1):
            check(phi_pmf(L, d) == -beta / 57 ** d,
                  "K_L=0: Phi_d = -beta 57^{-d}")
    for L in list(range(2, 25)) + [25, 26, 27, 30, 40, 50, 60, 75]:
        K = L // 25
        lhs = sum((-1) ** d * comb(L, d) * phi_pmf(L, d)
                  for d in range(L + 1))
        rhs = F(59, 60) ** L * sum(F(comb(L, k), 59 ** k)
                                  for k in range(K + 1, L + 1))
        check(lhs == rhs, "identity (ID) at L")
    for L in list(range(2, 25)) + [25, 26, 30, 40]:
        for d in range(L + 1):
            full = sum(pd(k, L, d) * F(-1, 59) ** k for k in range(L + 1))
            check(full == ((F(56, 59) ** L) if d == 0 else F(0)),
                  "full alternating sum at z=-1/59 (Lemma 2.4)")
    for L in list(range(2, 25)) + [25, 30, 40, 50, 60]:
        for d in range(L + 1):
            check(abs(phi_pmf(L, d)) <= eta(L),
                  "|Phi_d| <= eta_L (so |a_d| <= 1)")


# --------------------------------------------------------------------- [B]
def block_B():
    for L in range(2, 25):
        S, g = two_run(L)
        u = F(1, 2 * L + 12)
        cs, cg = spec(S, L), spec(g, L)
        diff = {v: F(cg.get(v, 0), len(g)) - F(cs.get(v, 0), len(S))
                for v in set(cs) | set(cg)}
        diff = {v: c for v, c in diff.items() if c}
        expected = {"A" * L: u,
                    "C" + "A" * (L - 2) + "C": u,
                    "C" + "A" * (L - 1): -u,
                    "A" * (L - 1) + "C": -u}
        check(diff == expected, "four-word spectrum difference at L")
        supp_g = set(cg)
        check(len(supp_g) == L + 2, "|supp(p_g)| = L+2")
        Ph = [phi_pmf(L, d) for d in range(4)]
        V = Ph[0] + Ph[2] - 2 * Ph[1]
        W = Ph[1] + Ph[3] - 2 * Ph[2] if L >= 3 else None
        # Delta via the four-word expression must equal the direct margin
        for w in supp_g:
            direct = delta(S, g, w)
            expr = u * (Ph[hamming(w, "A" * L)]
                        + Ph[hamming(w, "C" + "A" * (L - 2) + "C")]
                        - Ph[hamming(w, "C" + "A" * (L - 1))]
                        - Ph[hamming(w, "A" * (L - 1) + "C")])
            check(direct == expr, "tested margin = four-word expression")
        vals = [delta(S, g, w) for w in supp_g]
        cands = [V, -V] + ([W] if W is not None else [])
        check(max(vals) == u * max(cands), "tested max formula")
        check(min(vals) == u * min(cands), "tested min formula")
        # distance quadruples of the five window types
        words = ["A" * L, "C" + "A" * (L - 2) + "C", "C" + "A" * (L - 1),
                 "A" * (L - 1) + "C"]
        quads = [tuple(hamming(w, z) for z in words) for w in words]
        check(quads[0] == (0, 2, 1, 1), "(0,2,1,1) at A^L")
        check(quads[1] == (2, 0, 1, 1), "(2,0,1,1) at CA^{L-2}C")
        check(quads[2] == (1, 1, 0, 2), "(1,1,0,2) at CA^{L-1}")
        check(quads[3] == (1, 1, 2, 0), "(1,1,2,0) at A^{L-1}C")
        for a in range(1, L - 1):
            w = "A" * a + "C" + "A" * (L - 1 - a)
            quad = tuple(hamming(w, z) for z in words)
            check(quad == (1, 3, 2, 2), "(1,3,2,2) at middle single-C window")
        # K_L = 0 closed forms
        beta = F(1121, 1120) ** L
        Vall = [1 - beta] + [-beta / 57 ** d for d in range(1, L + 1)]
        V0 = 1 - beta * F(56, 57) ** 2
        V1 = beta * F(1, 57) * F(56, 57) ** 2
        check(V0 == Vall[0] + Vall[2] - 2 * Vall[1], "V = V0 identity")
        if W is not None:
            check(W == -V1, "W = -V1")
        # all-window maximum by (D,alpha,gamma) enumeration
        best = worst = None
        for D in range(L + 1):
            for al in (-1, 0, 1):
                for ga in (-1, 0, 1):
                    lo = (0 if al == 1 else 1) + (0 if ga == 1 else 1)
                    if L >= 3:
                        if D < lo:
                            continue
                    elif D != lo:
                        continue
                    idx = (D, D + al + ga, D + ga, D + al)
                    if min(idx) < 0 or max(idx) > L:
                        continue
                    val = u * (Vall[idx[0]] + Vall[idx[1]]
                               - Vall[idx[2]] - Vall[idx[3]])
                    best = val if best is None or val > best else best
                    worst = val if worst is None or val < worst else worst
        check(best == u * max(V0, V1), "all-window max closed form")
        check(worst == -u * max(V0, V1), "all-window min closed form")
        # V0 > 0 for L <= 24 and V1 > V0 exactly for L >= 21
        check(V0 > 0, "V0 > 0 for L <= 24")
        check((V1 > V0) == (L >= 21), "V1 > V0 iff L >= 21")
    # word-type brute force {A,C,other}^L, L = 2..8
    for L in range(2, 9):
        S, g = two_run(L)
        cs, cg = spec(S, L), spec(g, L)
        diff = {v: F(cg.get(v, 0), len(g)) - F(cs.get(v, 0), len(S))
                for v in set(cs) | set(cg)}
        diff = {v: c for v, c in diff.items() if c}
        beta = F(1121, 1120) ** L
        target = F(1, 2 * L + 12) * max(
            1 - beta * F(56, 57) ** 2, beta * F(1, 57) * F(56, 57) ** 2)
        best = worst = None
        for pat in product("ACX", repeat=L):
            w = "".join(pat)
            val = sum(c * phi_pmf(L, hamming(v, w)) for v, c in diff.items())
            best = val if best is None or val > best else best
            worst = val if worst is None or val < worst else worst
        check(best == target, "word-type brute max")
        check(worst == -target, "word-type brute min")
    # the margin exceeds the threshold upper bound by >= 15 at L = 24, C0 = 1
    L = 24
    nL = 4 * (2 * L + 12) ** 4 * (2 * L + 15)
    _, s_up = bernstein_bounds(nL, L + 2)
    S, g = two_run(L)
    dt = max(delta(S, g, w) for w in spec(g, L)) / eta(L)
    check(dt >= 15 * s_up, "L=24, C0=1 margin >= 15 times s_up")
    # order-2 pair: named windows and negated all-window minimum
    S2, g2 = "AACACC", "AACCAC"
    for L2 in (4, 5):
        allw = ["".join(t) for t in product("ACGT", repeat=L2)]
        vals = [delta(S2, g2, w) for w in allw]
        da, dn = max(vals), min(vals)
        check(dn == -da, "order-2 all-window min = -max")
        if L2 == 4:
            check(delta(S2, g2, "AACC") == da, "order-2 L=4 max at AACC")
        else:
            check(delta(S2, g2, "AACCA")
                  == max(delta(S2, g2, w) for w in spec(g2, 5)),
                  "order-2 L=5 tested max at AACCA")
            check(delta(S2, g2, "CAGCA") == da, "order-2 L=5 max at CAGCA")
    # V0 changes sign between L = 24 and L = 40 (crossover ~ 39.66)
    beta24, beta40 = F(1121, 1120) ** 24, F(1121, 1120) ** 40
    check(1 - beta24 * F(56, 57) ** 2 > 0, "V0 > 0 at L=24")
    check(1 - beta40 * F(56, 57) ** 2 < 0, "V0 < 0 at L=40")
    for L in (25, 26, 30, 40, 50, 60):
        S, g = two_run(L)
        u = F(1, 2 * L + 12)
        Ph = [phi_pmf(L, d) for d in range(4)]
        V = Ph[0] + Ph[2] - 2 * Ph[1]
        W = Ph[1] + Ph[3] - 2 * Ph[2]
        vals = [delta(S, g, w) for w in spec(g, L)]
        check(max(vals) == u * max(V, -V, W), "general-L tested max")
        check(min(vals) == u * min(V, -V, W), "general-L tested min")
    # monotonicity and the table of Section 5 (exact decimal midpoint test)
    prev = None
    table = {2: "0.109812", 4: "0.075007", 6: "0.053200", 8: "0.038674",
             10: "0.028586", 12: "0.021367", 14: "0.016086", 16: "0.012159",
             18: "0.009200", 20: "0.006951", 21: "0.006033", 22: "0.005228",
             23: "0.004522", 24: "0.003902"}
    allw = {21: "0.006301", 22: "0.005772", 23: "0.005294", 24: "0.004862"}
    for L in range(2, 25):
        S, g = two_run(L)
        val = max(delta(S, g, w) for w in spec(g, L)) / eta(L)
        if prev is not None:
            check(val < prev, "tested max decreases in L")
        prev = val
        if L in table:
            shown = F(table[L])
            check(abs(val - shown) <= F(1, 2 * 10 ** 6),
                  "table tested maximum rounds to the note's value")
        if L in allw:
            beta = F(1121, 1120) ** L
            V0 = 1 - beta * F(56, 57) ** 2
            V1 = beta * F(1, 57) * F(56, 57) ** 2
            check(abs(F(1, 2 * L + 12) * max(V0, V1) / eta(L) - F(allw[L]))
                  <= F(1, 2 * 10 ** 6),
                  "table all-window maximum rounds to the note's value")


# --------------------------------------------------------------------- [C]
def block_C():
    # Lemma 4.1 ratio bound (integer scaled form, P_d = num/(3^d 20^L)):
    # 19 (k+1) num(k+1) <= (L-k+1121 d) num(k)
    for L in range(2, 41):
        for d in range(L + 1):
            for k in range(L):
                nk = pd_int_num(k, L, d)
                if nk == 0:
                    continue
                check(19 * (k + 1) * pd_int_num(k + 1, L, d)
                      <= (L - k + 1121 * d) * nk,
                      "ratio bound (Lemma 4.1)")
    # Lemma 4.2: P_d(K+1) <= (119/120)^L (the exact intermediate)
    for L in range(2, 121):
        K = L // 25
        for d in range(L + 1):
            num = pd_int_num(K + 1, L, d)
            check(num * 120 ** L <= 119 ** L * 3 ** d * 20 ** L,
                  "Chernoff intermediate P_d(K+1) <= (119/120)^L")
    # the exponentials behind Lemma 4.2 and Lemma 4.3
    check(F(6, 5) ** 5 <= F(65, 24), "(6/5)^5 <= 65/24 <= e")
    check(600 * 120 ** 120 >= 1631 * 119 ** 120, "ln(120/119) >= 1/120")
    check(F(25, 1121) + F(25, 28) <= F(23, 25), "case-1 tail ratio <= 23/25")
    check(F(409, 2500) - F(27, 28) * F(63, 1250) - F(17, 5) / 28
          == F(-9, 1400), "case-2 exponent coefficient = -9/1400")
    check(F(409, 100) < 30 <= F(173 * 5000, 28000),
          "case-2 final comparison at L >= 5000")
    # case-1 ratio bound instances at L = 5000: P(k+1) <= (23/25) 59 P(k)
    L = 5000
    K = L // 25
    for d in (0, 1, 10, 100, K, L // 28):
        for k in range(K + 1, K + 6):
            check(25 * pd_int_num(k + 1, L, d)
                  <= 23 * 59 * pd_int_num(k, L, d),
                  "case-1 geometric ratio at L=5000")
    # full exact scan in the scaled integer form:
    # for d >= 1, a_d = -T_d / (20^{L-d} 60^d),
    # T_d = sum_{k<=K} N_d(k) (-1)^k 59^{K+1-k},
    # N_d = coefficients of (19+z)^{L-d}(1+59z)^d.
    def scaled_scan(L):
        K = L // 25
        p59 = [1] * (K + 2)
        for k in range(1, K + 2):
            p59[k] = p59[k - 1] * 59
        N = [comb(L, k) * 19 ** (L - k) for k in range(K + 1)]

        def advance(N):
            quot = [0] * (K + 1)
            carry = 0
            for k in range(K + 1):
                carry = (N[k] - carry) // 19
                quot[k] = carry
            nxt = [0] * (K + 1)
            for k in range(K + 1):
                nxt[k] += quot[k]
                if k + 1 <= K:
                    nxt[k + 1] += 59 * quot[k]
            return nxt

        N = advance(N)  # N_1
        worst = F(0)
        for d in range(1, L + 1):
            T = sum((-1) ** k * N[k] * p59[K + 1 - k] for k in range(K + 1))
            val = F(abs(T), 20 ** (L - d) * 60 ** d)
            if val > worst:
                worst = val
            if d == L:
                break
            N = advance(N)
        S0 = sum(pd(k, L, 0) * F(-1, 59) ** k for k in range(K + 1))
        a0 = abs(F(59) ** (K + 1) * (F(56, 59) ** L - S0))
        return max(worst, a0)

    # cross-check the scaled scan against the direct Phi at L = 24
    direct = max(abs(phi_pmf(24, d)) / eta(24) for d in range(25))
    check(scaled_scan(24) == direct, "scaled scan agrees with Phi/eta at L=24")
    worst = scaled_scan(5000)
    # 100 e^{-5/4} >= 200/7 because e^{5/4} <= 7/2: with e <= 1631/600
    # this is 16 * 1631^5 <= 2401 * 600^5.
    check(16 * 1631 ** 5 <= 2401 * 600 ** 5, "e^{5/4} <= 7/2")
    check(worst <= F(1, 100),
          "max_d |a_d| <= 1/100 at L=5000 (implies T2 at L=5000)")
    check(F(1, 100) <= F(200, 7) <= 100 * F(2, 7),
          "200/7 <= 100 e^{-5/4} chain")
    # one direct pair/window instance at L = 5000: the two-run pair at
    # w = A^L has Delta = u_L V, V = Phi_0 + Phi_2 - 2 Phi_1; the
    # universal bound (UB) says |Delta| <= 200 eta_L e^{-L/4000}, and
    # 100 e^{-5/4} >= 200/7, so |Delta| <= (200/7) eta_L is a rigorous
    # consequence of the bound and is what we check.  (a_d from the
    # k <= K complement, valid since the full alternating sum is
    # (56/59)^L at d = 0 and 0 else; it is cross-checked at L = 24.)
    L = 5000
    K = L // 25
    a = []
    for d in (0, 1, 2):
        T = sum((-1) ** k * pd_int_num(k, L, d) * 59 ** (K + 1 - k)
                for k in range(K + 1))
        if d == 0:
            p = 59 ** (L - K - 1)
            a.append(F(56 ** L * 20 ** L - T * p, 20 ** L * p))
        else:
            a.append(F(-T, 3 ** d * 20 ** L))
    u = F(1, 2 * L + 12)
    check(abs(u * (a[0] + a[2] - 2 * a[1])) <= F(200, 7),
          "two-run margin at L=5000 within (200/7) eta_L")


# --------------------------------------------------------------------- [D]
def block_D():
    ln10_up = F(231, 100)
    ln2_up = F(7, 10)
    ln2_lo = F(69, 100)
    grid = {1: F(0), 10 ** 6: 6 * ln10_up,
            8 * 10 ** 13: 3 * ln2_up + 13 * ln10_up}
    for C0, lnM_up in grid.items():
        M = max(C0, 1)
        LD = 163872 * 5040 * 1250 ** 7 * M
        L0v = F(10 ** 6) * (1 + lnM_up)
        check(F(LD) >= L0v, "L_D(C0) >= L0(C0)")
        check(F(LD) >= 5000, "L_D(C0) >= 5000")
        # f(L) = L/2000 - 5 ln L is increasing for L >= 10000 (1/2000 >=
        # 5/L there), so for every L >= 10^6 >= L0 it suffices that
        # f(10^6) >= 1617/100 + ln M; f(10^6) >= 500 - 5*(6 ln 10).
        check(F(10 ** 6) >= 10000, "L >= 10^6 is in the increasing range")
        check(F(1, 2000) >= F(5, 10 ** 6), "f increasing at L >= 10^6")
        lnL6_up = 6 * ln10_up
        check(F(500) - 5 * lnL6_up >= F(1617, 100) + lnM_up,
              "f(10^6) >= 1617/100 + ln M")
        check(F(8547, 100) + 6 * lnM_up <= 500 + 500 * lnM_up,
              "1617/100 + lnM + 5(1386/100+lnM) <= 500+500 lnM")
        # n_L <= 5121 max(C0,1) L^5 for L = 10..400
        for L in range(10, 401):
            nL = 4 * C0 * (2 * L + 12) ** 4 * (2 * L + 15)
            check(F(nL) <= 5121 * M * L ** 5, "n_L <= 5121 M L^5")
    # (T-D) threshold arithmetic: 8 * 20484 = 163872
    check(8 * 20484 == 163872, "8*20484 = 163872 (T-D threshold)")
    # e^{231/100} >= 10 from e >= E20 >= 2718/1000
    check(2718 ** 231 >= 10 ** 100 * 1000 ** 231, "e^{231/100} >= 10")
    # C_* = 182080000/33 <= 10^7, and the packet's displayed form is 9 C_*
    check(F(182080000, 33) <= 10 ** 7, "C_* = 182080000/33 <= 10^7")
    check(40000 * 5121 * 8 == 9 * 182080000,
          "40000*5121*8/33 = 9 * (182080000/33)")
    check(F(40000 * 5121 * 8, 33) > 10 ** 7,
          "the as-written constant 40000*5121*8/33 is > 10^7")
    # concrete threshold comparison at L = 10^6, C0 = 1
    L = 10 ** 6
    nbound = 5121 * L ** 5
    sq_lo, _ = sqrt_frac_bounds(F(33, 8) / nbound)
    threshold_lo = 3 * sq_lo
    check(F(200, 2 ** 250) < threshold_lo,
          "200 e^{-L/4000} < 3 sqrt((33/8)/(5121 L^5)) at L=10^6")


# --------------------------------------------------------------------- [E]
def block_E():
    for L in range(8, 41):
        check(2 ** (L - 2) > 2 * L + 12, "2^{L-2} > B_L")
    check(2 * (2 ** 6 - (2 * 8 + 12)) + (2 * 8 + 10) == 2 ** 7 - (2 * 9 + 12),
          "doubling induction step for 2^{L-2} > 2L+12")
    L = 32
    h = 2 ** 30 + 1
    # near event at own B: n e^{-L/1250} > 1 from the J3 lower bound
    check(F(h ** 4, 20000 * L) * (1 - F(L, 1250)) > 1,
          "n e^{-L/1250} > 1 at the J3 lower bound (L=32)")
    # corrected non-decision: threshold at n >= h^4/(20000 L) is at most
    # 3 sqrt(ln 64 * 20000 L / h^4) + 3 sqrt(ln(64(L+2)) * 20000 L / h^4)
    # (rational upper bounds), below 200 (1 - 32/4000) <= 200 e^{-32/4000}.
    n_lo = F(h ** 4, 20000 * L)
    _, sqn_hi = sqrt_frac_bounds(1 / n_lo)
    ln64_up = F(42, 10)
    lnT_up = ln64_up + F(7, 10) * L  # |T| <= m' <= h < 2^{L-1}
    _, sq64_hi = sqrt_frac_bounds(ln64_up)
    _, sqT_hi = sqrt_frac_bounds(lnT_up)
    thr_hi = 3 * (sq64_hi + sqT_hi) * sqn_hi
    check(thr_hi <= 200 * (1 - F(L, 4000)),
          "threshold upper bound <= 200(1-L/4000) <= 200 e^{-L/4000}")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print(f"OK ({CHECKS} exact audit checks)")


if __name__ == "__main__":
    main()
