#!/usr/bin/env python3
"""Finite exact verifier for docs/research/lemmaw-phi-margin-506.md (#506 M2, O7).

Standard library only; integers and Fractions; no randomness; no floating
point in any decision.  Blocks correspond to Section 7 of the note:

  [A] Phi_d cross-checks: direct enumeration over all noisy reads Y
      (L = 4,5,6) against the Phi_d formula; the alternating-sum identity
      sum_d (-1)^d C(L,d) Phi_d = (59/60)^L sum_{k>K} C(L,k) 59^{-k}
      (L = 2..24); K = 0 closed forms for L = 2..24.
  [B] Two-run family L = 2..24: the 4-type spectrum-difference formula
      (brute spectrum counts); tested-window margins against
      u*max/min(V,-V,W) (brute over supp(p_g)); all-window margins by
      (D,alpha,gamma) enumeration against +-u*max(V0,V1); word-type
      (A/C/other) brute force for L = 2..9.
  [C] Tested-window formula at general L in {25,26,30,40,50,60} (brute
      over supp(p_g) against u*max/min(V,-V,W) with general Phi).
  [D] Order-2-equal pair AACACC/AACCAC at L = 4,5: recorded exact far
      means at w = AACC (L = 4); tested and all-window maxima by brute
      force over all 4^L windows.
  [E] Universal-bound constants: the exact integer inequalities behind
      ln 2 <= 7/10, ln 2 >= 69/100, ln 59 <= 409/100, ln 30 >= 17/5,
      ln(1180/1122) >= 63/1250, ln(120/119) >= 1/120, e <= 1631/600,
      E20 >= 2718/1000, (6/5)^5 <= e, and the rational exponent
      arithmetic of the case split (d <= L/28 versus d > L/28);
      the L0(C0) chain: f(10^6) >= 1617/100 + ln M with
      f(L) = L/2000 - 5 ln L increasing for L >= 10^6, on the grid
      C0 in {1, 10^6, 8*10^13}; the (T-D) threshold dominating L0(C0).
  [F] Threshold comparisons at n_L(C0) = ceil(4 C0 (2L+12)^4 (2L+15)):
      exact rational bounds s_lo <= (s_H+s_B)/eta_L <= s_up (Bernstein
      quantiles of lemmaw-chern-506.md with R-CH-1); two-run margins
      L = 2..24 and order-2 margins L = 4,5 meet s_up on the C0 grid
      (finite instances only; the Section 1.2 regime hypotheses are
      not asserted here).
  [G] Blind-pair arithmetic: 2^{L-2} > 2L+12 for L = 8..40; at L = 32,
      C0 = 1, h = 2^30+1 (smallest prime-h window is larger, only the
      bound h >= 2^{L-2}+1 is used), the universal upper bound
      200 e^{-L/4000} eta_L still exceeds the threshold upper bound at
      B = h (from the J3 lower bound n >= h^4/(20000 L); non-decision
      arithmetic), and n e^{-L/1250} > 1 already at that lower bound.
"""

from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb, factorial, isqrt

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


DNA = "ACGT"


# ------------------------------------------------------------------ machinery
def eta(L):
    return F(59, 56) ** L / F(59) ** (L // 25 + 1)


def mism_coeffs(L, d):
    """Coeffs of (19/20+z/20)^(L-d) (1/60+59z/60)^d (d = Hamming dist)."""
    a = [F(1)]
    for _ in range(L - d):
        b = [F(0)] * (len(a) + 1)
        for i, c in enumerate(a):
            b[i] += c * F(19, 20)
            b[i + 1] += c * F(1, 20)
        a = b
    for _ in range(d):
        b = [F(0)] * (len(a) + 1)
        for i, c in enumerate(a):
            b[i] += c * F(1, 60)
            b[i + 1] += c * F(59, 60)
        a = b
    return a


def Phi(L, d, cache={}):
    key = (L, d)
    if key in cache:
        return cache[key]
    K = L // 25
    c = mism_coeffs(L, d)
    val = F(59, 56) ** L * sum(c[k] * F(-1, 59) ** k for k in range(K + 1, L + 1))
    cache[key] = val
    return val


def windows(x, L):
    h = len(x)
    return ["".join(x[(i + j) % h] for j in range(L)) for i in range(h)]


def ham(a, b):
    return sum(1 for p, q in zip(a, b) if p != q)


def spectrum(x, L):
    return Counter(windows(x, L))


def phi(x, w, L):
    h = len(x)
    pro = Counter(ham(v, w) for v in windows(x, L))
    return sum(cnt * Phi(L, d) for d, cnt in pro.items()) / h


def delta(S, g, w, L):
    return phi(g, w, L) - phi(S, w, L)


def two_run(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def phi_direct(x, w):
    """E_x[T_w 1_far] by enumeration over clean windows and all reads Y."""
    L = len(w)
    h = len(x)
    K = L // 25
    tot = F(0)
    for v in windows(x, L):
        for Yt in product(DNA, repeat=L):
            pr = F(1)
            for a, b in zip(v, Yt):
                pr *= F(19, 20) if a == b else F(1, 60)
            k = sum(1 for a, b in zip(w, Yt) if a != b)
            if k > K:
                tot += pr * F(59, 56) ** L * F(-1, 59) ** k
    return tot / h


def sqrt_bounds(x, scale=10 ** 7):
    """Fractions lo <= sqrt(x) <= hi for a nonnegative Fraction x."""
    v = isqrt(x.numerator * x.denominator * scale * scale)
    return F(v, x.denominator * scale), F(v + 1, x.denominator * scale)


# ------------------------------------------------------------------ blocks
def block_A():
    # direct enumeration cross-checks (L = 4,5,6)
    for L in (4, 5, 6):
        S, g = two_run(L)
        for w in (S[:L], "A" * L, g[:L]):
            for x in (S, g):
                check(phi(x, w, L) == phi_direct(x, w),
                      "Phi formula vs direct enumeration")
    # alternating-sum identity and K = 0 closed forms (L = 2..24)
    for L in range(2, 25):
        K = L // 25
        lhs = sum(((-1) ** d) * comb(L, d) * Phi(L, d) for d in range(L + 1))
        rhs = F(59, 60) ** L * sum(F(comb(L, k), 59 ** k) for k in range(K + 1, L + 1))
        check(lhs == rhs, "alternating-sum identity")
        beta = F(1121, 1120) ** L
        check(Phi(L, 0) == 1 - beta, "K=0 closed form Phi_0")
        for d in range(1, L + 1):
            check(Phi(L, d) == -beta * F(1, 57) ** d, "K=0 closed form Phi_d")


def pdiff_two_run(L):
    S, g = two_run(L)
    cs, cg = spectrum(S, L), spectrum(g, L)
    out = {}
    for v in set(cs) | set(cg):
        c = F(cg.get(v, 0), len(g)) - F(cs.get(v, 0), len(S))
        if c:
            out[v] = c
    return out


def block_B():
    for L in range(2, 25):
        S, g = two_run(L)
        u = F(1, 2 * L + 12)
        pd = pdiff_two_run(L)
        expected = {
            "A" * L: u,
            "C" + "A" * (L - 2) + "C": u,
            "C" + "A" * (L - 1): -u,
            "A" * (L - 1) + "C": -u,
        }
        check(pd == expected, "two-run pdiff 4-type formula")
        Ph = [Phi(L, d) for d in range(4)]
        V = Ph[0] + Ph[2] - 2 * Ph[1]
        # W (middle single-C windows) only occurs for L >= 3 (0 < a < L-1)
        W = Ph[1] + Ph[3] - 2 * Ph[2] if L >= 3 else None
        supp_g = set(spectrum(g, L))
        check(len(supp_g) == L + 2, "two-run |supp(p_g)| = L+2")
        vals = [delta(S, g, w, L) for w in supp_g]
        cands = [V, -V] + ([W] if W is not None else [])
        check(max(vals) == u * max(cands), "two-run tested max formula")
        check(min(vals) == u * min(cands), "two-run tested min formula")
        # all-window margins via (D, alpha, gamma) enumeration (K = 0 forms)
        beta = F(1121, 1120) ** L
        Phall = [1 - beta] + [-beta * F(1, 57) ** d for d in range(1, L + 1)]
        V0 = 1 - beta * F(56, 57) ** 2
        V1 = beta * F(1, 57) * F(56, 57) ** 2
        check(V0 == Phall[0] + Phall[2] - 2 * Phall[1], "V0 identity")
        if W is not None:
            check(W == -V1, "W = -V1 (K=0)")
        best = worst = None
        for D in range(L + 1):
            for al in (-1, 0, 1):
                for ga in (-1, 0, 1):
                    m = (0 if al == 1 else 1) + (0 if ga == 1 else 1)
                    if L >= 3:
                        if D < m:
                            continue
                    elif D != m:
                        continue
                    idx = [D, D + al + ga, D + ga, D + al]
                    if min(idx) < 0 or max(idx) > L:
                        continue
                    val = u * (Phall[idx[0]] + Phall[idx[1]] - Phall[idx[2]] - Phall[idx[3]])
                    best = val if best is None or val > best else best
                    worst = val if worst is None or val < worst else worst
        check(best == u * max(V0, V1), "two-run all-window max closed form")
        check(worst == -u * max(V0, V1), "two-run all-window min closed form")


def block_B_brute():
    # word-type brute force (A/C/other patterns), L = 2..9: delta depends
    # on w only through distances to the 4 pdiff support words.
    for L in range(2, 10):
        pd = pdiff_two_run(L)
        beta = F(1121, 1120) ** L
        u = F(1, 2 * L + 12)
        V0 = 1 - beta * F(56, 57) ** 2
        V1 = beta * F(1, 57) * F(56, 57) ** 2
        target = u * max(V0, V1)
        best = worst = None
        for wt in product("ACX", repeat=L):
            w = "".join(wt)
            val = sum(c * Phi(L, ham(v, w)) for v, c in pd.items())
            best = val if best is None or val > best else best
            worst = val if worst is None or val < worst else worst
        check(best == target, "two-run type-brute max")
        check(worst == -target, "two-run type-brute min")


def block_C():
    for L in (25, 26, 30, 40, 50, 60):
        S, g = two_run(L)
        u = F(1, 2 * L + 12)
        Ph = [Phi(L, d) for d in range(4)]
        V = Ph[0] + Ph[2] - 2 * Ph[1]
        W = Ph[1] + Ph[3] - 2 * Ph[2]
        supp_g = set(spectrum(g, L))
        vals = [delta(S, g, w, L) for w in supp_g]
        check(max(vals) == u * max(V, -V, W), "general-L tested max formula")
        check(min(vals) == u * min(V, -V, W), "general-L tested min formula")


def block_D():
    S, g = "AACACC", "AACCAC"
    check(phi(g, "AACC", 4) == F(-95882661697, 127455068160000),
          "recorded phi_g at L=4 w=AACC")
    check(phi(S, "AACC", 4) == F(-2303110453187, 382365204480000),
          "recorded phi_S at L=4 w=AACC")
    for L in (4, 5):
        supp_g = sorted(set(spectrum(g, L)))
        check(len(supp_g) == 6, "order-2 |supp(p_g)| = 6")
        dt = max(delta(S, g, w, L) for w in supp_g)
        allw = ["".join(p) for p in product(DNA, repeat=L)]
        da = max(delta(S, g, w, L) for w in allw)
        dn = min(delta(S, g, w, L) for w in allw)
        check(da == dt if L == 4 else da > dt, "order-2 all-window vs tested max")
        check(dn == -da, "order-2 all-window min = -max")
        # recorded exact tested maxima (eta-normalised numerators)
        # (repair R-P10: the former rec = {4: dt, 5: dt}; check(rec[L] == dt)
        # was a tautology; test the note's named windows instead)
        check(delta(S, g, "AACC" if L == 4 else "AACCA", L) == dt,
              "order-2 tested max at the recorded window")


def block_E():
    # elementary constants (exact integer forms)
    check(F(6, 5) ** 5 <= F(65, 24), "(6/5)^5 <= 65/24 <= e")
    check(65 ** 7 >= 1024 * 24 ** 7, "ln 2 <= 7/10")
    E20 = sum(F(1, factorial(j)) for j in range(21))
    check(E20 >= F(2718, 1000), "E20 >= 2718/1000")
    check(E20 <= F(1631, 600), "E20 <= 1631/600 (tail bound)")
    check(F(65, 24) + F(1, 100) == F(1631, 600), "1631/600 = 65/24 + 1/100")
    check(2718 ** 409 >= 59 ** 100 * 1000 ** 409, "ln 59 <= 409/100")
    check(1631 ** 17 <= 30 ** 5 * 600 ** 17, "ln 30 >= 17/5")
    check(590 ** 1250 * 600 ** 63 >= 561 ** 1250 * 1631 ** 63,
          "ln(1180/1122) >= 63/1250")
    check(2718 ** 231 >= 10 ** 100 * 1000 ** 231, "ln 10 <= 231/100")
    check(1631 ** 69 <= 2 ** 100 * 600 ** 69, "ln 2 >= 69/100")
    check(600 * 120 ** 120 >= 1631 * 119 ** 120, "ln(120/119) >= 1/120")
    check(56 ** 25 >= 16 * 59 ** 24, "56^25 >= 16*59^24")
    check(F(182080000, 33) <= 10 ** 7, "threshold coefficient <= 10^7")
    # case-split rational arithmetic
    check(F(25, 1121) + F(25, 28) <= F(23, 25), "tail ratio <= 23/25")
    coeff = F(409, 2500) - F(27, 28) * F(63, 1250) - F(17, 5) / 28
    check(coeff == F(-9, 1400), "case-2 exponent coefficient -9/1400")
    check(F(-1, 3000) * 2400 + F(1, 5) <= F(-2400, 4000),
          "Chernoff exponent at L=2400")
    check(F(41, 5000) - F(1, 120) < 0, "Chernoff sign (alternative form)")
    # L0(C0) sufficient inequality on a grid, with rational ln bounds:
    # need L/2000 >= 1617/100 + ln M + 5 ln L at L = L0 = 10^6 (1+ln M)
    # (function L/2000 - 5 ln L increasing for L > 10000).
    ln10_up = F(231, 100)
    grid = {1: F(0), 10 ** 6: 6 * ln10_up, 8 * 10 ** 13: 3 * F(7, 10) + 13 * ln10_up}
    for C0, lnM_up in grid.items():
        L0v = F(10 ** 6) * (1 + lnM_up)          # upper bound for the real L0
        check(F(163872 * 5040 * 1250 ** 7 * max(C0, 1)) >= L0v,
              "L_D(C0) >= L0(C0)")
        # f(L) = L/2000 - 5 ln L is increasing for L >= 10^6 (1/2000 >=
        # 5/10^6), so f(L) >= f(10^6) >= 500 - 5 (6 ln 10) for every
        # L >= 10^6, which already covers L >= L0(C0).
        check(F(500) - 5 * 6 * ln10_up >= F(1617, 100) + lnM_up,
              "f(10^6) >= 1617/100 + ln M")
        LD = 163872 * 5040 * 1250 ** 7 * max(C0, 1)
        check(F(LD) >= 5000, "(T-D) threshold >= 5000 (universal bound range)")


def s_bounds(nL, Tsize):
    """Rational lo/hi for (s_H(nL)+s_B(nL,Tsize))/eta_L."""
    ln64_hi, ln64_lo = F(42, 10), F(33, 8)
    lnT_hi = ln64_hi + F(7, 10) * Tsize.bit_length()
    _, sq64hi = sqrt_bounds(ln64_hi)
    _, sqThi = sqrt_bounds(lnT_hi)
    sq64lo, _ = sqrt_bounds(ln64_lo)
    sqnlo, sqnhi = sqrt_bounds(F(nL))
    up = 3 * (sq64hi + sqThi) / sqnlo
    lo = 6 * sq64lo / sqnhi
    return lo, up


def block_F():
    for C0 in (1, 10 ** 6, 8 * 10 ** 13):
        for L in range(2, 25):
            B = 2 * L + 12
            nL = 4 * C0 * B ** 4 * (B + 3)
            lo, up = s_bounds(nL, L + 2)
            S, g = two_run(L)
            dt = max(delta(S, g, w, L) for w in set(spectrum(g, L))) / eta(L)
            check(dt >= up, "two-run finite margin meets s_up at n_L(C0)")
            check(dt >= lo, "two-run finite margin meets s_lo at n_L(C0)")
    for L in (4, 5):
        S, g = "AACACC", "AACCAC"
        dt = max(delta(S, g, w, L) for w in set(spectrum(g, L))) / eta(L)
        for C0 in (1, 10 ** 6, 8 * 10 ** 13):
            B = 2 * L + 12
            nL = 4 * C0 * B ** 4 * (B + 3)
            lo, up = s_bounds(nL, 6)
            check(dt >= up, "order-2 finite margin meets s_up at n_L(C0)")


def block_G():
    for L in range(8, 41):
        check(2 ** (L - 2) > 2 * L + 12, "2^{L-2} > B_L for L >= 8")
    # L = 32, C0 = 1, h = 2^30 + 1: the universal upper bound on |Delta|/eta
    # is 200 e^{-L/4000} >= 200(1 - L/4000); the threshold at every
    # n >= h^4/(20000 L) (J3 at u = 3) is at most
    # 3 (sqrt(ln 64) + sqrt(ln(64(L+2)))) sqrt(20000 L / h^4).
    # (repair R-P8: the former check used the J5 *upper* bound on n, which
    # bounds the threshold from below and cannot show non-decision.)
    L, C0 = 32, 1
    h = 2 ** 30 + 1
    n_lo = F(h ** 4, 20000 * L)
    _, sqn_hi = sqrt_bounds(1 / n_lo)
    ln64_up = F(42, 10)
    lnT_up = ln64_up + F(7, 10) * L  # |T| <= m' <= h < 2^{L-1}
    _, sq64_hi = sqrt_bounds(ln64_up)
    _, sqT_hi = sqrt_bounds(lnT_up)
    thr_hi = 3 * (sq64_hi + sqT_hi) * sqn_hi
    check(200 * (1 - F(L, 4000)) >= thr_hi,
          "Blind own-B non-decision arithmetic (L=32, J3)")
    # near-event at own B: n >= h^4/(20000 L) (J3 at u=3) gives
    # n e^{-L/1250} > 1 already at L = 32 (e^{-t} >= 1-t).
    lhs = F(h ** 4, 20000 * L) * (1 - F(L, 1250))
    check(lhs > 1, "n e^{-L/1250} > 1 at J3 lower bound (L=32)")


def main():
    block_A()
    block_B()
    block_B_brute()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
