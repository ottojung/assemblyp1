#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup6-506.md (#506 milestone 2, sup6).

Standard library only; exact int/Fraction arithmetic in every assertion;
rigorous rational logarithm and square-root bounds; no floating point in
any assertion; no randomness.  The universal statements are the proofs in
the note; this script checks the finite and exact-arithmetic claims
(Blocks A-I).

Repaired after the independent audit at a9207093 (r2-sup56-audit-506.md):
q = P(Bin(L,1/20) >= ceil(tau-2-D1)) (R-1); 4hq <= 1-p0 (R-2);
Lemma 2.1 without the false sum_j c_j = 1 and with corrections that sum
to the displayed constant (R-8/R-9); Lemma 2.2 tail eta/h (R-10);
Theorem 3.1 replaced by the corrected range including the linear
Bernstein and proportion terms, with exact refutations (R-11); the
crossover relabelled with the true worst M_G (R-12); multinomial
Cramer-Rao (R-13); the B=L threshold marked bound-dependent (R-14);
ledger threshold 112500 (R-15); structural illustrations relabelled
(R-16); x8 status (R-17); the 2^{-(L//20)} proxy replaced by exact
2^{-L/20} brackets (R-18).

Further repaired after the independent R2 route audit (9584c38c,
r2-route2-audit-506.md): D_jj >= 1-p0 and column stochasticity are
refuted for the block assignment, so Block B now checks the refutation
(a < 1-p0, column sums <= a+hq < 1, 1/(a+hq) > 1e5, the variance ratio)
and the (I_6) grid verdicts are labelled conditional on the unproved
variance bound (2.1).

Run: python3 docs/research/verify_506_r2_sup6.py
"""
import sys
from fractions import Fraction as Fr
from math import comb, isqrt

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

checks = 0


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# --------------------------------------------------------------------------
# Rigorous rational log bounds: the audited coarse bounds
# (ln 2 in [2/3, 7/10]; ln(1+x) <= x; ln y >= 2(y-1)/(y+1), ln y <= y-1),
# and a high-precision atanh series with a geometric tail.
# --------------------------------------------------------------------------

def floor_log2(x):
    x = Fr(x)
    p, q = x.numerator, x.denominator
    k = p.bit_length() - q.bit_length()
    if k >= 0:
        if p < (q << k):
            k -= 1
    else:
        if (p << (-k)) < q:
            k -= 1
    return k


def ln_bounds(x):
    """Rational (lo, hi) for ln(x), x > 0, from the audited coarse bounds."""
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


def _ln_unit(y, terms=70):
    z = (y - 1) / (y + 1)
    z2 = z * z
    s = Fr(0)
    p = z
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= z2
    lo = 2 * s
    tail = 2 * p / ((2 * terms + 1) * (1 - z2))
    return lo, lo + tail


def _ln_unit_fixed(y, terms=40, P=192):
    """Rigorous (lo, hi) for ln y, 1 <= y <= 2, in P-bit fixed point.

    Fast for huge rationals: the work is O(terms) operations on P-bit
    integers plus one division of the input's size.
    """
    z = (y - 1) / (y + 1)
    z2 = z * z
    Z = (z.numerator << P) // z.denominator          # floor(z 2^P)
    Z2 = (z2.numerator << P) // z2.denominator       # floor(z^2 2^P)
    s = 0
    p = Z
    for j in range(terms):
        s += p // (2 * j + 1)
        p = (p * Z2) >> P
    lo = 2 * Fr(s, 2 ** P)
    # floor errors: < 1 ulp per term; tail <= (9/8)(1/3)^{2T+1}/(2T+1).
    tail = Fr(9, 8) * Fr(1, 3 ** (2 * terms + 1)) / (2 * terms + 1)
    return lo, lo + Fr(2 * (terms + 2), 2 ** P) + tail


def ln_bounds_precise(x, terms=70, fast=False):
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    unit = _ln_unit_fixed if fast else _ln_unit
    l2lo, l2hi = unit(Fr(2))
    ylo, yhi = unit(y)
    if k >= 0:
        return k * l2lo + ylo, k * l2hi + yhi
    return -(-k) * l2hi + ylo, -(-k) * l2lo + yhi


def ln_upper(x):
    return ln_bounds(x)[1]


def le_sqrt_sum(a, b, d):
    """Exact test sqrt(a) + sqrt(b) <= d for a,b,d >= 0 (Fractions)."""
    if a < 0 or b < 0 or d < 0:
        return False
    rhs = d * d - a - b
    if rhs < 0:
        return False
    return 4 * a * b <= rhs * rhs


def le_sqrt_plus(a, c, b, d):
    """Exact test sqrt(a) + c + sqrt(b) <= d, all terms >= 0."""
    if c < 0 or d < c:
        return False
    return le_sqrt_sum(a, b, d - c)


def ceil_div(a, b):
    return -(-a // b)


def sqrt_bracket(x, bits=256):
    """Rigorous (lo, hi) rationals bracketing sqrt(x), x >= 0."""
    assert x >= 0
    scaled = (x.numerator << (2 * bits)) // x.denominator
    s = isqrt(scaled)
    return Fr(s, 2 ** bits), Fr(s + 1, 2 ** bits)


def four_root_floor(Q):
    """Largest integer b >= 0 with b^4 <= Q (Q a nonnegative Fraction)."""
    assert Q >= 0
    p, q = Q.numerator, Q.denominator
    lo, hi = 0, 1
    while hi ** 4 * q <= p:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 4 * q <= p:
            lo = mid
        else:
            hi = mid - 1
    return lo


_POW2 = {}


def iroot20(N):
    """Floor of the 20th root of N >= 0, exact (Newton)."""
    if N == 0:
        return 0
    x = 1 << ((N.bit_length() + 19) // 20)
    while True:
        y = (19 * x + N // x ** 19) // 20
        if y >= x:
            break
        x = y
    while (x + 1) ** 20 <= N:
        x += 1
    while x ** 20 > N:
        x -= 1
    return x


def pow2_neg_bracket(L, kbits_extra=64):
    """Rigorous (lo, hi) rationals for 2^{-L/20} (exact bracket)."""
    if L in _POW2:
        return _POW2[L]
    K = L + kbits_extra
    # a = floor(2^{K - L/20}) = floor((2^{20K-L})^{1/20})
    a = iroot20(1 << (20 * K - L))
    _POW2[L] = (Fr(a, 2 ** K), Fr(a + 1, 2 ** K))
    return _POW2[L]


# --------------------------------------------------------------------------
# Parameters and exact model quantities
# --------------------------------------------------------------------------
EPS = Fr(1, 20)          # substitution rate
K_SAME = Fr(19, 20)
K_DIFF = Fr(1, 60)
LAMBDA = Fr(14, 15)      # K_SAME - K_DIFF
c_B = Fr(1, 52500)       # X5(2)
C0 = 1575000000         # the sup3/sup5 constant


def tau_of(L):
    return Fr(8 * L, 25) - 1


def D1_of(L):
    return (8 * L - 50) // 50


def D3_of(L):
    return D1_of(L) - 2


def misassign_threshold(L):
    x = tau_of(L) - 2 - D1_of(L)
    return ceil_div(x.numerator, x.denominator)


_TAIL_CACHE = {}


def bin_tail(L, thr):
    key = (L, thr)
    if key in _TAIL_CACHE:
        return _TAIL_CACHE[key]
    if thr <= 0:
        return Fr(1)
    tot = Fr(0)
    for s in range(thr, L + 1):
        tot += comb(L, s) * Fr(1, 20) ** s * Fr(19, 20) ** (L - s)
    _TAIL_CACHE[key] = tot
    return tot


def p0_of(L):
    return bin_tail(L, D3_of(L) + 1)


def q_of(L):
    return bin_tail(L, misassign_threshold(L))


def Kguard(L):
    return L * (2 ** ceil_div(L, 25)) + L


def in_R2(L, h):
    """ceil(6L/5) <= h < K = ceil(L sqrt(V^L)), V = 3307/3136, exact."""
    if 5 * h < 6 * L:
        return False
    lo, hi = L, L
    while hi * hi * 3136 ** L < L * L * 3307 ** L:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * 3136 ** L >= L * L * 3307 ** L:
            hi = mid
        else:
            lo = mid + 1
    return h < lo


def promise_n(C, B, L, u):
    """n = C * N* at the audited lower bound N* >= c_B B^4 u / L."""
    return Fr(C) * c_B * Fr(B) ** 4 * u / L


def Bcap_of(n, L, u):
    return max(L, four_root_floor(Fr(n) * L / (30000 * u)))


def Bcap_eff(Bcap, L):
    # Kguard(L) >= 2^16 L for L >= 400; avoid evaluating 2^{L/25} when
    # Bcap is below that (all uses here).
    if L >= 400 and Bcap <= (1 << 16) * L:
        return Bcap
    return min(Bcap, Kguard(L))


def Delta_of(h, Bcap_eff):
    return Fr(1, 2 * h * Bcap_eff)


# --------------------------------------------------------------------------
# The accuracy inequality (I_6), with rigorous HOLD and FAIL modes.
# mode 'hi': upper bounds on the left side, lower bound on Delta -> a True
#            verdict is a rigorous proof that (I_6) holds.
# mode 'lo': lower bounds on the left side -> a False verdict is a rigorous
#            proof that (I_6) fails.
# --------------------------------------------------------------------------

def _ln(x, mode):
    # The P-bit fixed-point series is rigorous for every size and much
    # faster for large rationals; its error (<= 1e-38) is far below every
    # margin used here.
    b = ln_bounds_precise(x, fast=True)
    return b[1] if mode == "hi" else b[0]


def i6_eval(L, h, B, G, C, u=3, model="pair", mode="hi"):
    n = promise_n(C, B, L, u)
    # At C = C_0, C_0 c_B = 30000, so Bcap = B exactly (avoids huge roots).
    Bcap = B if C == C0 else Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    if not (Beff >= h and h >= 1 and 1 <= G <= h):
        return None
    theta = Fr(G, h)
    v = theta * (1 - theta)
    if mode == "hi":
        if L <= 4000:
            v += pow2_neg_bracket(L)[1]
        else:
            # For L >= 4000, Kguard(L) <= 2^{L/20}, so 2^{-L/20} <= 1/h
            # <= theta (checked exactly at L = 4000 in Block B).
            v += theta
    Lam = _ln(Fr(2 * h) / (Fr(2) ** (-u) / 4), mode)
    Em2 = 2 * v * Lam / n
    lin = Fr(22, 9) * Lam / n
    if mode == "hi" and L <= 4000:
        p0 = p0_of(L)
    elif mode == "hi":
        p0 = Fr(1, h)                   # p0 <= 1/h (Block B)
    else:
        p0 = Fr(0)
    n1 = n * (1 - p0)
    eps = Fr(2) ** (-u) / 4
    if model == "pair":
        prop2 = Fr(15, 14) ** 2 * G * _ln(Fr(4 * h * L) / eps, mode) / (h * n1)
    else:
        prop2 = Fr(9) * Fr(15, 14) ** 2 * G * _ln(Fr(8 * h * L) / eps, mode) / (h * n1)
    return le_sqrt_plus(Em2, lin, prop2, Delta_of(h, Beff))


def i6_holds(L, h, B, G, C, u=3, model="pair"):
    """Rigorous HOLD (conservative upper bounds)."""
    return i6_eval(L, h, B, G, C, u, model, "hi") is True


def i6_fails(L, h, B, G, C, u=3, model="pair"):
    """Rigorous FAIL (conservative lower bounds)."""
    return i6_eval(L, h, B, G, C, u, model, "lo") is False


def h_in_R2_big(L):
    """h = ceil(6L/5) is in R2 for L >= 400, without huge powers."""
    h = ceil_div(6 * L, 5)
    return 5 * h >= 6 * L and (Fr(3307, 3136)) ** 200 > 2


# --------------------------------------------------------------------------
# Block A: channel constants
# --------------------------------------------------------------------------
def block_a():
    letters = range(4)
    K = [[K_SAME if a == b else K_DIFF for b in letters] for a in letters]
    for a in letters:
        check(sum(K[a]) == 1, "A: K row sums to 1")
    check(K_SAME - K_DIFF == LAMBDA, "A: lambda = 14/15")
    p_eq_same = sum(K[0][y] * K[0][y] for y in letters)
    p_eq_diff = sum(K[0][y] * K[1][y] for y in letters)
    check(1 - p_eq_same == Fr(29, 300), "A: p_neq same = 29/300")
    check(1 - p_eq_diff == Fr(871, 900), "A: p_neq diff = 871/900")


# --------------------------------------------------------------------------
# Block B: corrected tails q, h q <= 2^{-L/20}, 4 h q <= 1-p0
# --------------------------------------------------------------------------
def block_b():
    for L in (400, 401, 714, 715, 1000, 4000):
        p0, q = p0_of(L), q_of(L)
        check(0 < p0 < Fr(1, 2), "B: 0 < p0 < 1/2 at L=%d" % L)
        check(0 <= q <= p0, "B: corrected q <= p0 at L=%d" % L)
        check(1 - p0 >= Fr(1, 2), "B: 1-p0 >= 1/2 at L=%d" % L)
        h = Kguard(L)
        check((h * q) ** 20 <= Fr(1, 2 ** L),
              "B: h q <= 2^{-L/20} at L=%d" % L)
        check(4 * h * q <= 1 - p0, "B: 4 h q <= 1-p0 at L=%d" % L)
    # D(61/400 || 1/20) >= 0.073 (needed for the uniform tail bound).
    a, p = Fr(61, 400), Fr(1, 20)
    D_low = a * ln_bounds_precise(a / p)[0] + (1 - a) * ln_bounds_precise((1 - a) / (1 - p))[0]
    check(D_low >= Fr(73, 1000), "B: D(61/400||1/20) >= 0.073")
    # p0 <= 1/4: exp(-0.073*400) <= 1/4 since ln2 <= 7/10.
    check(Fr(73, 1000) * 400 >= 2 * ln_bounds(Fr(2))[1],
          "B: exp(-0.073*400) <= 1/4")
    # Bounds used for L > 4000: 2^{-L/20} <= 1/h <= theta and p0 <= 1/h
    # follow from Kguard(4000) <= 2^200 and (4L)^20 <= 2^L at L = 4000.
    check(2 ** 200 >= Kguard(4000), "B: 2^200 >= Kguard(4000)")
    check(Kguard(4000) * p0_of(4000) <= 1, "B: p0 <= 1/h at L=4000")
    check((4 * 4000) ** 20 <= 2 ** 4000, "B: (4L)^20 <= 2^L at L=4000")
    # REFUTED (audit 9584c38c): D_jj >= 1-p0 is false.  The overlapping
    # blocks give A_GG <= a, and the column sums are <= a+hq < 1, not 1.
    L = 400
    tau, D1 = tau_of(L), D1_of(L)
    a1 = Fr((D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
    a = 3 * a1
    p0, q = p0_of(L), q_of(L)
    h = 480
    B = h
    n = Fr(30000) * B ** 4 * 3 / L
    hq = Fr(1, 2 ** (L // 20))
    check(a < 1 - p0, "B: a < 1-p0 (the diagonal bounds conflict)")
    check(a + hq < 1, "B: column sums <= a+hq < 1")
    check((a + hq) * 10 ** 5 < 1, "B: 1/(a+hq) > 1e5")
    sd_ratio = 4 * h * B * B / (a * n)
    check(sd_ratio > 1, "B: variance lower bound exceeds Delta")
    check(sd_ratio < 1000 ** 2, "B: variance lower bound below 1000 Delta")


# --------------------------------------------------------------------------
# Block C: Lemma 2.1 repairs
# --------------------------------------------------------------------------
def block_c():
    # sum_j c_j = 1 is false: a column-stochastic A whose first row of
    # A^{-1} sums to 6/5.
    a, b, c_, d = Fr(3, 4), Fr(1, 8), Fr(1, 4), Fr(7, 8)
    check(a + c_ == 1 and b + d == 1, "C: A is column-stochastic")
    det = a * d - b * c_
    crow = (d / det, -b / det)
    check(sum(crow) == Fr(6, 5), "C: sum_j c_j = 6/5 != 1")
    check(crow[0] * a + crow[1] * c_ == 1, "C: c^T A = e_1")
    # The repaired correction constant is below 2^{-L/20}.
    for L in (400, 401, 714, 715, 1000, 4000):
        p0, q = p0_of(L), q_of(L)
        C_der = 4 * p0 + 4 * q + 8 * q ** 2 + 8 * p0 * q + 4 * p0 ** 2
        check(C_der ** 20 <= Fr(1, 2 ** L),
              "C: repaired correction <= 2^{-L/20} at L=%d" % L)
        check(q <= Fr(1, 2), "C: q <= 1/2 at L=%d" % L)


# --------------------------------------------------------------------------
# Block D: (I_6) grid, Table 3.1, and the corrected Theorem 3.1 range
# --------------------------------------------------------------------------
def block_d():
    # Table 3.1: the sup5 grid now HOLDS for |G| in {2,3}, both models.
    for L in (400, 401, 1000, 4000):
        for h in (ceil_div(6 * L, 5), 2 * L, 10 * L):
            if not in_R2(L, h):
                continue
            for G in (2, 3):
                check(i6_holds(L, h, h, G, C0, model="pair"),
                      "D: conditional (I_6) pair holds at L=%d h=%d G=%d" % (L, h, G))
                check(i6_holds(L, h, h, G, C0, model="triple"),
                      "D: conditional (I_6) triple holds at L=%d h=%d G=%d" % (L, h, G))
    # The recorded sup5 failing instance is repaired.
    check(i6_holds(1000, 1200, 1200, 2, C0, model="pair"),
          "D: (1000,1200,1200,2,pair) repaired by Bernstein")
    # Large-M rows (exact, rigorous modes).
    check(i6_holds(400, 480, 480, 240, C0, model="pair"),
          "D: (400,480,240,pair) holds")
    check(i6_fails(1000, 1200, 1200, 600, C0, model="pair"),
          "D: (1000,1200,600,pair) fails")
    check(i6_fails(4000, 4800, 4800, 2400, C0, model="pair"),
          "D: (4000,4800,2400,pair) fails")
    check(i6_holds(1000, 1200, 1200, 300, C0, model="pair"),
          "D: (1000,1200,300,pair) holds")
    check(i6_fails(400, 480, 480, 120, C0, model="triple"),
          "D: (400,480,120,triple) fails")
    check(i6_holds(4000, 4800, 4800, 3, C0, model="pair"),
          "D: (4000,4800,3,pair) holds")

    # --- Theorem 3.1 repaired: uniform sufficient range -------------------
    # Upper bound for [sqrt(mass2)+lin+sqrt(prop2)]/Delta, all terms, with
    # h = 6L/5, Lambda = ln(76.8 L), ln = ln(308 L^2), u = 3:
    #   T1^2 <= 7 Lambda/(9000 u),
    #   T3^2 <= 31 ln/(9000 u) (triple) or 3.445 ln/(9000 u) (pair).
    # The linear Bernstein term is bounded separately and is negligible.
    def Q_terms(L, model):
        Lam = ln_upper(Fr(768, 10) * L)
        lg = ln_upper(Fr(308) * L * L)
        T1sq = Fr(7) * Lam / (9000 * 3)
        T3sq = (Fr(31) if model == "triple" else Fr(3445, 1000)) * lg / (9000 * 3)
        # linear term: (44/9) Lambda (L/(30000u))/h^2, bounded by its value
        # at L = 400 (it decreases in L), times the [0,1] factor
        Tlin = Fr(44, 9) * Lam * Fr(25, 36 * 400 * 30000 * 3)
        return T1sq, T3sq, Tlin

    def Q_val(L, model):
        T1sq, T3sq, Tlin = Q_terms(L, model)
        return le_sqrt_plus(T1sq, Tlin, T3sq, Fr(1))

    # Q is increasing in L for L >= 400 (each term is sqrt(ln(cL^k)) with a
    # positive derivative).  Find the last power of ten at which it holds.
    k = 2
    check(Q_val(10 ** k, "triple"), "D: sufficient triple bound holds at 10^2")
    while Q_val(10 ** k, "triple"):
        k += 1
    check(not Q_val(10 ** k, "triple"), "D: sufficient triple bound fails at 10^%d" % k)
    L_suff_triple = 10 ** (k - 1)
    check(Q_val(L_suff_triple, "triple"), "D: triple bound holds at L_suff")
    k = 2
    check(Q_val(10 ** k, "pair"), "D: sufficient pair bound holds at 10^2")
    while Q_val(10 ** k, "pair"):
        k += 1
    check(not Q_val(10 ** k, "pair"), "D: sufficient pair bound fails at 10^%d" % k)
    L_suff_pair = 10 ** (k - 1)
    check(Q_val(L_suff_pair, "pair"), "D: pair bound holds at L_suff")
    print("    L_suff (triple) = 10^%d" % (len(str(L_suff_triple)) - 1))
    print("    L_suff (pair)   = 10^%d" % (len(str(L_suff_pair)) - 1))

    # --- exact refutations at the audited scale ---------------------------
    L = 10 ** 188
    check(h_in_R2_big(L), "D: h in R2 at 10^188")
    h = ceil_div(6 * L, 5)
    check(i6_fails(L, h, h, 3, C0, model="triple"),
          "D: triple fails at L=10^188")
    L = 10 ** 1200
    check(h_in_R2_big(L), "D: h in R2 at 10^1200")
    h = ceil_div(6 * L, 5)
    check(i6_fails(L, h, h, 3, C0, model="triple"),
          "D: triple fails at L=10^1200")
    check(i6_fails(L, h, h, 3, C0, model="pair"),
          "D: pair also fails at L=10^1200")

    # --- certified crossing brackets on the family -----------------------
    def family_holds(L, model):
        return i6_holds(L, ceil_div(6 * L, 5), ceil_div(6 * L, 5), 3, C0,
                        model=model)

    def family_fails(L, model):
        return i6_fails(L, ceil_div(6 * L, 5), ceil_div(6 * L, 5), 3, C0,
                        model=model)

    brackets = {}
    for model, start in (("triple", 10 ** 170), ("pair", 10 ** 400)):
        x = start
        print("    searching %s from 10^%d" % (model, len(str(x)) - 1))
        while not family_fails(x, model):
            x *= 10
        lo, hi = x // 10, x
        while not family_holds(lo, model):
            lo //= 10
        print("    bracket start %s: [10^%d, 10^%d]" % (model, len(str(lo)) - 1, len(str(hi)) - 1))
        # geometric bisection: the predicate depends on log L, so halve the
        # log-width with mid ~ sqrt(lo*hi); the endpoint certificate is what
        # is checked, the bisection itself is only a search heuristic.
        for _ in range(40):
            mid = isqrt(lo * hi)
            if not (lo < mid < hi):
                mid = (lo + hi) // 2
            if family_holds(mid, model):
                lo = mid
            else:
                hi = mid
        # certify the two ends (the bisection may have stopped in the tiny
        # band where neither conservative test decides)
        while not family_holds(lo, model) and lo > 400:
            lo = max(400, lo // 2)
        while not family_fails(hi, model):
            hi = 2 * hi
        check(family_holds(lo, model), "D: crossing holds end %s" % model)
        check(family_fails(hi, model), "D: crossing fails end %s" % model)
        brackets[model] = (lo, hi)
        ndig = len(str(lo))
        print("    L*_%s in [%.3e, %.3e] (digits %d..%d)"
              % (model, float(lo / 10 ** (ndig - 1)),
                 float(hi / 10 ** (ndig - 1)), ndig, len(str(hi))))
    return L_suff_triple, L_suff_pair, brackets


# --------------------------------------------------------------------------
# Block E: the M_G family and the true worst M_G (R-12)
# --------------------------------------------------------------------------
def block_e():
    def half_holds(L):
        h = ceil_div(6 * L, 5)
        return i6_holds(L, h, h, h // 2, C0, model="pair")

    # With high-precision rigorous log bounds the floor(h/2) family
    # crosses at 726 (with the coarse audited log bounds used in the
    # sup6 grid it crosses at 715: holds 714, fails 715).
    check(half_holds(725) and not half_holds(726),
          "E: M_G=floor(h/2) crosses at 726 (precise logs)")
    # ... but floor(h/2) is NOT the worst M_G.  With precise logs, at
    # L = 636 every M_G holds; at L = 637 the first failure is at
    # M_G = 566 (with the coarse audited log bounds: 625 all hold,
    # 626 first failure at M_G = 550).
    h = ceil_div(6 * 636, 5)
    check(all(i6_holds(636, h, h, G, C0, model="pair")
              for G in range(1, h + 1)),
          "E: every M_G holds at L=636")
    h = ceil_div(6 * 637, 5)
    check(h == 765, "E: h(637) = 765")
    first_fail = None
    for G in range(1, h + 1):
        if not i6_holds(637, h, h, G, C0, model="pair"):
            first_fail = G
            break
    check(first_fail == 566, "E: first failing M_G at L=637 is 566 (got %s)" % first_fail)
    # (With the coarse audited log bounds M_G=430 already fails at 714;
    # with precise logs the first failing M_G at 714 is 442.)
    check(i6_holds(714, ceil_div(6 * 714, 5), ceil_div(6 * 714, 5), 430,
                   C0, model="pair"),
          "E: M_G=430 holds at L=714 (precise logs)")
    check(not i6_holds(714, ceil_div(6 * 714, 5), ceil_div(6 * 714, 5), 442,
                       C0, model="pair"),
          "E: M_G=442 already fails at L=714 (precise logs)")
    # The maximising M_G at L=637 (the true worst), with rigorous sqrt
    # brackets: the linear term is independent of G, so compare
    # sqrt(Em2) + sqrt(prop2).
    h = 765
    n = promise_n(C0, h, 637, 3)
    Lam = ln_bounds_precise(Fr(2 * h) / (Fr(2) ** -3 / 4))[1]
    p0 = p0_of(637)
    eps = Fr(2) ** -3 / 4
    lP = ln_bounds_precise(Fr(4 * h * 637) / eps)[1]
    tiny = pow2_neg_bracket(637)[1]
    ivs = []
    for G in range(1, h + 1):
        theta = Fr(G, h)
        v = theta * (1 - theta) + tiny
        Em2 = 2 * v * Lam / n
        prop2 = Fr(15, 14) ** 2 * G * lP / (h * n * (1 - p0))
        a, b = sqrt_bracket(Em2), sqrt_bracket(prop2)
        ivs.append((a[0] + b[0], a[1] + b[1], G))
    best_lo, _, bestG = max(ivs)
    check(all(hi <= best_lo for lo, hi, G in ivs if G != bestG),
          "E: the argmax interval is separated from all others")
    check(bestG == 571, "E: argmax M_G at L=637 is 571 (got %s)" % bestG)


# --------------------------------------------------------------------------
# Block F: Cramer-Rao thresholds (R-13, R-14, R-15)
# --------------------------------------------------------------------------
def cr_x52(L, C=C0, u=3):
    B = h = ceil_div(6 * L, 5)
    n = promise_n(C, B, L, u)
    Bcap = Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    return Fr(1, 5 * n) >= Delta_of(h, Beff) ** 2


def cr_BL(L, C=C0, u=3, log="precise_lower"):
    if log == "coarse_upper":
        lnL = ln_bounds(Fr(L))[1]
    elif log == "precise_upper":
        lnL = ln_bounds_precise(Fr(L))[1]
    else:
        lnL = ln_bounds_precise(Fr(L))[0]
    nmax = Fr(C) * 15000 * L * (u + lnL)
    Bcap = Bcap_of(nmax, L, u)
    Beff = Bcap_eff(Bcap, L)
    Delta = Delta_of(L, Beff)
    V = Fr(1, L) * Fr(L - 1, L) / 5 / nmax
    return 4 * V >= Delta * Delta


def block_f():
    check(not cr_x52(112499), "F: no X5(2)-scale refutation at L=112499")
    check(cr_x52(112500), "F: X5(2)-scale refutation at L=112500")
    check(Fr(C0) * 3 / 42000 == 112500, "F: C_0 u/42000 = 112500")
    # B = L: 12008221 is the threshold of the COARSE log bound, not exact.
    check(not cr_BL(12008220, log="coarse_upper"),
          "F: B=L coarse bound, 12008220 false")
    check(cr_BL(12008221, log="coarse_upper"),
          "F: B=L coarse bound, 12008221 true")
    check(cr_BL(12008220, log="precise_upper"),
          "F: B=L precise, 12008220 already refutes")
    lo, hi = 10 ** 6, 2 * 10 ** 7
    check(not cr_BL(lo, log="precise_upper"), "F: precise search lower end")
    check(cr_BL(hi, log="precise_lower"), "F: precise search upper end")
    while lo < hi:
        mid = (lo + hi) // 2
        if cr_BL(mid, log="precise_lower"):
            hi = mid
        else:
            lo = mid + 1
    check(lo == 11935304, "F: exact B=L threshold is 11935304 (got %d)" % lo)
    check(not cr_BL(lo - 1, log="precise_upper") and cr_BL(lo, log="precise_lower"),
          "F: %d is the first precise threshold point" % lo)


# --------------------------------------------------------------------------
# Block G: (DET) is not uniform
# --------------------------------------------------------------------------
def block_g():
    L, h, B, MG = 400, 800, 800, 2
    m = Fr(2500 * B ** 3, L)
    J = m * MG / h
    check(J / h ** 2 == Fr(25, 2), "G: J/h^2 = 25/2")
    rhs = 2 * ln_upper(Fr(8 * L * B) / Fr(1, 1000))
    check(rhs > 43, "G: 2 ln(8 L Bcap/eps) > 43")
    check(J / h ** 2 < rhs, "G: (DET) fails at (400,800,800,2)")
    check(Bcap_eff(B, L) == B, "G: Bcap_eff = B at (400,800)")


# --------------------------------------------------------------------------
# Block H: the rounding threshold is essentially optimal
# --------------------------------------------------------------------------
def block_h():
    for h, Bcap in ((8, 8), (480, 480), (480, 1000), (10 ** 6, 10 ** 6)):
        check(2 * h - 1 <= 2 * Bcap, "H: acceptance binds h=%d" % h)
        check(Fr(1, 2 * h * Bcap)
              <= (Fr(1, h) - Fr(1, 2 * Bcap)) / (h - 1),
              "H: acceptance <= rejection h=%d Bcap=%d" % (h, Bcap))


# --------------------------------------------------------------------------
# Block I: structural illustrations (R-16) and the triple-component question
# --------------------------------------------------------------------------
_MASK = {}


def _mask(L):
    if L not in _MASK:
        _MASK[L] = ((1 << (2 * L)) - 1) // 3
    return _MASK[L]


def encode_word(w):
    x = 0
    for ch in w:
        x = (x << 2) | "ACGT".index(ch)
    return x


def hamming_enc(a, b, L):
    z = a ^ b
    return bin((z | (z >> 1)) & _mask(L)).count("1")


def component_structure(S, L, tau):
    """Sorted list of (size, multiplicity, diameter) of the G_tau components."""
    h = len(S)
    SS = S + S
    W = [SS[i:i + L] for i in range(h)]
    mult = {}
    for w in W:
        mult[w] = mult.get(w, 0) + 1
    D = list(mult)
    enc = [encode_word(w) for w in D]
    r = len(D)
    parent = list(range(r))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i in range(r):
        for j in range(i + 1, r):
            if hamming_enc(enc[i], enc[j], L) < tau:
                ri, rj = find(i), find(j)
                if ri != rj:
                    parent[ri] = rj
    comps = {}
    for i in range(r):
        comps.setdefault(find(i), []).append(i)
    out = []
    for g in comps.values():
        M = sum(mult[D[i]] for i in g)
        diam = 0
        for a in range(len(g)):
            for b in range(a + 1, len(g)):
                diam = max(diam, hamming_enc(enc[g[a]], enc[g[b]], L))
        out.append((len(g), M, diam))
    return sorted(out, reverse=True)


def is_primitive(S):
    n0 = len(S)
    for d in range(1, n0):
        if n0 % d == 0 and S == S[:d] * (n0 // d):
            return False
    return True


def block_i():
    # (a) structural illustration OUTSIDE R2_small (L = 100 < 400): a
    # period-3 stretch plus a random tail gives a component of size ~ tau.
    L = 100
    tau = int(tau_of(L))
    S = "AAC" * 100 + "ACGT" * 25
    st = component_structure(S, L, tau)
    check(st[0][0] > 3 and st[0][2] > 2,
          "I: repeated-window illustration has a big component")
    # (b) h = L+1 illustration OUTSIDE R2 (h < 6L/5), L = 100.
    S = "A" * 50 + "C" * 25 + "G" * 26
    check(is_primitive(S), "I: h=L+1 illustration is primitive")
    st = component_structure(S, L, int(tau_of(L)))
    check(len(st) == 1 and st[0][0] == 101 and st[0][2] == 100,
          "I: h=L+1: one component (101,101,100), got %s" % (st,))
    # (c) the small search is at L = 60 < 400 and checks no R2/C_506
    # condition: it is a structural illustration only.
    L = 60
    tau = int(tau_of(L))
    found = 0
    bestM = 0
    VBASE = ("GGGTTAAGCGAAAAACGAGACATAGACAACTCAAATGGGCAAATAGATATCCTAGTTCTT")
    for U in ("A", "AC", "AAC", "ACG"):
        for m in (2, L // 2, L):
            for qq in (L // 2, L):
                V = (VBASE * 2)[:qq]
                S = U * m + V
                if len(S) < L or not is_primitive(S):
                    continue
                st = component_structure(S, L, tau)
                if all(c[0] <= 3 and c[2] <= 2 for c in st):
                    found += 1
                    bestM = max([bestM] + [c[1] for c in st])
    check(found > 0, "I: the structural search finds a small-component word")
    check(bestM == 1, "I: every such word found has M_G = 1 (max %d)" % bestM)

    # (d) triple components CAN exist structurally outside R2_small
    # (L = 20, h = 28 >= 6L/5): the explicit example below has a
    # (size 3, M_G 3, diameter 2) component.  M_G = 3 forces m_w = 1 for
    # its three windows.  Whether one exists inside R2_small at L >= 400
    # is OPEN.
    L = 20
    S = "ATCAATCAATCAATCTATCAATCAATCAA"
    st = component_structure(S, L, int(tau_of(L)))
    check((3, 3, 2) in st, "I: explicit triple component at L=20, got %s" % (st,))
    check(len(S) >= (6 * L + 4) // 5, "I: L=20 example has h >= 6L/5")


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------
def main():
    block_a()
    block_b()
    block_c()
    res = block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    print("verify_506_r2_sup6.py: all %d exact checks passed" % checks)
    print("  L_suff triple = %s" % res[0])
    print("  L_suff pair   = %s" % res[1])
    print("  crossings     = %s" % {k: (len(str(v[0])), len(str(v[1])))
                                    for k, v in res[2].items()})


if __name__ == "__main__":
    main()
