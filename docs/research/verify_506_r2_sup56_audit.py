#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup56-audit-506.md (#506 milestone 2).

Independent audit of the sup5 and sup6 notes.  Standard library only;
exact int/Fraction arithmetic in every assertion; rigorous rational
logarithm and square-root bounds; no floating point in any assertion; no
randomness.  Written from the definitions, not by importing the audited
verifiers.

The universal statements are the arguments in the notes and the audit; this
script checks the finite and exact-arithmetic claims, the recorded numbers,
and the exact counterexamples/repairs (Blocks A-L).

Run: python3 docs/research/verify_506_r2_sup56_audit.py
"""
from fractions import Fraction as Fr
from math import comb

checks = 0


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# --------------------------------------------------------------------------
# Rational logarithm bounds.  (i) The coarse audited bounds
# ln 2 in [2/3, 7/10], ln(1+x) <= x, ln y >= 2(y-1)/(y+1), ln y <= y-1.
# (ii) A high-precision rational atanh series with a geometric tail bound.
# --------------------------------------------------------------------------

def floor_log2(x):
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    return k


def ln_bounds_coarse(x):
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


def _ln_unit(y, terms):
    """Rigorous (lo, hi) for ln y, 1 <= y <= 2, by the atanh series."""
    z = (y - 1) / (y + 1)
    z2 = z * z
    s = Fr(0)
    p = z
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= z2
    lo = 2 * s
    # tail: 2 * sum_{j>=terms} z^{2j+1}/(2j+1) <= 2 z^{2 terms+1}/((2 terms+1)(1-z^2))
    tail = 2 * p / ((2 * terms + 1) * (1 - z2))
    return lo, lo + tail


def ln_bounds_precise(x, terms=70):
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    l2lo, l2hi = _ln_unit(Fr(2), terms)
    ylo, yhi = _ln_unit(y, terms)
    if k >= 0:
        return k * l2lo + ylo, k * l2hi + yhi
    # k < 0: subtract |k| ln 2
    return -(-k) * l2hi + ylo, -(-k) * l2lo + yhi


def ln_upper_coarse(x):
    return ln_bounds_coarse(x)[1]


def ln_lower_precise(x):
    return ln_bounds_precise(x)[0]


# --------------------------------------------------------------------------
# Exact square-root comparisons
# --------------------------------------------------------------------------

def le_sqrt_sum(a, b, d):
    """Exact test sqrt(a) + sqrt(b) <= d for a, b, d >= 0 (Fractions)."""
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


def pow2_neg_bound(L, kbits_extra=64):
    """Rigorous (lo, hi) rationals for 2^{-L/20}.

    x = 2^{-L/20}; a/2^K <= x < (a+1)/2^K with a = floor(x 2^K) located by
    exact integer comparison t <= x  <=>  t^20 <= 2^{-L} (t >= 0).
    K = L + kbits_extra keeps the integers about 20*K bits (small L only).
    """
    K = L + kbits_extra
    # find floor(x * 2^K) = floor(2^{K - L/20})
    lo, hi = 0, 1
    while (hi ** 20) << L <= 1 << (20 * K):
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid ** 20) << L <= 1 << (20 * K):
            lo = mid
        else:
            hi = mid - 1
    return Fr(lo, 2 ** K), Fr(lo + 1, 2 ** K)


# --------------------------------------------------------------------------
# The read model quantities
# --------------------------------------------------------------------------

EPS_SUB = Fr(1, 20)
K_SAME = Fr(19, 20)
K_DIFF = Fr(1, 60)
C_B = Fr(1, 52500)          # audited X5(2)
C0 = 1575000000             # sup3/sup5/sup6 constant


def tau_of(L):
    return Fr(8 * L, 25) - 1


def D1_of(L):
    return (8 * L - 50) // 50          # floor((tau-1)/2)


def D3_of(L):
    return D1_of(L) - 2


_TAIL = {}


def bin_tail(L, thr):
    """P(Bin(L, 1/20) >= thr), exact."""
    key = (L, thr)
    if key in _TAIL:
        return _TAIL[key]
    if thr <= 0:
        return Fr(1)
    tot = Fr(0)
    for s in range(thr, L + 1):
        tot += comb(L, s) * Fr(1, 20) ** s * Fr(19, 20) ** (L - s)
    _TAIL[key] = tot
    return tot


def p0_of(L):
    return bin_tail(L, D3_of(L) + 1)


def q_note(L):
    """q as defined in sup5/sup6: threshold ceil(tau/2)."""
    return bin_tail(L, ceil_div(8 * L - 25, 50))


def misassign_threshold(L):
    """Integer threshold for a misassignment from the triangle inequality:
    s >= tau - 2 - D1."""
    x = tau_of(L) - 2 - D1_of(L)
    return ceil_div(x.numerator, x.denominator)


def q_misassign(L):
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
    return Fr(C) * C_B * Fr(B) ** 4 * u / L


def Bcap_of(n, L, u):
    return max(L, four_root_floor(Fr(n) * L / (30000 * u)))


def Bcap_eff(Bcap, L):
    return min(Bcap, Kguard(L))


def Delta_of(h, Beff):
    return Fr(1, 2 * h * Beff)


# --------------------------------------------------------------------------
# (I_5) of sup5 and (I_6) of sup6
# --------------------------------------------------------------------------

def i5_holds(L, h, G, model, u=3):
    """Exact (I_5) at B = h = Bcap (the grid setting), with coarse ln bounds."""
    n = promise_n(C0, h, L, u)
    Bcap = Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    p0 = p0_of(L)
    n1 = n * (1 - p0)
    eta = Fr(2) ** (-u) / 4
    eps = eta
    lm = ln_upper_coarse(Fr(2 * h) / eta)
    Em2 = Fr(64, 9) * lm / (2 * n)
    lP = ln_upper_coarse(Fr(4 * h * L) / eps)
    lT = ln_upper_coarse(Fr(8 * h * L) / eps)
    if model == "pair":
        prop2 = Fr(15, 14) ** 2 * h * lP / (n1 * G)
    else:
        prop2 = Fr(9) * Fr(15, 14) ** 2 * h * lT / (n1 * G)
    theta = Fr(G, h)
    return le_sqrt_plus(Em2, Fr(0), theta * theta * prop2, Delta_of(h, Beff))


def _i6_with_v(L, h, G, model, u, v):
    n = promise_n(C0, h, L, u)
    Bcap = Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    Lam = ln_upper_coarse(Fr(2 * h) / (Fr(2) ** (-u) / 4))
    Em2 = 2 * v * Lam / n
    lin = Fr(22, 9) * Lam / n
    eps = Fr(2) ** (-u) / 4
    n1 = n * (1 - p0_of(L))
    if model == "pair":
        prop2 = Fr(15, 14) ** 2 * h * ln_upper_coarse(Fr(4 * h * L) / eps) / (n1 * G)
    else:
        prop2 = Fr(9) * Fr(15, 14) ** 2 * h * ln_upper_coarse(Fr(8 * h * L) / eps) / (n1 * G)
    theta = Fr(G, h)
    return le_sqrt_plus(Em2, lin, theta * theta * prop2, Delta_of(h, Beff))


def i6_holds(L, h, G, model, u=3):
    """Verdict of (I_6) with v = theta(1-theta) + 2^{-L/20}, exact.

    The 2^{-L/20} term is bracketed by exact rationals and the predicate is
    monotone in v; the two bracket verdicts must agree.
    """
    theta = Fr(G, h)
    base = theta * (1 - theta)
    lo, hi = pow2_neg_bound(L)
    r_lo = _i6_with_v(L, h, G, model, u, base + lo)
    r_hi = _i6_with_v(L, h, G, model, u, base + hi)
    check(r_lo == r_hi, "(I_6) verdict decided by the 2^{-L/20} bracket at L=%d G=%d" % (L, G))
    return r_lo


# --------------------------------------------------------------------------
# Block A: channel constants
# --------------------------------------------------------------------------

def block_a():
    letters = range(4)
    K = [[K_SAME if a == b else K_DIFF for b in letters] for a in letters]
    for a in letters:
        check(sum(K[a]) == 1, "A: channel row sums to 1")
    check(K_SAME - K_DIFF == Fr(14, 15), "A: lambda = 14/15")
    check(1 - sum(K[0][y] * K[0][y] for y in letters) == Fr(29, 300),
          "A: same-letter mismatch probability 29/300")
    check(1 - sum(K[0][y] * K[1][y] for y in letters) == Fr(871, 900),
          "A: different-letter mismatch probability 871/900")


# --------------------------------------------------------------------------
# Block B: the misassignment threshold and the corrected tail q'
# --------------------------------------------------------------------------

def block_b():
    for L in (400, 401, 714, 715, 1000, 4000):
        tau, D1 = tau_of(L), D1_of(L)
        # the note's Lemma 5.2 says s >= tau/2; the triangle inequality only
        # gives s >= tau - 2 - D1.
        check(tau - 2 - D1 < tau / 2,
              "B: misassignment threshold tau-2-D1 < tau/2 at L=%d" % L)
        check(tau - 2 - D1 >= Fr(4 * L, 25) - 2,
              "B: tau-2-D1 >= 4L/25-2 at L=%d" % L)
        q, qp, p0 = q_note(L), q_misassign(L), p0_of(L)
        check(q <= qp, "B: corrected q' >= note's q at L=%d" % L)
        check(qp <= p0, "B: corrected q' <= p0 at L=%d" % L)
        h = Kguard(L)
        # h q' <= 2^{-L/20}  <=>  (h q')^20 <= 2^{-L}
        check((h * qp) ** 20 <= Fr(1, 2 ** L),
              "B: h q' <= 2^{-L/20} at L=%d" % L)
        check(4 * h * qp <= 1 - p0,
              "B: rho' = h q'/(1-p0) <= 1/4 at L=%d" % L)
    check(q_misassign(400) > q_note(400), "B: q' differs from q at L=400")
    # REFUTED by the R2 route audit (9584c38c) after this audit: the D1+1
    # blocks overlap at position D1, so D_jj >= 1-p0 and ||A^{-1}|| <= 8/3
    # are false for the block assignment; what holds is A_GG <= a and
    # ||A^{-1}|| >= 1/(a+hq).
    L = 400
    tau, D1 = tau_of(L), D1_of(L)
    a = 3 * Fr((D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
    p0 = p0_of(L)
    hq = Fr(1, 2 ** (L // 20))
    check(a < 1 - p0, "B: a < 1-p0 (the D_jj bound contradicts 1-p0)")
    check((a + hq) * 10 ** 5 < 1, "B: 1/(a+hq) > 1e5")


# --------------------------------------------------------------------------
# Block C: the variance correction budget (Lemma 2.1 of sup6)
# --------------------------------------------------------------------------

def block_c():
    for L in (400, 401, 714, 715, 1000, 4000):
        h = Kguard(L)
        q, qp, p0 = q_note(L), q_misassign(L), p0_of(L)
        # The note's Block C checks, with its q:
        t1 = Fr(32, 3) * h * q
        t2 = h * p0
        t3 = (Fr(16, 3) * h * q) ** 2
        for t, name in ((t1, "(32/3) h q"), (t2, "h p0"), (t3, "(16 h q/3)^2")):
            check(t ** 20 <= Fr(1, 2 ** L),
                  "C: %s <= 2^{-L/20} at L=%d" % (name, L))
        # With the correct misassignment tail q' the crude bound fails:
        if L == 400:
            check((Fr(32, 3) * h * qp) ** 20 > Fr(1, 2 ** L),
                  "C: (32/3) h q' > 2^{-L/20} at L=400")
        # A repaired sufficient bound: with S = sum |c_i| <= 1/(1-2q'),
        # the corrections are at most 4 p0 + 8 q' + 16 q'^2.
        repair = 4 * p0 + 8 * qp + 16 * qp ** 2
        check(repair ** 20 <= Fr(1, 2 ** L),
              "C: repaired correction bound <= 2^{-L/20} at L=%d" % L)


# --------------------------------------------------------------------------
# Block D: the identity sum_j c_j = 1 used in Lemma 2.1 is false
# --------------------------------------------------------------------------

def block_d():
    # A = [[3/4, 1/8], [1/4, 7/8]] is column-stochastic, D >= 3/4,
    # off-diagonal <= 1/4.  c = first row of A^{-1}.
    a, b, c_, d = Fr(3, 4), Fr(1, 8), Fr(1, 4), Fr(7, 8)
    check(a + c_ == 1 and b + d == 1, "D: A is column-stochastic")
    det = a * d - b * c_
    check(det == Fr(5, 8), "D: det = 5/8")
    crow = (d / det, -b / det)
    check(sum(crow) == Fr(6, 5), "D: sum_j c_j = 6/5 != 1")
    # c^T A = e_1 indeed:
    check(crow[0] * a + crow[1] * c_ == 1, "D: c^T A = e_1, first coordinate")
    check(crow[0] * b + crow[1] * d == 0, "D: c^T A = e_1, second coordinate")
    # and 1^T A = 1^T holds, so the implication in the proof is the false step
    check(a + c_ == 1 and b + d == 1, "D: 1^T A = 1^T holds")


# --------------------------------------------------------------------------
# Block E: (I_5) grid, the recorded failing instance, and the tolerance
# --------------------------------------------------------------------------

TABLE_I5 = [
    (400, 480, 2, "pair", True), (400, 480, 3, "triple", True),
    (400, 800, 2, "pair", True), (400, 800, 3, "triple", True),
    (400, 4000, 2, "pair", True), (400, 4000, 3, "triple", True),
    (401, 482, 2, "pair", True), (401, 482, 3, "triple", True),
    (401, 802, 2, "pair", True), (401, 802, 3, "triple", True),
    (401, 4010, 2, "pair", True), (401, 4010, 3, "triple", True),
    (1000, 1200, 2, "pair", False), (1000, 1200, 3, "triple", False),
    (1000, 2000, 2, "pair", False), (1000, 2000, 3, "triple", False),
    (1000, 10000, 2, "pair", False), (1000, 10000, 3, "triple", False),
    (4000, 4800, 2, "pair", False), (4000, 4800, 3, "triple", False),
    (4000, 8000, 2, "pair", False), (4000, 8000, 3, "triple", False),
]


def block_e():
    seen_hold = seen_fail = 0
    for (L, h, G, model, expected) in TABLE_I5:
        if not in_R2(L, h):
            continue
        got = i5_holds(L, h, G, model)
        check(got == expected,
              "E: (I_5) at L=%d h=%d G=%d %s expected %s" % (L, h, G, model, expected))
        if got:
            seen_hold += 1
        else:
            seen_fail += 1
    check(seen_hold > 0 and seen_fail > 0, "E: grid has both verdicts")
    # both models already fail at (400,480,120), off the tested |G| in {2,3}
    check(not i5_holds(400, 480, 120, "pair"), "E: (I_5) fails at (400,480,120,pair)")
    check(not i5_holds(400, 480, 120, "triple"), "E: (I_5) fails at (400,480,120,triple)")
    # the tightest holding row is close to the boundary: at (401,482,3,triple)
    # the left side exceeds 0.9 Delta.
    L, h, G = 401, 482, 3
    n = promise_n(C0, h, L, 3)
    p0 = p0_of(L)
    n1 = n * (1 - p0)
    eps = Fr(2) ** -3 / 4
    Em2 = Fr(64, 9) * ln_upper_coarse(Fr(2 * h) / eps) / (2 * n)
    prop2 = Fr(9) * Fr(15, 14) ** 2 * h * ln_upper_coarse(Fr(8 * h * L) / eps) / (n1 * G)
    theta = Fr(G, h)
    check(not le_sqrt_sum(Em2, theta * theta * prop2, Fr(9, 10) * Delta_of(h, h)),
          "E: (401,482,3,triple) is within 10% of the boundary")
    # Exact failing instance: mass term alone exceeds Delta.
    L, h, G = 1000, 1200, 2
    n = promise_n(C0, h, L, 3)
    lm = ln_upper_coarse(Fr(2 * h) / (Fr(2) ** -3 / 4))
    Em2 = Fr(64, 9) * lm / (2 * n)
    check(Em2 > Delta_of(h, h) ** 2,
          "E: (1000,1200,1200,2,pair): E_mass^2 > Delta^2")
    # Delta = 1/(2hBcap) is four times LOOSER than the (SUP') tolerance
    # 1/(8hBcap), so (I_5) does not directly imply the (SUP') weight clause;
    # exact recovery of m (error 0) does.
    for h in (8, 480, 1200):
        check(Delta_of(h, h) == 4 * Fr(1, 8 * h * h),
              "E: Delta = 4 * (SUP') tolerance at h=%d" % h)


# --------------------------------------------------------------------------
# Block F: (I_6) grid, the recorded instance, the crossover and the worst G
# --------------------------------------------------------------------------

def block_f():
    # Table 3.1 rows: all sup5 grid points now hold.
    for L in (400, 401, 1000, 4000):
        for h in (ceil_div(6 * L, 5), 2 * L, 10 * L):
            if not in_R2(L, h):
                continue
            for G in (2, 3):
                check(i6_holds(L, h, G, "pair"),
                      "F: (I_6) pair at L=%d h=%d G=%d" % (L, h, G))
                check(i6_holds(L, h, G, "triple"),
                      "F: (I_6) triple at L=%d h=%d G=%d" % (L, h, G))
    check(i6_holds(1000, 1200, 2, "pair"),
          "F: recorded instance (1000,1200,1200,2,pair) repaired")
    # The M_G = floor(h/2) family crosses at 715.
    def half(L):
        h = ceil_div(6 * L, 5)
        return i6_holds(L, h, h // 2, "pair")
    check(half(714) and not half(715), "F: M_G=floor(h/2) crossover at 715")
    # ... but it is NOT the worst M_G.  At L = 625 every G holds; at L = 626
    # some G already fails.
    def all_hold(L):
        h = ceil_div(6 * L, 5)
        return all(i6_holds(L, h, G, "pair") for G in range(1, h + 1))
    check(all_hold(625), "F: all M_G hold at L=625")
    h = ceil_div(6 * 626, 5)
    check(not i6_holds(626, h, 550, "pair"), "F: M_G=550 fails at L=626")
    check(h == 752, "F: h(626) = 752")
    # and 715 is not the crossover of the worst family: at L=714, G=430 fails
    check(not i6_holds(714, ceil_div(6 * 714, 5), 430, "pair"),
          "F: M_G=430 already fails at L=714")


# --------------------------------------------------------------------------
# Block G: Theorem 3.1's range and the triple proportion term
# --------------------------------------------------------------------------

def block_g():
    def ratio2_triple(L, M=3):
        h = (6 * L + 4) // 5
        n_lb = Fr(30000) * h ** 4 * 3 / L
        ln_lo = ln_lower_precise(Fr(8) * h * L / Fr(1, 8))
        coef = Fr(9) * Fr(15, 14) ** 2
        return 4 * coef * M * ln_lo * h ** 3 / n_lb

    for L in (10 ** 190, 10 ** 1200):
        check(ratio2_triple(L) > 1,
              "G: triple M=3 fails at L=%s" % L)
    L = 10 ** 1200
    h = (6 * L + 4) // 5
    n_lb = Fr(30000) * h ** 4 * 3 / L
    ln_lo = ln_lower_precise(Fr(8) * h * L / Fr(1, 8))
    ratio2_pair = 4 * Fr(15, 14) ** 2 * 3 * ln_lo * h ** 3 / n_lb
    check(ratio2_pair < 1, "G: pair M=3 holds at L=10^1200")
    check(h >= ceil_div(6 * L, 5), "G: h >= ceil(6L/5)")
    check((Fr(3307, 3136)) ** 200 > 2, "G: V^200 > 2, so K > 2L > h")


# --------------------------------------------------------------------------
# Block H: Cramer-Rao thresholds
# --------------------------------------------------------------------------

def cr_x52(L, C=C0, u=3):
    B = h = ceil_div(6 * L, 5)
    n = promise_n(C, B, L, u)
    Bcap = Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    Delta = Delta_of(h, Beff)
    return Fr(1, 5 * n) >= Delta * Delta


def cr_BL(L, C=C0, u=3, log="precise_lower"):
    if log == "coarse_upper":
        lnL = ln_bounds_coarse(Fr(L))[1]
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


def block_h():
    check(not cr_x52(112499), "H: no X5(2)-scale refutation at L=112499")
    check(cr_x52(112500), "H: X5(2)-scale refutation at L=112500")
    # exact by L >= C u/42000: check the closed form
    check(Fr(C0) * 3 / 42000 == 112500, "H: C_0 u/42000 = 112500")
    # B = L: with the coarse log upper bound the threshold is 12008221;
    # with a high-precision rigorous bound the predicate already holds at
    # 12008220, so 12008221 is not an exact property of the true ln L.
    check(not cr_BL(12008220, log="coarse_upper"),
          "H: B=L, coarse bound, 12008220 false")
    check(cr_BL(12008221, log="coarse_upper"),
          "H: B=L, coarse bound, 12008221 true")
    check(cr_BL(12008220, log="precise_upper"),
          "H: B=L with precise ln, 12008220 already refutes")
    # exact threshold with the precise bounds (both sides agree)
    lo, hi = 10 ** 6, 2 * 10 ** 7
    check(not cr_BL(lo, log="precise_upper"), "H: precise threshold search lower end")
    check(cr_BL(hi, log="precise_lower"), "H: precise threshold search upper end")
    while lo < hi:
        mid = (lo + hi) // 2
        if cr_BL(mid, log="precise_lower"):
            hi = mid
        else:
            lo = mid + 1
    check(lo < 12008221, "H: precise B=L threshold is below 12008221 (got %d)" % lo)
    check(not cr_BL(lo - 1, log="precise_upper") and cr_BL(lo, log="precise_lower"),
          "H: %d is the first precise threshold point" % lo)


# --------------------------------------------------------------------------
# Block I: (DET) is not uniform
# --------------------------------------------------------------------------

def block_i():
    L, h, B, MG = 400, 800, 800, 2
    m = Fr(2500 * B ** 3, L)
    J = m * MG / h
    check(J / h ** 2 == Fr(25, 2), "I: J/h^2 = 25/2")
    rhs = 2 * ln_upper_coarse(Fr(8 * L * B) / Fr(1, 1000))
    check(rhs > 43, "I: 2 ln(8 L Bcap/eps) > 43")
    check(J / h ** 2 < rhs, "I: (DET) fails at (400,800,800,2)")
    check(Bcap_eff(B, L) == B, "I: Bcap_eff = B at (400,800)")


# --------------------------------------------------------------------------
# Block J: the rounding threshold
# --------------------------------------------------------------------------

def block_j():
    for h, Bcap in ((8, 8), (480, 480), (480, 1000), (10 ** 6, 10 ** 6)):
        check(2 * h - 1 <= 2 * Bcap, "J: acceptance binds (2h-1 <= 2Bcap) h=%d" % h)
        check(Fr(1, 2 * h * Bcap) <= (Fr(1, h) - Fr(1, 2 * Bcap)) / (h - 1),
              "J: acceptance threshold <= rejection threshold h=%d Bcap=%d" % (h, Bcap))


# --------------------------------------------------------------------------
# Block K: the probability budget of sup5 Theorem 9.1
# --------------------------------------------------------------------------

def block_k():
    budget = Fr(1, 2) + Fr(1, 4) + Fr(1, 4) + Fr(1, 10)
    check(budget == Fr(11, 10), "K: 1/2+1/4+1/4+1/10 = 11/10")
    check(budget > 1, "K: the stated budget exceeds 2^{-u}")
    # a valid reallocation: support 1/2, mass 1/8, proportion 1/8, hash 1/10
    good = Fr(1, 2) + Fr(1, 8) + Fr(1, 8) + Fr(1, 10)
    check(good == Fr(17, 20) and good < 1, "K: reallocation 1/2+1/8+1/8+1/10 < 1")
    # sharper majority: per-block failure 15/1000, D(1/2||15/1000) > 1.3,
    # so support failure at u=3 (nb=4) is <= 2^{-5.2} <= 2/5.
    p = Fr(15, 1000)
    l1 = ln_bounds_coarse(1 / (2 * p))[0]
    l2 = ln_bounds_coarse(1 / (2 * (1 - p)))[0]
    D_low = (l1 + l2) / 2
    check(D_low >= Fr(13, 10), "K: D(1/2||15/1000) >= 1.3")
    check(Fr(1, 2 ** 26) <= (Fr(2, 5)) ** 5,
          "K: 2^{-5.2} <= 2/5 (via 5th powers)")
    total = Fr(2, 5) + Fr(1, 4) + Fr(1, 4) + Fr(1, 10)
    check(total <= 1, "K: sharpened total 0.6+0.4 <= 1")


# --------------------------------------------------------------------------
# Block L: the sup6 verifier's 2^{-(L//20)} proxy is weaker than 2^{-L/20}
# --------------------------------------------------------------------------

def block_l():
    L = 401
    # 2^{-(L//20)} = 2^{-20}; is it >= 2^{-L/20}?  yes, strictly for 20 | L false
    # compare via 20th powers: 2^{-20} >= 2^{-401/20} <=> (2^{-20})^20 >= 2^{-401}
    check(Fr(1, 2 ** 20) ** 20 >= Fr(1, 2 ** 401),
          "L: 2^{-(L//20)} is an upper bound for 2^{-L/20}")
    check(Fr(1, 2 ** 20) ** 20 > Fr(1, 2 ** 401),
          "L: strict at L=401 (proxy is weaker)")
    lo, hi = pow2_neg_bound(401)
    check(lo <= Fr(1, 2 ** 20) and hi > lo, "L: exact bracket at L=401")
    check(hi ** 20 >= Fr(1, 2 ** 401) and lo ** 20 <= Fr(1, 2 ** 401),
          "L: bracket is exact for 2^{-401/20}")


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    block_j()
    block_k()
    block_l()
    print("verify_506_r2_sup56_audit.py: all %d exact checks passed" % checks)


if __name__ == "__main__":
    main()
