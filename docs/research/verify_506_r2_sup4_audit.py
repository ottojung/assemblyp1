#!/usr/bin/env python3
"""Exact audit verifier for docs/research/r2-sup4-506.md.

Independent of the shipped verifier docs/research/verify_506_r2_sup4.py:
every fact below is recomputed from the definitions with exact int /
fractions.Fraction arithmetic.  Standard library only; no floating point in
any assertion; no randomness.

The audited note claims, among other things, an O(nL) worst-case
read-to-component assignment, a misassignment threshold s >= tau/2, an
n-scale component mass, and an exact boundary of the accuracy inequality
(I_ass).  This verifier checks the arithmetic behind those claims and
records exact counterexamples where they fail.

Run: python3 docs/research/verify_506_r2_sup4_audit.py
"""
from fractions import Fraction as Fr
from math import comb, isqrt

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)


def ceil_div(a, b):
    return -(-a // b)


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def floor_log2(x):
    """floor(log2(x)) for a positive Fraction, exactly."""
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    return k


def ln_bounds(x):
    """Rational lower/upper bounds for ln(x), x > 0, using ln 2 in [2/3,7/10],
    y = x/2^k in [1,2), 2(y-1)/(y+1) <= ln y <= y-1."""
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


def le_sqrt_sum(a, b, d):
    """Exact test sqrt(a) + sqrt(b) <= d for a, b, d >= 0 (Fractions)."""
    if a < 0 or b < 0 or d < 0:
        return False
    rhs = d * d - a - b
    if rhs < 0:
        return False
    return 4 * a * b <= rhs * rhs


# ----------------------------------------------------------------------
# The threshold arithmetic of the assignment.
#   tau = 8L/25 - 1,  D1 = floor((tau-1)/2),  D3 = D1 - 2.
# ----------------------------------------------------------------------
def tau_of(L):
    return Fr(8 * L, 25) - 1


def D1_of(L):
    return (8 * L - 50) // 50


def D3_of(L):
    return D1_of(L) - 2


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


_TAIL = {}


def bin_tail(L, thr):
    """P(Bin(L,1/20) >= thr), exactly."""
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


def q_shipped(L):
    """The note's q = P(Bin(L,1/20) >= ceil(tau/2))."""
    return bin_tail(L, ceil_div(8 * L - 25, 50))


def mis_threshold(L):
    """The threshold actually implied by Lemma 2.2(2): tau - 2 - D1."""
    return tau_of(L) - 2 - D1_of(L)


def q_correct(L):
    t = mis_threshold(L)
    return bin_tail(L, ceil_div(t.numerator, t.denominator))


def blocks_of(x, L):
    D1 = D1_of(L)
    return {tuple(x[j:j + L - D1]) for j in range(D1 + 1)}


# ----------------------------------------------------------------------
# The accuracy inequality, in several exact readings.
#   qmode:  'shipped' (q at ceil(tau/2)) or 'correct' (q at ceil(tau-2-D1))
#   logmode:'shipped' (ln(4hL/1000), as displayed) or 'needed'
#           (ln(4hL 2^u 4), the eps = 2^-u/4 of Theorem 5.1)
#   massmode:'shipped' (ln 2000) or 'needed' (ln 2^{u+3})
#   capmode: 'B' (Bcap = B, as in the note's table) or 'eff'
#           (Bcap_eff = min(B, Kguard), the procedure's threshold)
# ----------------------------------------------------------------------
def terms(h, B, G, L, u=3, k=1, qmode="shipped", logmode="shipped",
          massmode="shipped", capmode="B"):
    Bcap = min(B, Kguard(L)) if capmode == "eff" else B
    n = Fr(30000) * B ** 4 * u / L
    p0 = p0_of(L)
    q = q_shipped(L) if qmode == "shipped" else q_correct(L)
    n1 = n * (1 - p0)
    D = Fr(1, 2 * h * Bcap)
    if massmode == "shipped":
        _, lhi = ln_bounds(Fr(2000))
    else:
        _, lhi = ln_bounds(Fr(2) ** (u + 3))
    tm2 = lhi / (2 * n1 * n1)
    qq = (q + p0) / (1 - p0)
    gam = 2 * q * h / ((1 - p0) * G)
    if logmode == "shipped":
        _, l2 = ln_bounds(Fr((2 * k + 2) * h * L * 1000))
    else:
        _, l2 = ln_bounds(Fr((2 * k + 2) * h * L * 4 * 2 ** u))
    tp2 = (Fr(15, 14) ** 2 * k * k) * h * l2 / (n1 * G)
    return tm2, qq, tp2, D, gam


def holds(h, B, G, L, **kw):
    tm2, qq, tp2, D, gam = terms(h, B, G, L, **kw)
    if D <= qq + gam:
        return False
    return le_sqrt_sum(tm2, tp2, D - qq - gam)


def threshold(h, L, G, cap=10 ** 40, **kw):
    """Least B >= h found by doubling + binary search (the note's method)."""
    lo = hi = max(h, 400)
    while not holds(h, hi, G, L, **kw):
        lo = hi
        hi *= 4
        if hi > cap:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if holds(h, mid, G, L, **kw):
            hi = mid
        else:
            lo = mid
    return hi


# The note's table: (L, h, |G|, k, holds at B=h, B*).
TABLE = [
    (400, 400, 2, 1, False, 3659),
    (400, 400, 3, 3, False, 9113),
    (400, 400, 400, 1, True, 400),
    (400, 480, 2, 1, False, 4837),
    (400, 800, 2, 1, False, 10523),
    (400, 10 ** 4, 2, 1, False, 511011),
    (400, 10 ** 6, 2, 1, False, None),
    (1000, 1000, 2, 1, False, 23992),
    (1000, 10 ** 4, 2, 1, False, 793214),
    (4000, 4000, 2, 1, False, 406982),
]


# ----------------------------------------------------------------------
# Block A: channel constants, re-derived from K.
# ----------------------------------------------------------------------
def block_a():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)
    for a in range(4):
        ok(sum(K(a, y) for y in range(4)) == 1, "A: K row sum")
    ok(Fr(19, 20) - Fr(1, 60) == Fr(14, 15), "A: minority gap")
    p_eq_same = sum(K(0, y) * K(0, y) for y in range(4))
    p_eq_diff = sum(K(0, y) * K(1, y) for y in range(4))
    ok(1 - p_eq_same == Fr(29, 300), "A: same-window mismatch")
    ok(1 - p_eq_diff == Fr(871, 900), "A: different-window mismatch")
    ok(Fr(871, 900) - Fr(29, 300) == Fr(196, 225), "A: difference")


# ----------------------------------------------------------------------
# Block B: the assignment.
# ----------------------------------------------------------------------
def block_b():
    # B1. the arithmetic that is correct
    for L in (400, 401, 1000, 4000, 10 ** 5):
        tau, D1, D3 = tau_of(L), D1_of(L), D3_of(L)
        ok(2 * D1 < tau, "B: 2D1 < tau, L=%d" % L)
        ok(D1 <= tau / 2, "B: D1 <= tau/2, L=%d" % L)
        ok(D3 == D1 - 2 and D3 >= 0, "B: D3 = D1-2 >= 0, L=%d" % L)

    # B2. the blocks do not partition the L positions
    for L in (400, 1000):
        D1 = D1_of(L)
        ok((D1 + 1) * (L - D1) > L, "B: blocks longer than L in total, L=%d" % L)
        ok(all(j <= D1 <= j + L - D1 - 1 for j in range(D1 + 1)),
           "B: position D1 lies in every block, L=%d" % L)

    # B3. explicit counterexample to Lemma 2.2(1): L=400, w0=A^400,
    #     Y = A^399 with one C at position D1; s=1 <= D3 but no block matches.
    L = 400
    w0 = tuple([0] * L)
    Y = tuple([0] * D1_of(L) + [1] + [0] * (L - D1_of(L) - 1))
    ok(hamming(Y, w0) == 1, "B: counterexample s = 1")
    ok(hamming(Y, w0) <= D3_of(L), "B: counterexample s <= D3")
    ok(not (blocks_of(Y, L) & blocks_of(w0, L)),
       "B: counterexample has no exact block (Lemma 2.2(1) false)")

    # B4. the threshold actually implied by the distance argument
    for L in (400, 401, 1000, 4000):
        tau = tau_of(L)
        T = mis_threshold(L)
        ok(T < tau / 2, "B: tau-2-D1 < tau/2, L=%d" % L)
        ok(not (T >= tau / 2), "B: note's tau-2-D1 >= tau/2 is false, L=%d" % L)
        ok(tau - D1_of(L) >= tau / 2,
           "B: the verifier checks tau-D1 (not tau-2-D1), L=%d" % L)

    # B5. explicit misassignment at L=400 with s=62 < tau/2.
    #     X = positions 0..62, Z = positions 63..399.
    L = 400
    D1 = D1_of(L)
    Xn = D1          # 63 positions
    w0 = [0] * L
    wp = [0] * L
    Y = [0] * L
    w = [0] * L
    for i in range(Xn):
        w0[i] = 1
        Y[i] = 1
        w[i] = 1
    for i in range(64):          # 64 ones of w0 inside Z
        w0[Xn + i] = 1
    for i in range(64):          # w = w0 except two Z positions
        w[Xn + i] = 0
    for i in range(2, 64):
        w[Xn + i] = 1
    ok(hamming(Y, wp) == D1, "B: misassign d(Y,w0') = D1")
    ok(hamming(w0, wp) == 127, "B: misassign d(w0,w0') = tau")
    ok(hamming(w, w0) == 2, "B: misassign d(w,w0) = 2")
    ok(hamming(Y, w) == 62, "B: misassign s = 62")
    ok(Fr(hamming(Y, w)) < tau_of(L) / 2, "B: misassign s < tau/2")
    ok(bool(blocks_of(Y, L) & blocks_of(wp, L)), "B: misassign Y matches w0'")
    ok(not (blocks_of(Y, L) & blocks_of(w0, L)), "B: misassign Y misses w0")


# ----------------------------------------------------------------------
# Block C: exact tails.
# ----------------------------------------------------------------------
def block_c():
    for L in (400, 401, 1000, 4000):
        p0, q0, q1 = p0_of(L), q_shipped(L), q_correct(L)
        ok(q1 <= p0, "C: corrected q <= p0, L=%d" % L)
        ok(q0 <= q1, "C: shipped q <= corrected q, L=%d" % L)
        ok(q1 < Fr(1, 2), "C: corrected q < 1/2, L=%d" % L)
    ok(q_correct(400) == p0_of(400), "C: corrected q = p0 at L=400")
    ok(q_shipped(400) < p0_of(400), "C: shipped q < p0 at L=400")
    ok(q_correct(400) > 12 * q_shipped(400), "C: corrected/shipped > 12 at 400")
    ok(not (q_correct(400) < p0_of(400)), "C: q < p0 false for corrected q")
    # universal p0 < 1/2 and q <= 1/2 for every L >= 400 by Chernoff:
    # a_L >= 61/400, D(61/400||1/20) > 7/1000, 400 D > ln 2.
    a, p = Fr(61, 400), Fr(1, 20)
    lo1, _ = ln_bounds(a / p)
    lo2, _ = ln_bounds((1 - a) / (1 - p))
    D = a * lo1 + (1 - a) * lo2
    ok(D > Fr(49, 1000), "C: D(61/400||1/20) > 49/1000")
    _, ln2_hi = ln_bounds(Fr(2))
    ok(400 * D > 19, "C: 400 D > 19 (p0, q < e^-19 < 1/2 for all L >= 400)")
    ok(400 * D > ln2_hi, "C: 400 D > ln 2")
    ok(ceil_div(8 * 400 - 25, 50) > D3_of(400) + 1, "C: shipped threshold > D3+1")


# ----------------------------------------------------------------------
# Block D: the boundary.
# ----------------------------------------------------------------------
def block_d():
    # D1. reproduce the shipped table exactly (same conventions)
    for (L, h, G, k, at_h, bstar) in TABLE:
        ok(holds(h, h, G, L, k=k) == at_h, "D: reproduce B=h L=%d h=%d G=%d" % (L, h, G))
        ok(threshold(h, L, G, k=k) == bstar, "D: reproduce B* L=%d h=%d G=%d" % (L, h, G))

    # D2. the displayed (I_ass) is not the predicate the table evaluates
    for (h, L) in ((400, 400), (480, 400), (10 ** 4, 400)):
        _, l_ship = ln_bounds(Fr(4 * h * L * 1000))
        _, l_disp = ln_bounds(Fr(4 * h * L) / 1000)
        ok(l_ship > l_disp, "D: shipped log argument exceeds displayed, h=%d" % h)

    # D3. the predicate needed by Theorem 5.1 (eps = 2^-u/4, u=3) differs
    ok(Fr(4 * 2 ** 3) > Fr(1, 1000) * 4, "D: needed eps log exceeds displayed")
    ok(Fr(1, 1000) == Fr(2, 1000) / 2, "D: mass tail = 1/1000")
    ok(Fr(1, 1000) > Fr(1, 2 ** 8 * 4), "D: mass tail > 2^-8/4")
    ok(Fr(1, 1000) <= Fr(1, 2 ** 7 * 4), "D: mass tail <= 2^-7/4")
    ok(Fr(1, 2) + Fr(3, 4) + Fr(1, 10) == Fr(27, 20), "D: Remark 5.2 sum = 27/20")
    ok(Fr(27, 20) > 1, "D: Remark 5.2 does not give 2^-u")

    # D4. Proposition 6.1: exact constant and endpoint
    c = Fr(15, 14) ** 2 * 8 / 270000
    ok(c == Fr(1, 29400), "D: Prop 6.1 constant is 1/29400")
    ok(Fr(1, 58800) * 2 == c, "D: the note's 1/58800 is half the exact constant")
    lo, hi = ln_bounds(Fr(768))
    ok(lo > 6, "D: ln(768) lower bound > 6")
    ok(hi > 6, "D: ln(768) upper bound > 6")
    ok(Fr(400 * 480, 29400) * 6 > 1, "D: Prop 6.1 endpoint with 1/29400")
    ok(Fr(400 * 480, 58800) * 6 > 1, "D: Prop 6.1 endpoint with 1/58800")

    # D5. "holds for B >= B*" is false: exact failures above B*
    ok(holds(10 ** 4, 511011, 2, 400), "D: (400,1e4,2) holds at 511011")
    ok(not holds(10 ** 4, 2 * 10 ** 7, 2, 400), "D: (400,1e4,2) fails at 2e7")
    ok(2 * 10 ** 7 > 511011, "D: 2e7 > B*")
    ok(2 * 10 ** 7 < Kguard(400), "D: 2e7 is inside the guard cap")
    ok(not holds(10 ** 4, 2 * 10 ** 7, 2, 400, capmode="eff"),
       "D: (400,1e4,2) fails at 2e7 with Bcap_eff")
    ok(holds(480, 4837, 2, 400), "D: (400,480,2) holds at 4837")
    ok(not holds(480, 10143924224, 2, 400), "D: (400,480,2) fails at 10143924224")
    ok(holds(400, 3659, 2, 400), "D: (400,400,2) holds at 3659")
    ok(not holds(400, 15346958336, 2, 400), "D: (400,400,2) fails at 15346958336")

    # D6. the shipped monotonicity grid does not reach B* for these rows
    ok(511011 > 4 * 10 ** 4, "D: grid for (400,1e4,2) ends at 4e4 < B*")

    # D6b. with the corrected q the note's B* for (400,1e4,2) already fails
    ok(not holds(10 ** 4, 511011, 2, 400, qmode="correct"),
       "D: corrected q fails at the note's B*=511011")
    # the predicate the theorem needs has a different threshold at (400,400,2)
    kw = dict(qmode="correct", logmode="needed", massmode="needed")
    ok(holds(400, 3335, 2, 400, **kw), "D: needed predicate holds at 3335")
    ok(not holds(400, 3334, 2, 400, **kw), "D: needed predicate fails at 3334")
    ok(3335 < 3659, "D: needed threshold 3335 < note's 3659")
    ok(holds(480, 4415, 2, 400, **kw), "D: needed predicate holds at 4415")
    ok(not holds(480, 4414, 2, 400, **kw), "D: needed predicate fails at 4414")

    # D7. (DET) and (MAR) are not evaluated anywhere in the note or its
    # verifier.  At B = h the mean cluster count m * M_G / h gives opposite
    # (DET) verdicts for small and all-mass components, so the rows are
    # heterogeneous and none is certified.  (Mean computation, not a bound:
    # no deterministic upper bound below decides the rows.)
    L, h, u = 400, 400, 3
    n = Fr(30000 * h ** 4 * u, L)
    n_b = n // (u + 1)
    U = isqrt(isqrt(int(n_b * L // 192)))
    while Fr((U + 1) ** 4) <= n_b * L / 192:
        U += 1
    while Fr(U ** 4) > n_b * L / 192:
        U -= 1
    m = min(n_b // U, 60 * L * Kguard(L))
    ok(m == 1094224924, "D: exact m at (L,h,B)=(400,400,400), u=3")
    _, ldet = ln_bounds(Fr(8 * L * h * 1000))
    rhs = 2 * ldet
    ok(Fr(m * 2, h) / (h * h) < rhs,
       "D: mean J gives (DET) failure for |G|=2 at B=h")
    ok(Fr(m * h, h) / (h * h) > rhs,
       "D: mean J gives (DET) holding for |G|=h at B=h")
    # the deterministic bound J <= m does not decide either row
    ok(Fr(m, h * h) > rhs, "D: J <= m does not refute (DET)")

    # D8. rows with h = L are outside R2 (h >= ceil(6L/5))
    outside = [(L, h) for (L, h, G, k, a, b) in TABLE if h < ceil_div(6 * L, 5)]
    ok((400, 400) in outside and (1000, 1000) in outside and (4000, 4000) in outside,
       "D: h=L rows are outside R2")
    ok(len(outside) == 5, "D: five table rows are outside R2")

    # D9. the h = 10^6 row: gamma alone exceeds Delta for every B
    #     (Delta <= 1/(2h^2)); the note attributes the failure to qq.
    L, h, G = 400, 10 ** 6, 2
    q, p0 = q_shipped(L), p0_of(L)
    gam = 2 * q * h / ((1 - p0) * G)
    ok(gam > Fr(1, 2 * h * h), "D: gamma > Delta at h=1e6, G=2")
    q = q_correct(L)
    gam = 2 * q * h / ((1 - p0) * G)
    ok(gam > Fr(1, 2 * h * h), "D: gamma > Delta at h=1e6 with corrected q")


# ----------------------------------------------------------------------
# Block E: the mass lower bound and the diagonal decomposition.
# ----------------------------------------------------------------------
def block_e():
    L, h, G = 400, 480, 2
    p0 = p0_of(L)
    q = q_shipped(L)
    true_lower = Fr(19, 20) ** L          # guaranteed: s = 0 is always assigned
    ok(true_lower < Fr(1, 10 ** 8), "E: (19/20)^L < 1e-8")
    ok(1 - p0 > Fr(1, 2), "E: the note's 1-p0 > 1/2")
    theta = Fr(G, h)
    claimed_bias = (q + p0) / (1 - p0)
    ok(claimed_bias < Fr(1, 10 ** 13), "E: the note's bias bound < 1e-13")
    true_neg_bias = theta * (1 - true_lower / (1 - p0))
    ok(true_neg_bias > theta / 2, "E: the true negative bias > theta_C/2")
    ok(true_neg_bias > 10 ** 10 * claimed_bias,
       "E: the true bias exceeds the claimed bound by > 1e10")

    # E2. the theta_C rescaling at the diagonal: the note's t_P is not
    #     multiplied by theta_C, so the "proportion obstruction" is an
    #     artifact of the assembly (x8 Lemma 4.3, audited).
    L, h, B, G = 400, 400, 400, 2
    tm2, qq, tp2, D, gam = terms(h, B, G, L)
    theta = Fr(G, h)
    ok(not le_sqrt_sum(tm2, tp2, D - qq - gam), "E: shipped predicate fails")
    ok(le_sqrt_sum(tm2, theta * theta * tp2, D - qq - gam),
       "E: theta_C-scaled predicate holds at the diagonal")
    # the same at the admissible point (400,480,480,2), h = ceil(6L/5)
    tm2, qq, tp2, D, gam = terms(480, 480, 2, 400)
    theta = Fr(2, 480)
    ok(not le_sqrt_sum(tm2, tp2, D - qq - gam), "E: unscaled fails at (480,480,2)")
    ok(le_sqrt_sum(tm2, theta * theta * tp2, D - qq - gam),
       "E: theta_C-scaled holds at the admissible (480,480,2)")

    # E3. corner (400, 10^6, 10^10)
    L, h, B, G = 400, 10 ** 6, 10 ** 10, 2
    tm2, qq, tp2, D, gam = terms(h, B, G, L)
    ok(qq > D, "E: uncapped bias exceeds Delta at the corner")
    tm2, qq, tp2, D, gam = terms(h, B, G, L, capmode="eff")
    ok(qq < D, "E: capped bias does not exceed Delta at the corner")
    ok(gam > D, "E: contamination exceeds capped Delta at the corner")
    ok(D == Fr(1, 2 * h * Kguard(400)), "E: capped Delta = 1/(2 h Kguard)")


# ----------------------------------------------------------------------
# Block F: minimal-multiple rounding illustration.
# ----------------------------------------------------------------------
def min_multiple(thetahat, Bcap):
    H = [hp for hp in range(1, Bcap + 1)
         if all(min((thetahat[w] * hp) % 1, 1 - (thetahat[w] * hp) % 1) < Fr(1, 2 * Bcap)
                for w in thetahat)]
    if not H:
        return None, None
    hp = min(H)
    return hp, {w: round(thetahat[w] * hp) for w in thetahat}


def block_f():
    m = {0: 3, 1: 2, 2: 3, 3: 0}
    h, Bcap = 8, 8
    ok(Fr(1, 2 * h * Bcap) == Fr(1, 128), "F: Delta_round")
    thetahat = {w: Fr(m[w], h) + Fr(1, 1000) for w in m}
    hp, mhat = min_multiple(thetahat, Bcap)
    ok(hp == h and mhat == m, "F: rounds to (h,m)")
    ok(m[3] == 0, "F: the illustration's spurious entry has multiplicity 0, "
                 "outside Lemma 6.5's Ahat = A_S")


# ----------------------------------------------------------------------
# Block G: work arithmetic.
# ----------------------------------------------------------------------
def block_g():
    # the 2^61-bit polynomial hash union bound: n L^2 / 2^61 <= 2^-u/10?
    for (n, L, u) in ((10 ** 12, 400, 3), (10 ** 18, 400, 3)):
        ok(n * L * L * 10 * 2 ** u > 2 ** 61,
           "G: nL^2 exceeds the 61-bit field budget n=%d" % n)
    # the assignment over all n reads in each of nb = u+1 blocks is O(nuL)
    for u in (3, 10):
        ok(u + 1 > 1, "G: nb = u+1 blocks, u=%d" % u)
    u = 3
    ok(u + 1 == 4, "G: at u=3 the assignment is done four times (or n_b scale)")
    n = Fr(10 ** 12)
    n_b = n // (u + 1)
    ok(n_b * (u + 1) <= n, "G: n_b (u+1) <= n")
    ok(n / n_b > u, "G: n/n_b > u")
    # Bcap L <= nL arithmetic
    for (L, n) in ((400, 10 ** 12), (1000, 10 ** 12)):
        x = Fr(n * L, 30000 * 3)
        Bcap = isqrt(isqrt(int(x)))
        while (Bcap + 1) ** 4 <= x:
            Bcap += 1
        while Bcap ** 4 > x:
            Bcap -= 1
        Bcap = max(L, Bcap)
        ok(Bcap * L <= n * L, "G: Bcap L <= nL L=%d" % L)


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print("OK: %d exact checks passed (r2-sup4 audit)" % CHECKS)


if __name__ == "__main__":
    main()
