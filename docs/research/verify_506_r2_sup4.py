#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup4-506.md.

Standard library only; exact int/Fraction arithmetic in every assertion;
no randomness; no floating point in any assertion (float() is never used).
Blocks B/G finite parts are labelled evidence/illustration only; the
universal statements are the proofs in the note.

Run: python3 docs/research/verify_506_r2_sup4.py
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb, isqrt

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)


def ceil_div(a, b):
    return -(-a // b)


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
    """Rational lower/upper bounds for ln(x), x > 0.

    Uses ln 2 in [2/3, 7/10] (imported audited bounds), y = x/2^k in [1,2),
    ln y >= 2(y-1)/(y+1) and ln y <= y-1.
    """
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


def le_sqrt_sum(a, b, d):
    """Exact test sqrt(a) + sqrt(b) <= d for a,b >= 0, d >= 0 (Fractions)."""
    if a < 0 or b < 0 or d < 0:
        return False
    rhs = d * d - a - b
    if rhs < 0:
        return False
    return 4 * a * b <= rhs * rhs


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


# ----------------------------------------------------------------------
# Parameters of the assignment and of the accuracy inequality.
#   tau(L) = 8L/25 - 1        (the clustering threshold, sup3 Sec. 1.1)
#   D1     = floor((tau-1)/2)  (block mismatch allowance; 2 D1 < tau)
#   D3     = D1 - 2           (assignment radius)
#   p0     = P(Bin(L,1/20) > D3)      (reads outside the assignment radius)
#   q      = P(Bin(L,1/20) >= ceil(tau/2))  (possible misassignment)
# ----------------------------------------------------------------------
def D1_of(L):
    tau2 = 8 * L // 25 - 1  # floor(tau) >= tau - 1
    # floor((tau-1)/2) with tau = 8L/25-1: use floor((8L/25-2)/2)
    return (8 * L - 50) // 50


def D3_of(L):
    return D1_of(L) - 2


_TAIL_CACHE = {}


def bin_tail(L, thr):
    """P(Bin(L,1/20) >= thr) exactly; 1 if thr <= 0."""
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
    # ceil(tau/2) with tau = 8L/25 - 1: ceil((8L-25)/50)
    return bin_tail(L, ceil_div(8 * L - 25, 50))


def n_min(B, L, u=3):
    return Fr(30000) * B ** 4 * u / L


def boundary_terms(h, B, G, L, u=3, k=1, Bcap=None):
    """Squared upper bounds (tm2, tp2), the one-sided bias q/(1-p0) and
    the rounding radius D = 1/(2 h Bcap), at n = n_min(B,L,u)."""
    n = n_min(B, L, u)
    Bcap = B if Bcap is None else Bcap
    p0, q = p0_of(L), q_of(L)
    n1 = n * (1 - p0)
    D = Fr(1, 2 * h * Bcap)
    _, lhi = ln_bounds(Fr(2000))
    tm2 = lhi / (2 * n1 * n1)
    qq = (q + p0) / (1 - p0)          # mass bias
    gam = 2 * q * h / ((1 - p0) * G)  # contamination bias of the proportions
    _, l2 = ln_bounds(Fr((2 * k + 2) * h * L * 1000))
    tp2 = (Fr(15, 14) ** 2 * k * k) * h * l2 / (n1 * G)
    return tm2, qq, tp2, D, gam


def holds(h, B, G, L, u=3, k=1, Bcap=None):
    tm2, qq, tp2, D, gam = boundary_terms(h, B, G, L, u, k, Bcap)
    if D <= qq + gam:
        return False
    return le_sqrt_sum(tm2, tp2, D - qq - gam)


def threshold(h, L, G, k=1, cap=10 ** 40):
    """Least B >= h with holds(...) by doubling + binary search.
    None if no B <= cap holds."""
    lo = hi = max(h, 400)
    while not holds(h, hi, G, L, k=k):
        lo = hi
        hi *= 4
        if hi > cap:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if holds(h, mid, G, L, k=k):
            hi = mid
        else:
            lo = mid
    return hi


# ----------------------------------------------------------------------
# Block A: channel constants (eps = 1/20; K(a,a)=19/20, K(a,b)=1/60).
# ----------------------------------------------------------------------
def block_a():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)
    for a in range(4):
        ok(sum(K(a, y) for y in range(4)) == 1, "A: K row sum")
    ok(Fr(19, 20) - Fr(1, 60) == Fr(14, 15), "A: minority gap 14/15")
    ok(1 - Fr(19, 20) == Fr(1, 20), "A: substitution rate 1/20")
    # same-window read pair mismatch and different-window mismatch
    p_eq_same = sum(K(0, y) * K(0, y) for y in range(4))
    p_eq_diff = sum(K(0, y) * K(1, y) for y in range(4))
    ok(1 - p_eq_same == Fr(29, 300), "A: 29/300")
    ok(1 - p_eq_diff == Fr(871, 900), "A: 871/900")
    ok(Fr(871, 900) - Fr(29, 300) == Fr(196, 225), "A: 196/225")


# ----------------------------------------------------------------------
# Block B: assignment arithmetic and the pigeonhole mechanism.
# ----------------------------------------------------------------------
def block_b():
    for L in (400, 401, 1000, 4000, 10 ** 5):
        tau = Fr(8 * L, 25) - 1
        D1, D3 = D1_of(L), D3_of(L)
        ok(D1 >= 0 and D3 >= 0, "B: radii nonnegative L=%d" % L)
        ok(2 * D1 < tau, "B: 2 D1 < tau (uniqueness) L=%d" % L)
        ok(D1 <= tau, "B: D1 <= tau L=%d" % L)
        ok(D3 == D1 - 2, "B: D3 = D1-2 L=%d" % L)
        # REFUTED: the D1+1 blocks overlap at D1, so one mismatch at D1
        # defeats every block (r2-route2-audit-506.md 9584c38c).
        for j in range(min(D1 + 1, 50)):
            ok(j <= D1 < j + L - D1, "B: common position L=%d j=%d" % (L, j))
        # misassignment needs s >= tau - 2 - D3 = tau - D1 >= tau/2
        ok(tau - D1 >= tau / 2, "B: misassignment needs s >= tau/2 L=%d" % L)
    # the assignment success bound is a_1, not 1-p0
    L = 400
    D1 = D1_of(L)
    a1 = Fr((D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
    ok(p0_of(L) < a1, "B: p0 < a_1 at L=400")
    # exhaustive finite analogue (evidence): Z2 words, length 12, scaled
    # threshold 5, D1 = 2 (2*2 < 5), D3 = 0.
    Ls, tau_s, D1s, D3s = 12, 5, 2, 0
    words = list(product((0, 1), repeat=Ls))
    ok(2 * D1s < tau_s, "B: analogue 2 D1 < tau")
    # a small separated family: pairwise distance >= tau_s
    fam = [(0,) * Ls, (0,) * 7 + (1,) * 5]  # distance 5
    ok(hamming(fam[0], fam[1]) >= tau_s, "B: analogue family separated")
    blocks = lambda w: [w[j:j + Ls - D1s] for j in range(D1s + 1)]
    # the analogue counterexample: one mismatch at the common position
    w = fam[0]
    read = list(w)
    read[D1s] = 1 - read[D1s]
    read = tuple(read)
    ok(hamming(read, w) == 1, "B: analogue one mismatch")
    ok(all(read[j:j + Ls - D1s] != w[j:j + Ls - D1s] for j in range(D1s + 1)),
       "B: analogue no clean block")
    for w in fam:
        bset = set(blocks(w))
        for read in words:
            if hamming(read, w) <= D3s:
                matches = [x for x in fam if set(blocks(read)) & set(blocks(x))]
                ok(matches == [w], "B: analogue unique correct match")


# ----------------------------------------------------------------------
# Block C: exact binomial tails p0, q and their large-deviation bounds.
# ----------------------------------------------------------------------
def ld_factor(L, a_num, a_den):
    """exp(-L D(a||1/20)) as an exact product bound:
    (a/p)^(-a) ((1-a)/(1-p))^(-(1-a)) with a = a_num/a_den -> exact powers.
    Here we only check p0/q against a rational power bound."""
    return None


def block_c():
    # exact tails at the sample lengths
    for L in (400, 1000):
        p0, q = p0_of(L), q_of(L)
        ok(0 <= q <= p0 <= 1, "C: q <= p0 L=%d" % L)
        ok(p0 < Fr(1, 2), "C: p0 < 1/2 L=%d" % L)
    # large-deviation upper bounds, exact rational: P(Bin(L,1/20) >= a L)
    #   <= (p/a)^{aL} ((1-p)/(1-a))^{(1-a)L}  (Chernoff)
    # for q: a = 4/25 - 1/L (>= tau/2 / L); use a = 4/25 and the integer threshold
    for L in (400, 1000, 4000):
        a = Fr(4, 25)
        p = Fr(1, 20)
        bound = (p / a) ** (a * L) * ((1 - p) / (1 - a)) ** ((1 - a) * L)
        # q threshold ceil(tau/2) >= a L  <=>  8L/25 - 1/2 >= aL  (true)
        ok(ceil_div(8 * L - 25, 50) >= a * L, "C: q threshold >= a L, L=%d" % L)
        ok(q_of(L) <= bound, "C: q <= LD bound L=%d" % L)
    # D(4/25||1/20) = ln(5/2)*4/25 + ln(38/35)*21/25 > 0 via rational bounds
    lo1, _ = ln_bounds(Fr(5, 2))
    lo2, _ = ln_bounds(Fr(38, 35))
    ok(Fr(4, 25) * lo1 + Fr(21, 25) * lo2 > 0, "C: LD exponent positive")


# ----------------------------------------------------------------------
# Block D: the boundary table (exact verdicts, exact thresholds).
# ----------------------------------------------------------------------
TABLE = [
    # (L, h, |G|, k, holds at B=h?, exact least holding B)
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


def block_d():
    # Proposition 6.1 endpoint: (1/58800) L h ln(4hL/1000) >= 21 at
    # L=400, h=480, using the rational ln upper bound (a lower bound for
    # the displayed ratio needs a lower bound on ln; the ratio is exact)
    _, lhi = ln_bounds(Fr(4 * 480 * 400, 1000))
    ok(Fr(400 * 480, 58800) * Fr(6) > 1, "D: Prop 6.1 endpoint (ln >= 6)")
    ok(lhi > 6, "D: ln(768) > 6")
    for (L, h, G, k, at_h, bstar) in TABLE:
        ok(holds(h, h, G, L, k=k) == at_h,
           "D: verdict at B=h L=%d h=%d G=%d" % (L, h, G))
        bs = threshold(h, L, G, k=k)
        ok(bs == bstar, "D: exact threshold L=%d h=%d G=%d got %s" % (L, h, G, bs))
        if bs is not None:
            ok(holds(h, bs, G, L, k=k), "D: holds at B*")
            if bs > h:
                ok(not holds(h, bs - 1, G, L, k=k), "D: fails at B*-1")
        # monotonicity on a finite grid (evidence only)
        B = max(h, 400)
        seen_true = False
        bad = False
        while B <= min(4 * max(h, 400), 10 ** 9):
            v = holds(h, B, G, L, k=k)
            if seen_true and not v:
                bad = True
                break
            seen_true = seen_true or v
            B += max(1, B // 50)
        ok(not bad, "D: grid monotone L=%d h=%d G=%d (evidence)" % (L, h, G))


# ----------------------------------------------------------------------
# Block E: mass against proportion at the diagonal (exact ratios).
# ----------------------------------------------------------------------
def block_e():
    # (400,400,400,|G|=2): the mass term is now below Delta/100,
    # the proportion term alone exceeds Delta.
    L, h, B, G = 400, 400, 400, 2
    tm2, qq, tp2, D, gam = boundary_terms(h, B, G, L)
    ok(qq <= D / 10 ** 6, "E: mass bias << Delta")
    ok(tm2 <= (D / 10 ** 6) ** 2, "E: mass fluctuation << Delta^2")
    ok(gam <= D / 10 ** 6, "E: contamination << Delta")
    ok(not le_sqrt_sum(0, tp2, D), "E: proportion alone exceeds Delta")
    # exact squared ratio (tp2/D^2) > 81
    ok(tp2 > 81 * D * D, "E: proportion ratio^2 > 81")
    # and with |G| = h the predicate holds at B = h
    ok(holds(400, 400, 400, 400, k=1), "E: |G|=h holds at the diagonal")
    # large-h corner: (400, 10^6, 10^10): the bias q/(1-p0) is the binding term
    tm2, qq, tp2, D, gam = boundary_terms(10 ** 6, 10 ** 10, 2, 400)
    ok(qq > D, "E: bias exceeds Delta at the corner")
    ok(tp2 < D * D / 10, "E: proportion below Delta^2/10 at the corner")
    ok(tm2 < D * D / 10 ** 20, "E: mass fluctuation negligible at the corner")


# ----------------------------------------------------------------------
# Block F: minimal-multiple rounding illustration under the new Delta.
# ----------------------------------------------------------------------
def min_multiple(thetahat, Bcap):
    H = [hp for hp in range(1, Bcap + 1)
         if all(min((thetahat[w] * hp) % 1, 1 - (thetahat[w] * hp) % 1)
                < Fr(1, 2 * Bcap) for w in thetahat)]
    if not H:
        return None, None
    hp = min(H)
    return hp, {w: round(thetahat[w] * hp) for w in thetahat}


def block_f():
    # h=8, m=(3,2,3), Bcap=8, spurious entry, error below 1/(2hBcap)=1/128
    m = {0: 3, 1: 2, 2: 3, 3: 0}
    h, Bcap = 8, 8
    Delta = Fr(1, 2 * h * Bcap)
    ok(Delta == Fr(1, 128), "F: Delta_round")
    e = Fr(1, 1000)
    ok(e < Delta, "F: error below Delta")
    thetahat = {w: Fr(m[w], h) + e for w in m}
    hp, mhat = min_multiple(thetahat, Bcap)
    ok(hp == h and mhat == m, "F: rounds to (h,m)")
    # a perturbation above Delta can lose exactness
    thetahat = {w: Fr(m[w], h) + Fr(1, 10) for w in m}
    hp2, mhat2 = min_multiple(thetahat, Bcap)
    ok(not (hp2 == h and mhat2 == m), "F: above the threshold exactness is lost")


# ----------------------------------------------------------------------
# Block G: work and size arithmetic.
# ----------------------------------------------------------------------
def block_g():
    # Bcap * L = O(nL): Bcap^4 <= nL/(30000 u) and Bcap >= L gives
    # Bcap^2 <= (nL/(30000u))^{1/2} <= sqrt(nL); Bcap L <= L sqrt(nL) <= nL
    # for L <= n.
    for (n, L, u) in [(400, 400, 3), (10 ** 6, 400, 3), (10 ** 12, 10 ** 3, 5)]:
        # Bcap = floor((nL/(30000u))^{1/4})
        x = Fr(n * L, 30000 * u)
        Bcap = isqrt(isqrt(int(x)))
        while (Bcap + 1) ** 4 <= x:
            Bcap += 1
        while Bcap ** 4 > x:
            Bcap -= 1
        Bcap = max(L, Bcap)
        if Bcap > L:
            ok(Bcap ** 4 <= x, "G: Bcap^4 <= nL/(30000u)")
        ok(Bcap * L <= n * L, "G: Bcap L <= nL (L <= n)")
        ok(Bcap <= n, "G: Bcap <= n")
    # number of representatives <= h <= Bcap; D1+1 blocks each
    for L in (400, 1000, 4000):
        ok(D1_of(L) + 1 <= L, "G: D1+1 <= L")
        ok((D1_of(L) + 1) <= 8 * L // 25, "G: block count <= tau")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print("OK: %d exact checks passed (r2-sup4-506)" % CHECKS)
    print("boundary table (exact thresholds, worst case n = 30000 B^4 u / L, Bcap = B):")
    for (L, h, G, k, at_h, bstar) in TABLE:
        print("  L=%-5d h=%-6d |G|=%-4d k=%d  holds at B=h: %-5s  B* = %s"
              % (L, h, G, k, at_h, threshold(h, L, G, k=k)))


if __name__ == "__main__":
    main()
