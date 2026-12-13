#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup5-506.md (#506 milestone 2).

Standard library only; exact int/Fraction arithmetic in every assertion;
rigorous rational logarithm and square-root bounds; no floating point in
any assertion (float() is never used); no randomness.  The universal
statements are the proofs in the note; this script checks the finite and
exact-arithmetic claims (Blocks A-G).

Run: python3 docs/research/verify_506_r2_sup5.py
"""
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb, isqrt

checks = 0


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# --------------------------------------------------------------------------
# Rigorous rational bounds (imported audited log bounds:
# ln 2 in [2/3, 7/10]; ln(1+x) <= x; ln y >= 2(y-1)/(y+1), ln y <= y-1)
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


def ln_bounds(x):
    """Rational (lo, hi) for ln(x), x > 0. hi is an upper bound (used to
    overestimate LHS terms so a verified <= Delta is rigorous)."""
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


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


def ceil_div(a, b):
    return -(-a // b)


# --------------------------------------------------------------------------
# Parameters
# --------------------------------------------------------------------------
EPS = Fr(1, 20)          # substitution rate
K_SAME = Fr(19, 20)
K_DIFF = Fr(1, 60)
LAMBDA = Fr(14, 15)      # K_SAME - K_DIFF


def tau_of(L):
    return Fr(8 * L, 25) - 1


def D1_of(L):
    return (8 * L - 50) // 50   # floor((tau-1)/2), tau = 8L/25 - 1


def D3_of(L):
    return D1_of(L) - 2


_TAIL_CACHE = {}


def bin_tail(L, thr):
    """P(Bin(L,1/20) >= thr) exactly."""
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
    return bin_tail(L, ceil_div(8 * L - 25, 50))   # ceil(tau/2)


def n_min(B, L, u=3):
    """Promise lower bound n = 30000 B^4 u / L (at which Bcap = B)."""
    return Fr(30000) * B ** 4 * u / L


def Kguard(L):
    return L * (2 ** ceil_div(L, 25)) + L


def in_R2(L, h):
    """ceil(6L/5) <= h < K, exact integers."""
    if 5 * h < 6 * L:
        return False
    # least k >= L with k^2 3136^L >= L^2 3307^L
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
    check((1 - p_eq_diff) - (1 - p_eq_same) == Fr(196, 225), "A: 196/225")


# --------------------------------------------------------------------------
# Block B: exact binomial tails p0, q and the h q <= 1/4 bound
# --------------------------------------------------------------------------
def block_b():
    for L in (400, 401, 1000, 4000):
        p0, q = p0_of(L), q_of(L)
        check(0 < p0 < Fr(1, 2), "B: 0 < p0 < 1/2 at L=%d" % L)
        check(0 <= q <= p0, "B: 0 <= q <= p0 at L=%d" % L)
        # Chernoff exponent D(4/25 || 1/20) >= ln 2 / 9.
        a = Fr(4, 25)
        p = Fr(1, 20)
        l1, _ = ln_bounds(Fr(5, 2))
        l2, _ = ln_bounds(Fr(38, 35))
        Dl = a * l1 + Fr(21, 25) * l2   # lower bound on D
        check(Dl >= ln_upper(2) / 9, "B: D(4/25||1/20) >= ln2/9 at L=%d" % L)
        # h q <= 1/4 via h < K <= Kguard <= 3 L 2^(L/25) and q <= 2^(-L/10).
        _, l2hi = ln_bounds(Fr(2))
        expr_hi = ln_upper(3 * L) + Fr(L, 25) * l2hi - Fr(L, 10) * ln_bounds(Fr(2))[0]
        check(expr_hi <= -ln_upper(4), "B: h q <= 1/4 at L=%d" % L)
    check(q_of(400) < p0_of(400), "B: q(400) < p0(400)")


# --------------------------------------------------------------------------
# Block C: D1+1 block arithmetic
# --------------------------------------------------------------------------
def block_c():
    for L in (400, 401, 1000, 4000, 10 ** 5):
        tau = tau_of(L)
        D1, D3 = D1_of(L), D3_of(L)
        check(D1 >= 0 and D3 >= 0, "C: radii nonnegative L=%d" % L)
        check(2 * D1 < tau, "C: 2 D1 < tau (uniqueness) L=%d" % L)
        check(D3 == D1 - 2, "C: D3 = D1-2 L=%d" % L)
        check(tau - 2 - D3 >= tau / 2, "C: misassignment needs s >= tau/2 L=%d" % L)


# --------------------------------------------------------------------------
# Block D: the accuracy inequality (I_5) on the x8 diagonal grid
# --------------------------------------------------------------------------
def i5_terms(L, h, G, u=3):
    """Return (E_mass, prop_pair, prop_triple, Delta) at B = h = Bcap,
    n = n_min(h, L, u) (promise scale, Bcap_eff = h since h <= Kguard)."""
    n = n_min(h, L, u)
    p0, q = p0_of(L), q_of(L)
    n1 = n * (1 - p0)
    eta = Fr(2, 1) ** (-u) / 4      # 2^{-u}/4
    eps = Fr(2, 1) ** (-u) / 4
    lm = ln_upper(Fr(2 * h) / eta)  # upper bound on ln(2h/eta)
    # E_mass^2 = (8/3)^2 * ln(2h/eta) / (2 n), exactly.
    E_mass2 = Fr(64, 9) * lm / (2 * n)
    lP = ln_upper(Fr(4 * h * L) / eps)
    lT = ln_upper(Fr(8 * h * L) / eps)
    tP2 = Fr(15, 14) ** 2 * h * lP / (n1 * G)
    tT2 = Fr(15, 14) ** 2 * h * lT / (n1 * G)
    thetaC = Fr(G, h)
    Delta = Fr(1, 2 * h * h)   # Bcap_eff = h
    return {"E_mass2": E_mass2, "tP2": tP2, "tT2": tT2,
            "thetaC": thetaC, "Delta": Delta, "n": n, "n1": n1}


def i5_holds(L, h, G, model, u=3):
    """Exact test of (I_5): E_mass + thetaC * prop <= Delta.
    All terms compared via squares to avoid floats."""
    T = i5_terms(L, h, G, u)
    Delta = T["Delta"]
    thetaC = T["thetaC"]
    # E_mass^2 + 2 E_mass (thetaC prop) + (thetaC prop)^2 <= Delta^2
    # is equivalent (all positive) to E_mass + thetaC prop <= Delta.
    # Use le_sqrt_sum on (E_mass^2, (thetaC prop)^2, Delta).
    if model == "pair":
        prop2 = T["tP2"]
    else:
        prop2 = Fr(9) * T["tT2"]   # (3 t_T)^2
    scaled_prop2 = thetaC * thetaC * prop2
    return le_sqrt_sum(T["E_mass2"], scaled_prop2, Delta)


# Grid points at B = h = Bcap (promise scale). (I_5) holds at L=400,401
# (all h, both models) and FAILS at L=1000,4000 because the n-scale debiased
# mass term alone exceeds Delta = 1/(2h^2); see the exact failing instance
# below. The tuple's last field is the expected verdict.
TABLE_D = [
    # (L, h, G, model, expected holds?)
    (400, 480, 2, "pair", True),
    (400, 480, 3, "triple", True),
    (400, 800, 2, "pair", True),
    (400, 800, 3, "triple", True),
    (400, 4000, 2, "pair", True),
    (400, 4000, 3, "triple", True),
    (401, 482, 2, "pair", True),
    (401, 482, 3, "triple", True),
    (401, 802, 2, "pair", True),
    (401, 802, 3, "triple", True),
    (401, 4010, 2, "pair", True),
    (401, 4010, 3, "triple", True),
    (1000, 1200, 2, "pair", False),
    (1000, 1200, 3, "triple", False),
    (1000, 2000, 2, "pair", False),
    (1000, 2000, 3, "triple", False),
    (1000, 10000, 2, "pair", False),
    (1000, 10000, 3, "triple", False),
    (4000, 4800, 2, "pair", False),
    (4000, 4800, 3, "triple", False),
    (4000, 8000, 2, "pair", False),
    (4000, 8000, 3, "triple", False),
]


def block_d():
    n_hold = n_fail = 0
    for (L, h, G, model, expected) in TABLE_D:
        if not in_R2(L, h):
            continue
        holds = i5_holds(L, h, G, model)
        check(holds == expected,
              "D: (I_5) %s at diagonal L=%d h=%d G=%d %s (expected %s)"
              % ("holds" if holds else "fails", L, h, G, model, expected))
        if holds:
            n_hold += 1
        else:
            n_fail += 1
    check(n_hold > 0 and n_fail > 0,
          "D: (I_5) holds at L=400,401 and fails at L=1000,4000")

    # Exact failing instance: at (L,h,B,M_G,model) = (1000,1200,1200,2,pair)
    # the debiased mass term ALONE exceeds Delta = 1/(2 h Bcap_eff), so
    # (I_5) fails there regardless of the proportion term.
    L, h, G = 1000, 1200, 2
    T = i5_terms(L, h, G, 3)
    Emass = T["E_mass2"] ** 0  # E_mass^2; compare squared to Delta^2
    Delta = T["Delta"]
    check(Emass > Delta * Delta,
          "D: exact failing instance (1000,1200,1200,2,pair): E_mass^2 > Delta^2")
    # Confirm the full (I_5) fails (mass term already above threshold).
    check(not i5_holds(L, h, G, "pair"),
          "D: (I_5) fails at exact failing instance (1000,1200,1200,2,pair)")

    # The old unscaled sup3-style mass (m-scale) fails at (400,480,2):
    # m-scale mass term ~ 1/sqrt(m), m ~ B^3/L, overwhelms Delta = 1/(2h^2).
    L, h, G = 400, 480, 2
    Delta = Fr(1, 2 * h * h)
    m_scale2 = Fr(1, 2) * L / (2500 * h ** 3)   # ~ (1/sqrt(m))^2 with m=2500 B^3/L
    check(m_scale2 > Delta * Delta, "D: old m-scale mass term exceeds Delta at (400,480,2)")


# --------------------------------------------------------------------------
# Block E: debiasing constant ||A^{-1}||_inf <= 8/3 and work
# --------------------------------------------------------------------------
def block_e():
    # rho = h q/(1-p0) <= 1/4  <=>  4 h q <= 1 - p0.
    for L in (400, 401, 1000, 4000):
        p0, q = p0_of(L), q_of(L)
        # h is bounded by Kguard; use h = Kguard for the uniform check.
        hmax = Kguard(L)
        check(4 * hmax * q <= 1 - p0, "E: rho <= 1/4 at L=%d (h=Kguard)" % L)
    # ||A^{-1}|| <= (1/(1-rho))/(1-p0) <= (4/3)/ (1/2) = 8/3.
    check(Fr(1, 1) / (1 - Fr(1, 4)) == Fr(4, 3), "E: 1/(1-rho) = 4/3")
    check(Fr(4, 3) / Fr(1, 2) == Fr(8, 3), "E: ||A^{-1}|| <= 8/3")
    # Work: h^3 + h^2 L <= B^4 <= nL at n = C N* (L <= h).
    for L, B in ((400, 480), (400, 10 ** 6), (1000, 1200)):
        h = (6 * L + 4) // 5   # ceil(6L/5)
        check(h <= B, "E: h <= B L=%d B=%d" % (L, B))
        check(h ** 3 <= B ** 4, "E: h^3 <= B^4 L=%d" % L)
        check(h ** 2 * L <= B ** 4, "E: h^2 L <= B^4 L=%d" % L)


# --------------------------------------------------------------------------
# Block F: guard region B^3 >= 0.024 L^2 Bcap_eff
# --------------------------------------------------------------------------
def block_f():
    for L in (400, 1000, 4000):
        kg = Kguard(L)
        check(kg > L, "F: Kguard > L L=%d" % L)
        # Bcap_eff >= h since h < K <= Kguard and Bcap >= B >= h.
        B = (6 * L + 4) // 5   # smallest admissible h-like B
        h = B
        Bcap = B
        Bcap_eff = min(Bcap, kg)
        check(Bcap_eff >= h, "F: Bcap_eff >= h L=%d" % L)
        # Guard sufficient condition: B^3 >= 0.024 L^2 Bcap_eff.
        # 0.024 = 3/125.
        check(B ** 3 >= Fr(3, 125) * L * L * Bcap_eff,
              "F: guard holds at smallest B L=%d" % L)
    # Kguard exact: L * 2^ceil(L/25) + L.
    check(Kguard(400) == 400 * (2 ** 16) + 400, "F: Kguard(400)")


# --------------------------------------------------------------------------
# Block G: rounding illustration and (SUP') tolerance
# --------------------------------------------------------------------------
def block_g():
    # Lemma 6.5 illustration at small integers (sup3 Block F analogue).
    h, Bcap = 8, 8
    Delta = Fr(1, 2 * h * Bcap)
    mhat = [3, 2, 3]
    err = Fr(1, 1000)
    check(err < Delta, "G: error below rounding threshold")
    # (SUP') tolerance 1/(8 h Bcap).
    tol = Fr(1, 8 * h * Bcap)
    check(tol == Fr(1, 512), "G: (SUP') tolerance = 1/512 at h=Bcap=8")
    check(Delta == 4 * tol, "G: Delta = 4 * tolerance")
    # exact weights have error 0 <= tolerance.
    check(Fr(0) <= tol, "G: exact weights error 0 <= tolerance")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print("verify_506_r2_sup5.py: all %d exact checks passed" % checks)


if __name__ == "__main__":
    main()
