#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup5-506.md (#506 milestone 2).

Standard library only; exact int/Fraction arithmetic in every assertion;
rigorous rational logarithm and square-root bounds; no floating point in
any assertion (float() is never used); no randomness.  The universal
statements are the proofs in the note; this script checks the finite and
exact-arithmetic claims (Blocks A-G).

Repaired after the independent audit at a9207093 (r2-sup56-audit-506.md):
the misassignment tail is q = P(Bin(L,1/20) >= ceil(tau-2-D1)) (R-1),
rho <= 1/4 is checked as 4hq <= 1-p0 (R-2), the contamination gamma is
included in (I_5) (R-3), the probability budget is the repaired one
(R-5/R-6), and the (SUP') tolerance comparison is checked in the correct
direction (R-4).  Delta = 1/(2hBcap_eff) is four times LOOSER than the
(SUP') tolerance 1/(8hBcap).

Further repaired after the independent R2 route audit (9584c38c,
r2-route2-audit-506.md): the pigeonhole step of Lemma 5.2(1) is refuted
(the D1+1 blocks overlap at position D1), so D_jj >= 1-p0 and the 8/3
bound are not asserted; Blocks C-E now check the refutation (a < 1-p0,
1/(a+hq) > 1e5, the variance ratio) and the (I_5) grid arithmetic is
labelled conditional on the withdrawn E_mass.

Run: python3 docs/research/verify_506_r2_sup5.py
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
# Rigorous rational bounds (imported audited log bounds:
# ln 2 in [2/3, 7/10]; ln(1+x) <= x; ln y >= 2(y-1)/(y+1), ln y <= y-1),
# plus a high-precision atanh series with a geometric tail bound.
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
    """Rigorous (lo, hi) for ln y, 1 <= y <= 2, by the atanh series."""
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


def ln_bounds_precise(x, terms=70):
    assert x > 0
    k = floor_log2(x)
    y = x / (2 ** k) if k >= 0 else x * (2 ** (-k))
    l2lo, l2hi = _ln_unit(Fr(2), terms)
    ylo, yhi = _ln_unit(y, terms)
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


def misassign_threshold(L):
    """s >= tau - 2 - D1 for a misassignment (R-1)."""
    x = tau_of(L) - 2 - D1_of(L)
    return ceil_div(x.numerator, x.denominator)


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


def bin_tail_num(L, thr):
    """Numerator A with P(Bin(L,1/20) >= thr) = A / 20^L, exactly."""
    if thr <= 0:
        return 20 ** L
    tot = 0
    p19 = 1
    for s in range(L, thr - 1, -1):
        # s = L first: 19^0; going down one s multiplies by 19
        if s < L:
            p19 *= 19
        tot += comb(L, s) * p19
    return tot


def p0_of(L):
    return bin_tail(L, D3_of(L) + 1)


def q_of(L):
    return bin_tail(L, misassign_threshold(L))


def Kguard(L):
    return L * (2 ** ceil_div(L, 25)) + L


def in_R2(L, h):
    """ceil(6L/5) <= h < K, exact integers."""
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


def n_min(B, L, u=3):
    """Promise lower bound n = 30000 B^4 u / L (at which Bcap = B)."""
    return Fr(30000) * B ** 4 * u / L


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
# Block B: corrected tails q, the 4 h q <= 1 - p0 condition (R-1, R-2)
# --------------------------------------------------------------------------
def block_b():
    for L in (400, 401, 714, 715, 1000, 4000):
        p0, q = p0_of(L), q_of(L)
        check(0 < p0 < Fr(1, 2), "B: 0 < p0 < 1/2 at L=%d" % L)
        check(0 <= q <= p0, "B: corrected q <= p0 at L=%d" % L)
        # s0 = ceil(tau-2-D1) is below tau/2 (repair R-1).
        check(misassign_threshold(L) < tau_of(L) / 2,
              "B: corrected threshold < tau/2 at L=%d" % L)
        # 4 h q <= 1-p0 at h = Kguard (repair R-2).
        check(4 * Kguard(L) * q <= 1 - p0,
              "B: 4 h q <= 1-p0 at L=%d" % L)
    # D(61/400 || 1/20) >= 0.073 with the precise log bounds.
    a, p = Fr(61, 400), Fr(1, 20)
    l1 = ln_bounds_precise(a / p)[0]
    l2 = ln_bounds_precise((1 - a) / (1 - p))[0]
    D_low = a * l1 + (1 - a) * l2
    check(D_low >= Fr(73, 1000), "B: D(61/400||1/20) >= 0.073")
    # Exact h q <= 2^{-L/20} for every 400 <= L < 1100 (h = Kguard):
    # (h A / 20^L)^20 <= 2^{-L}  <=>  (h A)^20 2^L <= 20^{20L}.
    for L in range(400, 1100):
        h = Kguard(L)
        A = bin_tail_num(L, misassign_threshold(L))
        check((h * A) ** 20 * 2 ** L <= 20 ** (20 * L),
              "B: h q <= 2^{-L/20} at L=%d" % L)
    # For L >= 1100 the Chernoff exponent 0.073 and h <= 3L 2^{L/25} close:
    # ln(3L) + (L/25)ln2 - 0.073 L <= -(L/20)ln2 at L = 1100, and the left
    # minus right is increasing in L beyond 1/0.0106.
    L = 1100
    lhs = ln_bounds(Fr(3 * L))[1] + Fr(L, 25) * ln_bounds(Fr(2))[1]
    rhs = Fr(-L, 20) * ln_bounds(Fr(2))[0] + Fr(73, 1000) * L
    check(lhs <= rhs, "B: Chernoff closes h q <= 2^{-L/20} for L >= 1100")
    # p0 <= 1/4 from the same exponent: p0 <= exp(-0.073 L) <= 1/4 for
    # L >= 400 since 0.073*400 >= ln 4 (ln 2 <= 7/10).
    check(Fr(73, 1000) * 400 >= 2 * ln_bounds(Fr(2))[1],
          "B: exp(-0.073*400) <= 1/4")
    # At L = 400 the corrected threshold equals D3+1, so q = p0 exactly
    # (the audit's 12.96x the old q = P(>= 64)).
    check(q_of(400) == p0_of(400), "B: q(400) = p0(400)")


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
        # The correct misassignment threshold is tau-2-D1 (R-1), not tau/2.
        s0 = misassign_threshold(L)
        check(s0 >= ceil_div(4 * L, 25) - 3,
              "C: s0 >= 4L/25 - 3 L=%d" % L)
        # REFUTED: the D1+1 blocks overlap (D1 lies in every one), so a
        # read with one mismatch at D1 is not assigned by any block.
        for j in range(min(D1 + 1, 50)):
            check(j <= D1 < j + L - D1, "C: common position L=%d j=%d" % (L, j))
        w = "A" * L
        Y = "A" * D1 + "C" + "A" * (L - D1 - 1)
        check(sum(1 for x, y in zip(Y, w) if x != y) == 1,
              "C: one mismatch L=%d" % L)
        if L in (400, 401, 1000):
            a1 = Fr((D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
            check(p0_of(L) < a1, "C: p0 < a_1 (p0 claim refuted) L=%d" % L)


# --------------------------------------------------------------------------
# Block D: the accuracy inequality (I_5) on the x8 diagonal grid
# --------------------------------------------------------------------------
def i5_terms(L, h, G, u=3):
    """(E_mass^2, prop_pair^2, prop_triple^2, gamma, Delta) at
    B = h = Bcap, n = n_min(h, L, u) (promise scale, Bcap_eff = h)."""
    n = n_min(h, L, u)
    p0 = p0_of(L)
    q = q_of(L)
    n1 = n * (1 - p0)
    eta = Fr(2, 1) ** (-u) / 4      # 2^{-u}/4
    eps = Fr(2, 1) ** (-u) / 4
    lm = ln_upper(Fr(2 * h) / eta)
    E_mass2 = Fr(64, 9) * lm / (2 * n)
    lP = ln_upper(Fr(4 * h * L) / eps)
    lT = ln_upper(Fr(8 * h * L) / eps)
    tP2 = Fr(15, 14) ** 2 * h * lP / (n1 * G)
    tT2 = Fr(15, 14) ** 2 * h * lT / (n1 * G)
    thetaC = Fr(G, h)
    Delta = Fr(1, 2 * h * h)   # Bcap_eff = h
    # R-3: gamma on the high-probability event, with eta' = 2^{-u}/8.
    t = ln_upper(Fr(8 * 2 ** u))
    gamma = 4 * h * q / ((1 - p0) * G) + 16 * h * t / (n * G)
    return {"E_mass2": E_mass2, "tP2": tP2, "tT2": tT2,
            "thetaC": thetaC, "Delta": Delta, "n": n, "n1": n1,
            "gamma": gamma}


def i5_holds(L, h, G, model, u=3):
    """Exact test of repaired (I_5): E_mass + thetaC*prop + gamma <= Delta."""
    T = i5_terms(L, h, G, u)
    Delta = T["Delta"]
    thetaC = T["thetaC"]
    prop2 = T["tP2"] if model == "pair" else Fr(9) * T["tT2"]
    scaled_prop2 = thetaC * thetaC * prop2
    return le_sqrt_plus(T["E_mass2"], T["gamma"], scaled_prop2, Delta)


# Grid points at B = h = Bcap (promise scale).  The tuple's last field is
# the expected verdict.
TABLE_D = [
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
    # CONDITIONAL arithmetic on the withdrawn E_mass (8/3): this records
    # where the conditional predicate holds or fails, not a proof.
    n_hold = n_fail = 0
    for (L, h, G, model, expected) in TABLE_D:
        if not in_R2(L, h):
            continue
        holds = i5_holds(L, h, G, model)
        check(holds == expected,
              "D: conditional (I_5) %s at diagonal L=%d h=%d G=%d %s (expected %s)"
              % ("holds" if holds else "fails", L, h, G, model, expected))
        if holds:
            n_hold += 1
        else:
            n_fail += 1
    check(n_hold > 0 and n_fail > 0,
          "D: conditional (I_5) holds at L=400,401 and fails at L=1000,4000")

    # Off the tested |G| in {2,3}: both models already fail at (400,480,120)
    # (R-19; this is why the grid sentence is qualified).
    check(not i5_holds(400, 480, 120, "pair"),
          "D: (I_5) fails at (400,480,120,pair)")
    check(not i5_holds(400, 480, 120, "triple"),
          "D: (I_5) fails at (400,480,120,triple)")

    # Exact failing instance (1000,1200,1200,2,pair): mass alone > Delta.
    L, h, G = 1000, 1200, 2
    T = i5_terms(L, h, G, 3)
    check(T["E_mass2"] > T["Delta"] * T["Delta"],
          "D: (1000,1200,1200,2,pair): E_mass^2 > Delta^2")
    check(not i5_holds(L, h, G, "pair"),
          "D: (I_5) fails at exact failing instance (1000,1200,1200,2,pair)")

    # The old unscaled sup3-style m-scale mass fails at (400,480,2).
    L, h, G = 400, 480, 2
    Delta = Fr(1, 2 * h * h)
    m_scale2 = Fr(1, 2) * L / (2500 * h ** 3)
    check(m_scale2 > Delta * Delta,
          "D: old m-scale mass term exceeds Delta at (400,480,2)")

    # REFUTATION of the mass claims (audit 9584c38c Sec. 2.4): A_GG <= a
    # contradicts D_jj >= 1-p0; the operator bound is large; the
    # variance lower bound exceeds Delta but is far from 1000 Delta.
    L = 400
    tau, D1 = tau_of(L), D1_of(L)
    a1 = Fr((D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
    a = 3 * a1
    p0, q = p0_of(L), q_of(L)
    h = 480
    B = h
    n = n_min(B, L)
    hq = Fr(1, 2 ** (L // 20))
    check(h * q <= hq, "D: h q <= 2^-L/20")
    check(a < 1 - p0, "D: a < 1-p0 (the two diagonal bounds conflict)")
    check((a + hq) * 10 ** 5 < 1, "D: 1/(a+hq) > 1e5")
    sd_ratio = 4 * h * B * B / (a * n)
    check(sd_ratio > 1, "D: variance lower bound exceeds Delta")
    check(sd_ratio < 1000 ** 2, "D: variance lower bound below 1000 Delta")
    check(3 * h * q < Fr(19 ** L, 20 ** L), "D: hq/D_min < 1/3")


# --------------------------------------------------------------------------
# Block E: debiasing constant ||A^{-1}||_inf <= 8/3 and work
# --------------------------------------------------------------------------
def block_e():
    # rho = h q/(1-p0) <= 1/4 is exactly 4 h q <= 1-p0 (checked in Block B).
    check(Fr(1, 1) / (1 - Fr(1, 4)) == Fr(4, 3), "E: 1/(1-rho) = 4/3")
    # REFUTED: the 8/3 step needs D_jj >= 1-p0, which is false; the lower
    # bound 1/(a+hq) > 1e5 is checked in Block D.  Only the arithmetic of
    # the refuted display is kept.
    check(Fr(4, 3) / Fr(1, 2) == Fr(8, 3),
          "E: 8/3 is the arithmetic of the refuted bound")
    # Work: h^2 L <= n and h^3 <= nL at n >= C N* (L <= h, h <= B).
    for L, B in ((400, 480), (400, 10 ** 6), (1000, 1200)):
        h = (6 * L + 4) // 5   # ceil(6L/5)
        n = n_min(B, L)
        check(h <= B, "E: h <= B L=%d B=%d" % (L, B))
        check(h ** 2 * L <= n, "E: h^2 L <= n L=%d" % L)
        check(h ** 3 <= n * L, "E: h^3 <= nL L=%d" % L)


# --------------------------------------------------------------------------
# Block F: guard region B^3 >= 0.024 L^2 Bcap_eff
# --------------------------------------------------------------------------
def block_f():
    for L in (400, 1000, 4000):
        kg = Kguard(L)
        check(kg > L, "F: Kguard > L L=%d" % L)
        B = (6 * L + 4) // 5
        h = B
        Bcap = B
        Bcap_eff = min(Bcap, kg)
        check(Bcap_eff >= h, "F: Bcap_eff >= h L=%d" % L)
        check(B ** 3 >= Fr(3, 125) * L * L * Bcap_eff,
              "F: guard holds at smallest B L=%d" % L)
    check(Kguard(400) == 400 * (2 ** 16) + 400, "F: Kguard(400)")


# --------------------------------------------------------------------------
# Block G: rounding illustration and (SUP') tolerance direction (R-4)
# --------------------------------------------------------------------------
def block_g():
    h, Bcap = 8, 8
    Delta = Fr(1, 2 * h * Bcap)
    mhat = [3, 2, 3]
    err = Fr(1, 1000)
    check(err < Delta, "G: error below rounding threshold")
    tol = Fr(1, 8 * h * Bcap)
    check(tol == Fr(1, 512), "G: (SUP') tolerance = 1/512 at h=Bcap=8")
    # Repair R-4: Delta is LOOSER than the (SUP') tolerance, not stricter.
    check(Delta == 4 * tol, "G: Delta = 4 * tolerance (not stricter)")
    check(Delta > tol, "G: Delta > tolerance")
    # The weight clause is met because m is recovered exactly (error 0).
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
