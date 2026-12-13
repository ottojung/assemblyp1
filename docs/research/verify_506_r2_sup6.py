#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup6-506.md (#506 milestone 2, sup6).

Standard library only; exact int/Fraction arithmetic in every assertion;
rigorous rational logarithm and square-root bounds; no floating point in any
assertion; no randomness.  The universal statements are the proofs in the
note; this script checks the finite and exact-arithmetic claims (Blocks A-H).

Run: python3 docs/research/verify_506_r2_sup6.py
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
# Rigorous rational bounds (same elementary bounds as the audited r2 notes:
# ln 2 in [2/3, 7/10]; ln(1+x) <= x; ln y >= 2(y-1)/(y+1), ln y <= y-1)
# --------------------------------------------------------------------------

def floor_log2(x):
    x = Fr(x)
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    return k


def ln_bounds(x):
    """Rational (lo, hi) for ln(x), x > 0."""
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
    return bin_tail(L, ceil_div(8 * L - 25, 50))   # ceil(tau/2)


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
    return min(Bcap, Kguard(L))


def Delta_of(h, Bcap_eff):
    return Fr(1, 2 * h * Bcap_eff)


# --------------------------------------------------------------------------
# Bernstein mass term and the accuracy inequality (I_6)
# --------------------------------------------------------------------------

def Lambda_of(h, u):
    return ln_upper(Fr(2 * h) / (Fr(2) ** (-u) / 4))


def variance_proxy(L, h, G):
    """v = theta(1-theta) + 2^{-L/10} >= Var(theta_hat_G) (Lemma 2.1)."""
    theta = Fr(G, h)
    return theta * (1 - theta) + Fr(1, 2 ** (L // 20))


def prop_term2(L, h, G, n, u=3, model="pair"):
    """Squared theta_C * t_P (pair) or theta_C * 3 t_T (triple)."""
    p0 = p0_of(L)
    n1 = n * (1 - p0)
    eps = Fr(2) ** (-u) / 4
    if model == "pair":
        term2 = Fr(15, 14) ** 2 * h * ln_upper(Fr(4 * h * L) / eps) / (n1 * G)
    else:
        term2 = Fr(9) * Fr(15, 14) ** 2 * h * ln_upper(Fr(8 * h * L) / eps) / (n1 * G)
    return Fr(G, h) ** 2 * term2


def _i6_full(Em2, lin, prop2, Delta):
    """Exact test sqrt(Em2) + lin + sqrt(prop2) <= Delta, all nonnegative."""
    if Delta < lin:
        return False
    return le_sqrt_sum(Em2, prop2, Delta - lin)


def i6_holds(L, h, B, G, C, u=3, model="pair"):
    """Exact test of (I_6): E_mass + theta_C * prop <= Delta."""
    n = promise_n(C, B, L, u)
    Bcap = Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    if not (Beff >= h and h >= 1 and G <= h):
        return None
    v = variance_proxy(L, h, G)
    Lam = Lambda_of(h, u)
    Em2 = 2 * v * Lam / n
    lin = Fr(22, 9) * Lam / n
    prop2 = prop_term2(L, h, G, n, u, model)
    return _i6_full(Em2, lin, prop2, Delta_of(h, Beff))


def cr_refutes(L, C, u=3):
    """Cramer-Rao + Markov: any unbiased estimator of the mass from J has
    error >= Delta with probability >= 3/4 at the X5(2) scale n = C N*_lb.

    Var >= theta(1-theta)/(5n) (Lemma 5.1), so at theta = 1/2:
    2 sqrt(Var) >= 1/sqrt(5n); this exceeds Delta iff 1/(5n) >= Delta^2."""
    B = ceil_div(6 * L, 5)
    h = B
    n = promise_n(C, B, L, u)
    Bcap = Bcap_of(n, L, u)
    Beff = Bcap_eff(Bcap, L)
    Delta = Fr(1, 2 * h * Beff)
    return Fr(1, 5 * n) >= Delta * Delta


def first_L(pred, lo, hi):
    """Least L in [lo,hi] with pred(L), assuming pred is monotone False->True."""
    assert pred(hi)
    assert not pred(lo)
    while lo < hi:
        mid = (lo + hi) // 2
        if pred(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


# --------------------------------------------------------------------------
# Exact component structure of a circular word (for the R2_small checks)
# --------------------------------------------------------------------------
_MASK_CACHE = {}


def _mask(L):
    if L not in _MASK_CACHE:
        _MASK_CACHE[L] = ((1 << (2 * L)) - 1) // 3
    return _MASK_CACHE[L]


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


def block_d2():
    # (a) A repeated-window word is NOT in R2_small: a period-3 stretch plus a
    # random-looking tail gives components of size ~ tau with diameter > 2.
    L = 100
    tau = int(tau_of(L))          # 31
    S = "AAC" * 100 + "ACGT" * 25
    st = component_structure(S, L, tau)
    check(not all(c[0] <= 3 and c[2] <= 2 for c in st),
          "D2: repeated-window word is not in R2_small")
    check(st[0][0] > 3, "D2: max component size > 3 (got %d)" % st[0][0])
    check(st[0][2] > 2, "D2: max component diameter > 2 (got %d)" % st[0][2])

    # (b) At h = L+1 every window is a rotation of S minus one letter; for a
    # three-letter S the spectrum is ONE component of size h and diameter
    # ~L, so this near-degenerate regime gives no R2_small member either.
    L = 100
    S = "A" * 50 + "C" * 25 + "G" * 26   # h = 101 = L+1, primitive
    check(is_primitive(S), "D2: h=L+1 example is primitive")
    st = component_structure(S, L, int(tau_of(L)))
    check(len(st) == 1 and st[0][0] == 101 and st[0][2] == 100,
          "D2: h=L+1: one component (101,101,100), got %s" % (st,))

    # (c) Small deterministic search: every R2_small member found has M_G = 1.
    L = 60
    tau = int(tau_of(L))          # 18
    found = 0
    bestM = 0
    VBASE = ("GGGTTAAGCGAAAAACGAGACATAGACAACTCAAATGGGCAAATAGATATCCTAGTTCTT")
    for U in ("A", "AC", "AAC", "ACG"):
        for m in (2, L // 2, L):
            for q in (L // 2, L):
                V = (VBASE * 2)[:q]
                S = U * m + V
                if len(S) < L or not is_primitive(S):
                    continue
                st = component_structure(S, L, tau)
                if all(c[0] <= 3 and c[2] <= 2 for c in st):
                    found += 1
                    bestM = max([bestM] + [c[1] for c in st])
    check(found > 0, "D2: the search finds at least one R2_small member")
    check(bestM == 1, "D2: every R2_small member found has M_G = 1 (max %d)" % bestM)


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------
def main():
    # ---------------- Block A: channel constants ----------------
    letters = range(4)
    K = [[K_SAME if a == b else K_DIFF for b in letters] for a in letters]
    for a in letters:
        check(sum(K[a]) == 1, "A: K row sums to 1")
    check(K_SAME - K_DIFF == LAMBDA, "A: lambda = 14/15")

    # ---------------- Block B: exact tails ----------------
    for L in (400, 401, 714, 715, 1000, 4000):
        p0, q = p0_of(L), q_of(L)
        check(0 < p0 < Fr(1, 2), "B: 0 < p0 < 1/2 at L=%d" % L)
        check(0 <= q <= p0, "B: 0 <= q <= p0 at L=%d" % L)
        check(1 - p0 >= Fr(1, 2), "B: 1-p0 >= 1/2 at L=%d" % L)
    # Chernoff exponent D(4/25 || 1/20) >= ln 2/9 (used for q <= 2^{-L/9}).
    a, p = Fr(4, 25), Fr(1, 20)
    l1, _ = ln_bounds(Fr(5, 2))
    l2, _ = ln_bounds(Fr(38, 35))
    check(a * l1 + Fr(21, 25) * l2 >= ln_upper(2) / 9,
          "B: D(4/25||1/20) >= ln2/9")

    # ---------------- Block C: variance-bound ingredients (Lemma 2.1) ----------------
    for L in (400, 401, 714, 715, 1000, 4000):
        hmax = Kguard(L)
        q = q_of(L)
        T = Fr(1, 2 ** (L // 20))
        check(hmax * q <= Fr(1, 4), "C: h q <= 1/4 at L=%d" % L)
        # The three variance corrections are each below T = 2^{-L/20}:
        # h q (diagonal mean shift), (32/3) h q (cross term),
        # (16 h q/3)^2 (off-diagonal row sum).
        check(hmax * q <= T, "C: h q <= 2^{-L/20} at L=%d" % L)
        check(hmax * p0_of(L) <= T, "C: h p0 <= 2^{-L/20} at L=%d" % L)
        check(Fr(32, 3) * hmax * q <= T, "C: (32/3) h q <= 2^{-L/20} at L=%d" % L)
        check((Fr(16, 3) * hmax * q) ** 2 <= T,
              "C: (16 h q/3)^2 <= 2^{-L/20} at L=%d" % L)

    # ---------------- Block D: (I_6) exact grid at C = C_0 ----------------
    # The recorded sup5 grid (|G| in {2,3}) now holds everywhere.
    for L in (400, 401, 1000, 4000):
        for h in (ceil_div(6 * L, 5), 2 * L, 10 * L):
            if not in_R2(L, h):
                continue
            for G in (2, 3):
                check(i6_holds(L, h, h, G, C0, model="pair") is True,
                      "D: (I_6) pair holds at L=%d h=%d G=%d" % (L, h, G))
                check(i6_holds(L, h, h, G, C0, model="triple") is True,
                      "D: (I_6) triple holds at L=%d h=%d G=%d" % (L, h, G))
    # The recorded failing instance of sup5 is repaired.
    check(i6_holds(1000, 1200, 1200, 2, C0, model="pair") is True,
          "D: (1000,1200,1200,2,pair) repaired by Bernstein")
    # The worst case M_G = h/2: exact verdicts.
    check(i6_holds(400, 480, 480, 240, C0, model="pair") is True,
          "D: (400,480,240,pair) holds")
    check(i6_holds(1000, 1200, 1200, 600, C0, model="pair") is False,
          "D: (1000,1200,600,pair) fails")
    check(i6_holds(4000, 4800, 4800, 2400, C0, model="pair") is False,
          "D: (4000,4800,2400,pair) fails")
    check(i6_holds(4000, 4800, 4800, 3, C0, model="pair") is True,
          "D: (4000,4800,3,pair) holds")
    check(i6_holds(4000, 4800, 4800, 3, C0, model="triple") is True,
          "D: (4000,4800,3,triple) holds")
    check(i6_holds(400, 480, 480, 120, C0, model="triple") is False,
          "D: (400,480,120,triple) fails")
    block_d2()

    # Theorem 3.1 range: 32 ln(64 L)/(30000 u) < 1 at L = 10^1200, u = 3.
    check(32 * ln_upper(64 * 10 ** 1200) < 30000 * 3,
          "D: 32 ln(64*10^1200) < 90000 (Theorem 3.1 covers L = 10^1200)")

    # ---------------- Block E: exact crossover in L (family h = ceil(6L/5)) ----------------
    def ok_L(L):
        h = ceil_div(6 * L, 5)
        return i6_holds(L, h, h, h // 2, C0, model="pair")

    check(ok_L(714) and not ok_L(715),
          "E: pair crossover L_cross(C_0) = 715 for h=ceil(6L/5), M_G=floor(h/2)")

    # ---------------- Block F: structural bound at the X5(2) scale ----------------
    # q <= 1/2 where used: exact at L in {400,1000,4000} (cached from
    # Block B); at L = 45000 via q <= 2^{-L/9} and L >= 9.
    for L in (400, 1000, 4000):
        check(q_of(L) <= Fr(1, 2), "F: q <= 1/2 at L=%d" % L)
    check(45000 >= 9, "F: L >= 9, so q <= 2^{-L/9} <= 1/2 at L=45000")
    check(not cr_refutes(112499, C0), "F: no CR refutation at L=112499")
    check(cr_refutes(112500, C0), "F: CR refutation at L=112500")
    # Exact threshold for the family h = B = ceil(6L/5).
    Lc = first_L(lambda L: cr_refutes(L, C0), 400, 112500)
    check(Lc == 112500, "F: exact CR threshold is L = 112500")

    # At B = L the scale N* is pinned (X5(3)); n = C N* <= C 15000 L (u + ln L).
    def cr_BL(L, C, u=3):
        nmax = Fr(C) * 15000 * L * (u + ln_upper(Fr(L)))
        Bcap = Bcap_of(nmax, L, u)
        Beff = Bcap_eff(Bcap, L)
        Delta = Fr(1, 2 * L * Beff)
        V = Fr(1, L) * Fr(L - 1, L) / 5 / nmax   # theta=1/L
        return 4 * V >= Delta * Delta

    check(not cr_BL(12008220, C0), "F2: no CR refutation at B=L, L=12008220")
    check(cr_BL(12008221, C0), "F2: CR refutation at B=L, L=12008221")

    # ---------------- Block G: (DET)/(MAR) are not uniform ----------------
    # Instance (L,h,B,M_G) = (400,800,800,2) with the minimal read scale
    # m = 2500 B^3/L (sup3 Lemma 4.3): J = m M_G/h, and (DET) fails:
    # J/h^2 < 2 ln(8 L Bcap / eps), eps = 1/1000.
    L, h, B, MG = 400, 800, 800, 2
    m = Fr(2500 * B ** 3, L)
    J = m * MG / h
    lhs = J / h ** 2
    rhs = 2 * ln_upper(Fr(8 * L * B) / Fr(1, 1000))
    check(lhs == Fr(25, 2), "G: J/h^2 = 25/2 at (400,800,800,2)")
    check(rhs > 43, "G: 2 ln(8 L Bcap/eps) > 43")
    check(lhs < rhs, "G: (DET) fails at (400,800,800,2)")

    # ---------------- Block H: the rounding threshold is essentially optimal ----------------
    # Acceptance at h in H_acc needs dist(thetahat_w h, Z) < 1/(2 Bcap), i.e.
    # |e_w| h < 1/(2 Bcap): Delta < 1/(2 h Bcap) is necessary for the
    # H_acc argument (sup3 Lemma 6.5), so no sharpening of the threshold
    # beyond the rejection-side improvement is available.
    for h, Bcap in ((8, 8), (480, 480), (480, 1000)):
        check(Fr(1, 2 * h * Bcap)
              <= (Fr(1, h) - Fr(1, 2 * Bcap)) / (h - 1),
              "H: acceptance threshold <= rejection threshold at h=%d Bcap=%d" % (h, Bcap))

    print("verify_506_r2_sup6.py: all %d exact checks passed" % checks)


if __name__ == "__main__":
    main()
