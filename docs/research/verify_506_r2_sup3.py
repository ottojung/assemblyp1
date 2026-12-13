#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup3-506.md.

Standard library only; exact int/Fraction arithmetic in every assertion;
no randomness; no floating point in any assertion (float() is never used).
Finite blocks E and F are labelled evidence/illustration only; the
universal statements are the proofs in the note.

Run: python3 docs/research/verify_506_r2_sup3.py
"""
from fractions import Fraction as Fr
from itertools import product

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
    # y in [1,2)
    lo = 2 * (y - 1) / (y + 1)
    hi = y - 1
    if k >= 0:
        return k * Fr(2, 3) + lo, k * Fr(7, 10) + hi
    return k * Fr(7, 10) + lo, k * Fr(2, 3) + hi


def le_sqrt_sum(a, b, d):
    """Exact test sqrt(a) + sqrt(b) <= d for a,b >= 0, d >= 0 (Fractions)."""
    if a < 0 or b < 0:
        return False
    if d < 0:
        return False
    # sqrt(a)+sqrt(b) <= d  <=>  a+b+2 sqrt(ab) <= d^2
    # <=> 2 sqrt(ab) <= d^2-a-b ; if rhs<0 false else 4ab <= rhs^2
    rhs = d * d - a - b
    if rhs < 0:
        return False
    return 4 * a * b <= rhs * rhs


# ----------------------------------------------------------------------
# Block A: channel constants (eps = 1/20; K(a,a)=19/20, K(a,b)=1/60).
# ----------------------------------------------------------------------
def block_a():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)
    for a in range(4):
        ok(sum(K(a, y) for y in range(4)) == 1, "A: K row sum")
    p_eq_same = sum(K(0, y) * K(0, y) for y in range(4))
    p_eq_diff = sum(K(0, y) * K(1, y) for y in range(4))
    ok(p_eq_same == Fr(271, 300), "A: p_eq same")
    ok(p_eq_diff == Fr(29, 900), "A: p_eq diff")
    ok(1 - p_eq_same == Fr(29, 300), "A: mismatch same 29/300")
    ok(1 - p_eq_diff == Fr(871, 900), "A: mismatch diff 871/900")
    ok(Fr(871, 900) - Fr(29, 300) == Fr(196, 225), "A: separation 196/225")
    ok(p_eq_same + 3 * (1 - p_eq_same) == Fr(179, 150), "A: r=3 same")
    ok(p_eq_diff + 3 * (1 - p_eq_diff) == Fr(1321, 450), "A: r=3 diff")
    ok(2**14 * 179**100 <= 3**25 * 150**100, "A: q2 base-50 inequality")
    ok(Fr(19, 20) ** 2 + Fr(1, 60) ** 2 == Fr(65, 72), "A: orientation correct")
    ok(2 * Fr(19, 20) * Fr(1, 60) == Fr(19, 600), "A: orientation wrong")
    ok(Fr(65, 72) - Fr(19, 600) == Fr(196, 225), "A: orientation gap")
    ok(Fr(19, 20) - Fr(1, 60) == Fr(14, 15), "A: minority gap 14/15")


# ----------------------------------------------------------------------
# Block B: parameters.
# ----------------------------------------------------------------------
def block_b():
    ok(3307**15 > 2 * 3136**15, "B: V^15 > 2")
    ok(3307**400 > 4 * 3136**400, "B: 2L < K at L=400")
    ok(Fr(3307, 3136) > 1, "B: V > 1")
    ok(30000 * 52500 == 1575000000, "B: C0 = 30000*52500")
    # m >= 2500 B^3/L from n_b >= 22500 B^4/L and U <= (n_b L/192)^{1/4}
    ok(16 * 15000**3 * 192 >= 2500**4, "B: m >= 2500 B^3/L constant")
    ok(22500 > 6144, "B: block scale 22500 > 6144")
    # majority: (1/2) ln(144/23) >= ln 2  <=  144 >= 92
    ok(144 >= 92, "B: majority 144 >= 92")
    # final composition of per-block failure 15/1000 < 1/24
    ok(Fr(15, 1000) < Fr(1, 24), "B: 15/1000 < 1/24")
    ok(8 * 400 // 25 - 1 == 127, "B: d0 at L=400")


# ----------------------------------------------------------------------
# Block C: three-point factors at s=-2.
# ----------------------------------------------------------------------
def block_c():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)

    def probs(a, b, c):
        Pp = Pm = P0 = Fr(0)
        for ya, yb, yc in product(range(4), repeat=3):
            p = K(a, ya) * K(b, yb) * K(c, yc)
            d = (1 if yc != ya else 0) - (1 if ya != yb else 0)
            if d == 1:
                Pp += p
            elif d == -1:
                Pm += p
            else:
                P0 += p
        return P0, Pp, Pm

    def factor(a, b, c):
        P0, Pp, Pm = probs(a, b, c)
        return P0 + Pp / Fr(27, 10) ** 2 + Pm * Fr(28, 10) ** 2

    ok(probs(0, 0, 0) == (Fr(8173, 9000), Fr(827, 18000), Fr(827, 18000)),
       "C: Ue law")
    ok(probs(0, 0, 1) == (Fr(2567, 27000), Fr(47953, 54000), Fr(913, 54000)),
       "C: Ud law")
    Ue, Ud = factor(0, 0, 0), factor(0, 0, 1)
    ok(Ue == Fr(209069209, 164025000), "C: Ue exact")
    ok(Ud == Fr(171951371, 492075000), "C: Ud exact")
    ok(Ud * Ud <= Fr(1, 8), "C: Ud^2 <= 1/8")
    ok(Ue**25 <= 512, "C: Ue^25 <= 2^9")
    F2 = max(factor(a, b, c) for a in range(4) for b in range(4)
             for c in range(4) if a != b)
    ok(F2 == Fr(3473783051, 492075000), "C: F2 exact")
    ok(F2 <= 8, "C: F2 <= 8")
    for a in range(4):
        for c in range(4):
            if c == a:
                ok(factor(a, a, c) == Ue, "C: a=b=c")
            else:
                ok(factor(a, a, c) == Ud, "C: a=b!=c")


# ----------------------------------------------------------------------
# Block D: clustering budget endpoints at L=400 and coefficients.
# ----------------------------------------------------------------------
def block_d(Ue, Ud, F2):
    L = 400
    H = 3 * L * 2 ** (ceil_div(L, 25) + 1)
    M = 60 * L * H
    ok(H == 3 * 400 * 2**17, "D: H(400)")
    ok(2 * H * 1000 <= 2 ** (15 * L // 2), "D: J-union endpoint")
    ok(30000 * H <= 2 ** (L // 3), "D: R_j endpoint")
    ok(H * 1000 <= 2 ** (29 * L), "D: no-seed endpoint")
    ok(Fr(M) * Fr(1321, 537) ** 2 * 1024 <= 2 ** (7 * L // 50),
       "D: duplicates endpoint")
    d0 = ceil_div(8 * L, 25) - 1
    ok(d0 == 127, "D: d0")
    pma = Ue ** (L - d0) * Ud ** (d0 - 2) * F2**2
    ok(Fr(M * H) * pma * 1000 <= 1, "D: M2 endpoint")
    ok(Fr(M * H) * pma * 1000 <= 27 * L, "D: pruning endpoint")
    ok((6 * H * L * 1000) ** 15 <= 2 ** (196 * L), "D: plurality endpoint")
    ok((3 * H * L * 1000) ** 12 <= 2 ** (5 * L), "D: common-second endpoint")
    ok((4 * H * 1000) ** 270 <= 2 ** (1681 * L), "D: differing-minority")
    coef = Fr(38416, 50625) * 30
    ok((H * 1000) ** coef.denominator <= 2 ** (coef.numerator * L),
       "D: orientation endpoint")
    ok(Fr(3 * 2, 2 * 400) + Fr(2, 25) < Fr(196, 15) - Fr(1, 25),
       "D: coeff plurality")
    ok(Fr(3 * 2, 2 * 400) + Fr(1, 25) < Fr(5, 12), "D: coeff common-second")
    ok(Fr(3, 2 * 400) + Fr(1, 25) < Fr(1681, 270), "D: coeff differing")
    ok(Fr(3, 2 * 400) + Fr(1, 25) < coef, "D: coeff orientation")
    ok(Fr(17, 25) * Fr(9, 25) - Fr(8, 25) * Fr(3, 2) + Fr(2, 25) == Fr(-97, 625),
       "D: M2 coefficient")
    ok(Fr(3 * 3, 2 * 400) < Fr(97, 625), "D: M2 increment")
    ok(Fr(2 * 2, 2 * 400) + Fr(1, 25) < Fr(7, 50), "D: duplicates coeff")
    ok(Fr(1, 400) + Fr(1, 25) < Fr(15, 2), "D: J-union coeff")
    ok(Fr(3, 800) + Fr(1, 25) < Fr(1, 8), "D: R_j coeff")


# ----------------------------------------------------------------------
# Block E: finite combinatorics (evidence where labelled).
# ----------------------------------------------------------------------
def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def block_e():
    # |U| <= 3 for binary triples with pairwise distance <= 2, exhaustive.
    for k in range(1, 7):
        for a in product((0, 1), repeat=k):
            for b in product((0, 1), repeat=k):
                if hamming(a, b) > 2:
                    continue
                for c in product((0, 1), repeat=k):
                    if hamming(a, c) > 2 or hamming(b, c) > 2:
                        continue
                    U = sum(1 for i in range(k) if not (a[i] == b[i] == c[i]))
                    ok(U <= 3, "E: |U| <= 3 (binary, k=%d)" % k)
    # partitions of a 3-set at coordinates; the solve has rank 3.
    for words in product(product((0, 1), repeat=3), repeat=3):
        w1, w2, w3 = words
        if len({w1, w2, w3}) < 3:
            continue
        if hamming(w1, w2) > 2 or hamming(w1, w3) > 2 or hamming(w2, w3) > 2:
            continue
        # equations: for each coordinate and class, sum of x over the class
        rows = []
        for i in range(3):
            classes = {}
            for k, w in enumerate((w1, w2, w3)):
                classes.setdefault(w[i], []).append(k)
            for cls in classes.values():
                rows.append(tuple(1 if k in cls else 0 for k in range(3)))
        rows.append((1, 1, 1))
        # rank over Fractions
        mat = [list(map(Fr, r)) for r in rows]
        rank = 0
        for col in range(3):
            piv = None
            for r in range(rank, len(mat)):
                if mat[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            pv = mat[rank][col]
            mat[rank] = [x / pv for x in mat[rank]]
            for r in range(len(mat)):
                if r != rank and mat[r][col] != 0:
                    f = mat[r][col]
                    mat[r] = [x - f * y for x, y in zip(mat[r], mat[rank])]
            rank += 1
        ok(rank == 3, "E: triple solve full rank")
    ok(64**3 == 262144, "E: model count")
    # ball radius 3 at L=400
    from math import comb
    N_ball = sum(comb(400, j) * 3**j for j in range(4))
    ok(N_ball == 286563001, "E: N_ball(400)")
    # pair profile at L=2: mean frequencies identify the split set.
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)
    for w1 in product(range(4), repeat=2):
        for w2 in product(range(4), repeat=2):
            if w1 == w2:
                continue
            d = hamming(w1, w2)
            if d > 2:
                continue
            for alpha in (Fr(1, 3), Fr(1, 2), Fr(2, 3)):
                D = {i for i in range(2) if w1[i] != w2[i]}
                ok(len(D) == d, "E: split set size = distance")
                for i in range(2):
                    freq = {}
                    for l in range(4):
                        freq[l] = (alpha * K(w1[i], l)
                                   + (1 - alpha) * K(w2[i], l))
                    if i in D:
                        # two letters above 1/60, the other two exactly 1/60
                        high = [l for l in range(4) if freq[l] > Fr(1, 60)]
                        low = [l for l in range(4) if freq[l] == Fr(1, 60)]
                        ok(len(high) == 2 and len(low) == 2,
                           "E: differing coordinate has two elevated letters")
                    else:
                        high = [l for l in range(4) if freq[l] > Fr(1, 60)]
                        ok(len(high) == 1, "E: agreeing coordinate one elevated")


# ----------------------------------------------------------------------
# Block F: minimal-multiple rounding (Lemma 6.5), finite illustration.
# ----------------------------------------------------------------------
def min_multiple(thetahat, Bcap, h):
    H = [hp for hp in range(1, Bcap + 1)
         if all(min((thetahat[w] * hp) % 1, 1 - (thetahat[w] * hp) % 1)
                < Fr(1, 2 * Bcap) for w in thetahat)]
    if not H:
        return None, None
    hp = min(H)
    return hp, {w: round(thetahat[w] * hp) for w in thetahat}


def block_f():
    # AACA with a spurious entry; h=4, Bcap=4, Delta_round=1/32.
    m = {0: 2, 1: 1, 2: 1, 3: 0}
    h, Bcap = 4, 4
    Delta_round = Fr(1, 2 * h * Bcap)
    ok(Delta_round == Fr(1, 32), "F: Delta_round(AACA)")
    e = Fr(1, 100)
    ok(e < Delta_round, "F: error below Delta_round")
    thetahat = {w: Fr(m[w], h) + e for w in m}
    hp, mhat = min_multiple(thetahat, Bcap, h)
    ok(hp == h and mhat == m, "F: AACA rounds to (h,m)")
    # multiplicity instance h=8, m=(3,2,3), Bcap=8, spurious entry
    m = {0: 3, 1: 2, 2: 3, 3: 0}
    h, Bcap = 8, 8
    Delta_round = Fr(1, 2 * h * Bcap)
    ok(Delta_round == Fr(1, 128), "F: Delta_round(mult)")
    e = Fr(1, 1000)
    thetahat = {w: Fr(m[w], h) + e for w in m}
    hp, mhat = min_multiple(thetahat, Bcap, h)
    ok(hp == h and mhat == m, "F: multiplicity rounds to (h,m)")
    # a perturbation above Delta_round can make a smaller h' accepted
    thetahat = {w: Fr(m[w], h) + Fr(1, 10) for w in m}
    hp2, mhat2 = min_multiple(thetahat, Bcap, h)
    ok(not (hp2 == h and mhat2 == m), "F: above the threshold exactness is lost")


# ----------------------------------------------------------------------
# Block G: the boundary, exact.
# ----------------------------------------------------------------------
def m_lower(B, L):
    return Fr(2500) * B**3 / L


def mass_terms(h, B, L):
    """(upper, lower) bounds on a = ln(4h/eps)/(2m), m = 2500 B^3/L."""
    m = m_lower(B, L)
    lo, hi = ln_bounds(Fr(4 * h * 1000))
    return hi / (2 * m), lo / (2 * m)


def prop_terms(h, B, L, G, k=1):
    """(upper, lower) bounds on b for the pair (k=1) or triple (k=3) term."""
    m = m_lower(B, L)
    lo, hi = ln_bounds(Fr(4 ** k * h * L * 1000))
    c = Fr(15, 14) ** 2 * k**2
    return c * h * hi / (m * G), c * h * lo / (m * G)


def delta_round(h, Bcap):
    # the sharp fixed-threshold condition of Lemma 6.5
    return Fr(1, 2 * h * Bcap)


def holds_pair(h, B, G, L=400, Bcap=None):
    Bcap = Bcap if Bcap is not None else B
    D = delta_round(h, Bcap)
    a, _ = mass_terms(h, B, L)
    b, _ = prop_terms(h, B, L, G, 1)
    return le_sqrt_sum(a, b, D)


def fails_pair(h, B, G, L=400, Bcap=None):
    Bcap = Bcap if Bcap is not None else B
    D = delta_round(h, Bcap)
    _, a = mass_terms(h, B, L)
    _, b = prop_terms(h, B, L, G, 1)
    return not le_sqrt_sum(a, b, D)


def holds_triple(h, B, G, L=400, Bcap=None):
    Bcap = Bcap if Bcap is not None else B
    D = delta_round(h, Bcap)
    a, _ = mass_terms(h, B, L)
    b, _ = prop_terms(h, B, L, G, 3)
    return le_sqrt_sum(a, b, D)


def fails_triple(h, B, G, L=400, Bcap=None):
    Bcap = Bcap if Bcap is not None else B
    D = delta_round(h, Bcap)
    _, a = mass_terms(h, B, L)
    _, b = prop_terms(h, B, L, G, 3)
    return not le_sqrt_sum(a, b, D)


def block_g():
    # exact verdicts at the sample points of Sec. 9.2 (m = 2500 B^3/L,
    # Bcap = B, |G| = h)
    ok(fails_pair(400, 400, 400) and fails_triple(400, 400, 400),
       "G: fail (400,400,400)")
    ok(fails_pair(400, 400, 100000) and fails_triple(400, 400, 100000),
       "G: fail (400,400,1e5)")
    ok(holds_pair(400, 10**9, 400) and holds_triple(400, 10**9, 400),
       "G: hold (400,400,1e9), outside R2")
    ok(fails_pair(10000, 10000, 10000, L=10000),
       "G: fail (1e4,1e4,1e4)")
    ok(fails_pair(1000, 1000, 1000, L=1000),
       "G: fail (1e3,1e3,1e3)")
    ok(holds_pair(1000, 10**12, 1000, L=1000)
       and holds_triple(1000, 10**12, 1000, L=1000),
       "G: hold (1e3,1e3,1e12)")
    ok(holds_pair(10000, 10**14, 10000, L=1000)
       and holds_triple(10000, 10**14, 10000, L=1000),
       "G: hold (1e3,1e4,1e14)")
    # (DET) at L=400, h=B=400: J/h^2 >= 2 ln(8 L Bcap/eps)
    J = m_lower(400, 400) * 400 / (2 * 400)
    _, hi = ln_bounds(Fr(8 * 400 * 400 * 1000))
    ok(J / 400**2 >= 2 * hi, "G: DET holds at (400,400,400), |G|=h")
    J2 = m_lower(400, 400) * 2 / (2 * 400)
    lo, _ = ln_bounds(Fr(8 * 400 * 400 * 1000))
    ok(J2 / 400**2 < 2 * lo, "G: DET fails at (400,400,400), |G|=2")
    # mass alone already exceeds the threshold at (400,400,400), |G|=h
    D = delta_round(400, 400)
    _, a_lo = mass_terms(400, 400, 400)
    ok(a_lo > D * D, "G: mass alone exceeds Delta^2")
    # if all n reads were assigned: sqrt(theta_C/n) h B <= 1
    ok(Fr(400, 30000 * 400 * 1) <= 1, "G: all-n assignment target")


def main():
    block_a()
    block_b()
    block_c()
    Ue, Ud, F2 = Fr(209069209, 164025000), Fr(171951371, 492075000), Fr(3473783051, 492075000)
    block_d(Ue, Ud, F2)
    block_e()
    block_f()
    block_g()
    print("OK: %d exact checks passed (r2-sup3-506)" % CHECKS)


if __name__ == "__main__":
    main()
