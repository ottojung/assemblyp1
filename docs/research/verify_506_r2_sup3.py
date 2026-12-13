#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup3-506.md.

Standard library only; exact int/Fraction arithmetic in every assertion;
no randomness; no floating point in any assertion (float() is never used).
Finite blocks E and F are labelled evidence/illustration only; the
universal statements are the proofs in the note.

Run: python3 docs/research/verify_506_r2_sup3.py
"""
from fractions import Fraction as Fr
from itertools import product, combinations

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


def iroot(n, k):
    """floor(n ** (1/k)) for n >= 0."""
    lo, hi = 0, 1
    while hi ** k <= n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


# Tighter rational log bounds for the repaired blocks: ln 2 = 2 atanh(1/3),
# ln y = 2 atanh((y-1)/(y+1)) for y in [1,2), positive series with a
# geometric remainder.
def _atanh_bounds(z, terms):
    s = Fr(0)
    for j in range(terms):
        s += z ** (2 * j + 1) / (2 * j + 1)
    rem = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * s, 2 * (s + rem)


_LN2_LO, _LN2_HI = _atanh_bounds(Fr(1, 3), 140)


def ln_bounds_tight(x, terms=80):
    """(lower, upper) rational bounds for ln(x), x > 0."""
    assert x > 0
    k = 0
    y = x
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1
    lo, hi = _atanh_bounds((y - 1) / (y + 1), terms)
    if k >= 0:
        return k * _LN2_LO + lo, k * _LN2_HI + hi
    return k * _LN2_HI + lo, k * _LN2_LO + hi


def _Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def cap_m(L):
    return 60 * L * _Kguard(L)


def b_cap(L):
    """Largest B with 2500 B^3/L <= 60 L Kguard."""
    return iroot(cap_m(L) * L // 2500, 3)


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
    # R14: the correct constant is (1/2)^4 15000^3 192 > 2500^4, i.e.
    # 15000^3 192 >= 16 2500^4; the old test was 16 x >= y.
    ok(15000**3 * 192 >= 16 * 2500**4, "B: Lemma 4.3 constant (correct)")
    ok(16 * 1 >= 16 and not (1 >= 16 * 16),
       "B: old constant test 16x >= y is not x >= 16y")
    ok(22500 > 6144, "B: block scale 22500 > 6144")
    # R2: the cap on m and B_cap
    ok(cap_m(400) == 60 * 400 * (400 * 2**16 + 400), "B: cap(400)")
    ok(cap_m(1000) == 65970697666620000000, "B: cap(1000) exact")
    ok(Fr(cap_m(1000)) < Fr(2500) * 10**36 / 1000,
       "B: cap below 2500 B^3/L at B=1e12, L=1000")
    ok(b_cap(400) == 4651, "B: B_cap(400)")
    ok(b_cap(1000) == 2977170, "B: B_cap(1000)")
    ok(b_cap(4000) == 13093733799625726324, "B: B_cap(4000)")
    ok(b_cap(400) < _Kguard(400), "B: B_cap(400) < Kguard(400)")
    # R3: the guard counterexample, before and after capping Bcap at Kguard
    L, Bcap, u, h = 400, 3 * 10 ** 7, 3, 800
    n = 30000 * Bcap ** 4 * u // L
    n_b = n // (u + 1)
    U = iroot(n_b * L // 192, 4)
    m = min(n_b // U, 60 * L * _Kguard(L))
    ok(n == 182250000000000000000000000000000, "B: guard n exact")
    ok(U == 98705550, "B: guard U exact")
    ok(n_b // U == 461600183576303460139779, "B: guard floor exact")
    ok(m == 60 * L * _Kguard(L) == 629155200000, "B: guard m = cap")
    ok(m < 60 * L * Bcap, "B: uncapped guard m < 60 L Bcap (ABSTAIN)")
    ok(m >= 60 * L * min(Bcap, _Kguard(L)),
       "B: capped guard m >= 60 L Bcap_eff (passes)")
    J = Fr(m * 2, 2 * h)
    ok(J / h ** 2 >= 2 * ln_bounds_tight(Fr(8 * L * Bcap * 1000))[1],
       "B: guard DET holds |G|=2")
    ok(26 * J / h ** 2 >= L + ln_bounds_tight(Fr(64 ** 3))[1],
       "B: guard MAR holds |G|=2")
    # R1: the multiplicity tail.  J_w ~ Bin(m,m_w/h); the claim
    # J_w <= 2m/h is false for m_w > 1: exact Bin(60,3/10) illustration.
    from math import comb as _comb
    tail = sum(_comb(60, j) * Fr(3, 10) ** j * Fr(7, 10) ** (60 - j)
               for j in range(13, 61))
    ok(tail > Fr(1, 2), "B: Bin(60,3/10) exceeds 12 with prob > 1/2")
    ok(Fr(10, 27) ** 2 < Fr(1, 4), "B: claimed exp(-2) < 1/4")
    # the correct tail exp(-m m_w/(3h)) for the mean m m_w/h = 18
    ok(Fr(1) - tail <= Fr(1) / 2, "B: correct-tail context P[X>12] > 1/2")
    # R4: no fixed C0.  (DET) fails at (400,800,800), |G|=2, m=2500B^3/L
    m = Fr(2500) * 800 ** 3 / 400
    J = m * 2 / (2 * 800)
    ok(J / 800 ** 2 < 2 * ln_bounds_tight(Fr(8 * 400 * 800 * 1000))[0],
       "B: DET fails at (400,800,800), |G|=2")
    # (MAR) and (DET) fail at (400,1e7,1e7), |G|=h, m=cap
    L, h = 400, 10 ** 7
    m = Fr(cap_m(L))
    J = m * h / (2 * h)
    ok(26 * J / h ** 2 < 400, "B: MAR fails at (400,1e7,1e7), |G|=h")
    ok(J / h ** 2 < 2 * ln_bounds_tight(Fr(8 * L * h * 1000))[0],
       "B: DET also fails at (400,1e7,1e7)")
    # Lemma 5.2's displayed constant: (14/15)^2/30 does not follow from
    # (DET); the 41/60 gap gives an exponent >= 13 J/h^2 at L = 400.
    ok(Fr(14, 15) ** 2 / 30 * 2 < 1, "B: (14/15)^2/30 does not follow from DET")
    ok(Fr(41, 60) ** 2 / (Fr(1, 30) + Fr(41, 90 * 400)) >= 13,
       "B: 41/60 gap exponent >= 13")
    # R5: geometric factor and the corrected endpoint
    ok(Fr(18, 25) ** 3 >= Fr(10, 27), "B: e^{-1/3} <= 18/25")
    ok(Fr(1) / (1 - Fr(18, 25)) == Fr(25, 7), "B: geometric factor 25/7")
    ok(35715 * _Kguard(400) <= 2 ** (400 // 3), "B: R_j endpoint 35715 H <= 2^{L/3}")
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
    ok((4 * H * 1000) ** 750 <= 2 ** (961 * L),
       "D: differing-minority (961/750, repaired)")
    coef = Fr(38416, 50625) * 30
    ok((H * 1000) ** coef.denominator <= 2 ** (coef.numerator * L),
       "D: orientation endpoint")
    ok(Fr(3 * 2, 2 * 400) + Fr(2, 25) < Fr(196, 15) - Fr(1, 25),
       "D: coeff plurality")
    ok(Fr(3 * 2, 2 * 400) + Fr(1, 25) < Fr(5, 12), "D: coeff common-second")
    ok(Fr(3, 2 * 400) + Fr(1, 25) < Fr(961, 750),
       "D: coeff differing (961/750, repaired)")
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
    # R14: exhaustive Z4 triples at L=3; a solve with 1-norm <= 3 exists.
    memo = {}
    worstU = 0
    for words in product(product(range(4), repeat=3), repeat=3):
        if len(set(words)) < 3:
            continue
        if max(hamming(words[0], words[1]), hamming(words[0], words[2]),
               hamming(words[1], words[2])) > 2:
            continue
        U = sum(1 for i in range(3)
                if not (words[0][i] == words[1][i] == words[2][i]))
        worstU = max(worstU, U)
        rows = []
        for i in range(3):
            classes = {}
            for idx, w in enumerate(words):
                classes.setdefault(w[i], []).append(idx)
            for cls in classes.values():
                rows.append(tuple(1 if j in cls else 0 for j in range(3)))
        key = tuple(sorted(set(rows)))
        if key not in memo:
            best = None
            for r in range(1, min(len(key), 4) + 1):
                for idxs in combinations(range(len(key)), r):
                    M = [list(map(Fr, key[i])) for i in idxs]
                    A = [row[:] + [Fr(1) if j == q else Fr(0) for j in range(r)]
                         for q, row in enumerate(M)]
                    rank = 0
                    good = True
                    for col in range(3):
                        piv = None
                        for rr in range(rank, r):
                            if A[rr][col] != 0:
                                piv = rr
                                break
                        if piv is None:
                            good = False
                            break
                        A[rank], A[piv] = A[piv], A[rank]
                        pv = A[rank][col]
                        A[rank] = [x / pv for x in A[rank]]
                        for rr in range(r):
                            if rr != rank and A[rr][col] != 0:
                                f = A[rr][col]
                                A[rr] = [x - f * y for x, y in zip(A[rr], A[rank])]
                        rank += 1
                    if not good or rank < 3:
                        continue
                    inv = [row[3:] for row in A]
                    norm = max(sum(abs(x) for x in row) for row in inv)
                    best = norm if best is None else min(best, norm)
            memo[key] = best
        ok(memo[key] is not None and memo[key] <= 3, "E: triple solve norm <= 3")
    ok(worstU <= 3, "E: |U| <= 3 for Z4 triples at L=3")
    ok(64**3 == 262144, "E: model count")
    # ball radius 3 at L=400
    from math import comb
    N_ball = sum(comb(400, j) * 3**j for j in range(4))
    ok(N_ball == 286563001, "E: N_ball(400)")
    # N_ball <= 10 L^3 for all L >= 2
    for L2 in range(2, 40):
        ok(sum(comb(L2, j) * 3**j for j in range(4)) <= 10 * L2**3,
           "E: N_ball <= 10 L^3")
    for L2 in range(3, 500):
        terms = (1 + 3 * L2 + Fr(9, 2) * L2 * (L2 - 1)
                 + Fr(27, 6) * L2 * (L2 - 1) * (L2 - 2))
        ok(1 + 3 * L2 <= L2**3 and terms <= 10 * L2**3,
           "E: N_ball <= 10 L^3 general")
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


# ----------------------------------------------------------------------
# Block G2 (repaired): (I) with the capped m, guard, membership, promise
# scale, Sec. 9.4, runtime summation.  Uses the tight log bounds.
# ----------------------------------------------------------------------
def m_low(B, L):
    return min(Fr(2500) * B**3 / L, Fr(cap_m(L)))


def m_promise(L, B, u=3):
    n = 30000 * B**4 * u // L
    n_b = n // (u + 1)
    U = iroot(n_b * L // 192, 4)
    return min(n_b // U, cap_m(L))


def i_const(L, h, G, k):
    loC, hiC = ln_bounds_tight(Fr(4 * h * 1000))
    loP, hiP = ln_bounds_tight(Fr(4 ** k * h * L * 1000))
    return loC, hiC, loP, hiP, Fr(15, 14) ** 2 * k * k


def i_verdict_m(L, h, B, G, k, m, consts=None, Bcap=None):
    if consts is None:
        consts = i_const(L, h, G, k)
    if Bcap is None:
        Bcap = B
    loC, hiC, loP, hiP, c = consts
    D = Fr(1, 2 * h * min(Bcap, _Kguard(L)))
    if le_sqrt_sum(hiC / (2 * m), c * h * hiP / (m * G), D):
        return 1
    if not le_sqrt_sum(loC / (2 * m), c * h * loP / (m * G), D):
        return -1
    return 0


def block_g2():
    # R6/R7: admissible rows h = ceil(6L/5), worst over M_G in {1,2,h}.
    rows = [(400, 480, (480, 10**5, 10**9, 10**12), -1),
            (1000, 1200, (1200, 10**12), -1),
            (4000, 4800, (10**15, 10**18), 1)]
    for L, h, Bs, want in rows:
        for B in Bs:
            for G in (1, 2, h):
                for k in (1, 3):
                    cs = i_const(L, h, G, k)
                    ok(i_verdict_m(L, h, B, G, k, m_low(B, L), cs,
                                   Bcap=min(B, _Kguard(L))) == want,
                       "G2: (I) at m_low L=%d h=%d B=%d G=%d k=%d"
                       % (L, h, B, G, k))
                    ok(i_verdict_m(L, h, B, G, k, Fr(m_promise(L, B)), cs,
                                   Bcap=min(B, _Kguard(L))) == want,
                       "G2: (I) at m_promise L=%d h=%d B=%d G=%d k=%d"
                       % (L, h, B, G, k))
    # the old points are outside R2 (h = L) and fail capped
    for L in (400, 1000, 10000):
        ok(L < 6 * L // 5, "G2: h=L is outside R2 at L=%d" % L)
    for (L, h, B, G, k) in ((400, 400, 400, 400, 1), (400, 400, 10**5, 400, 3),
                           (400, 400, 10**9, 400, 1), (1000, 1000, 10**12, 1000, 1),
                           (1000, 10000, 10**14, 10000, 3), (10000, 10000, 10**4, 10000, 1)):
        ok(i_verdict_m(L, h, B, G, k, m_low(B, L)) == -1,
           "G2: old point fails capped %s" % ((L, h, B, G, k),))
    # exact boundary at L=4000, h=4800: B* holds, B*-1 fails; B_hold holds,
    # B_hold+1 fails.
    boundary = [
        (1, 1, 20683803416830, 10417897021535506788532),
        (1, 3, 204566283617197, 3312670446964042573644),
        (2, 1, 10408248907494, 14686098143818351575470),
        (2, 3, 102491567199243, 4680057554428719532866),
        (4800, 1, 10060005652, 472385054310353015504682),
        (4800, 3, 58127698060, 196518616790474777670106),
    ]
    for G, k, Bstar, Bhold in boundary:
        cs = i_const(4000, 4800, G, k)
        ok(i_verdict_m(4000, 4800, Bstar, G, k, m_low(Bstar, 4000), cs) == 1,
           "G2: boundary holds at B* G=%d k=%d" % (G, k))
        ok(i_verdict_m(4000, 4800, Bstar - 1, G, k, m_low(Bstar - 1, 4000), cs) == -1,
           "G2: boundary fails below B* G=%d k=%d" % (G, k))
        ok(i_verdict_m(4000, 4800, Bhold, G, k, m_low(Bhold, 4000), cs) == 1,
           "G2: boundary holds at B_hold G=%d k=%d" % (G, k))
        ok(i_verdict_m(4000, 4800, Bhold + 1, G, k, m_low(Bhold + 1, 4000), cs) == -1,
           "G2: boundary fails above B_hold G=%d k=%d" % (G, k))
    # the common intersection for all M_G in {1,2,h} and both models
    lo, hi = 204566283617197, 3312670446964042573644
    for G in (1, 2, 4800):
        for k in (1, 3):
            ok(i_verdict_m(4000, 4800, lo, G, k, m_low(lo, 4000)) == 1,
               "G2: common region lower end G=%d k=%d" % (G, k))
            ok(i_verdict_m(4000, 4800, hi, G, k, m_low(hi, 4000)) == 1,
               "G2: common region upper end G=%d k=%d" % (G, k))
    # no hold at L=400, h=480: exhaustive over [h, B_cap] at m_promise,
    # plus failure at (m=cap, B=B_cap) which covers every B >= B_cap.
    Bc = b_cap(400)
    for G in (1, 2, 480):
        for k in (1, 3):
            cs = i_const(400, 480, G, k)
            for B in range(480, Bc + 1):
                ok(i_verdict_m(400, 480, B, G, k, Fr(m_promise(400, B)), cs) == -1,
                   "G2: no hold L=400 B=%d G=%d k=%d" % (B, G, k))
            ok(i_verdict_m(400, 480, Bc, G, k, Fr(cap_m(400)), cs) == -1,
               "G2: cap fails at B_cap L=400 G=%d k=%d" % (G, k))
            ok(i_verdict_m(400, 480, _Kguard(400), G, k, Fr(cap_m(400)), cs,
                           Bcap=_Kguard(400)) == -1,
               "G2: cap fails at B=Kguard L=400 G=%d k=%d" % (G, k))
    # L=1000: failure at B_cap with m=cap covers all B >= B_cap
    for G in (1, 2, 1200):
        for k in (1, 3):
            cs = i_const(1000, 1200, G, k)
            ok(i_verdict_m(1000, 1200, b_cap(1000), G, k, Fr(cap_m(1000)), cs) == -1,
               "G2: cap fails at B_cap L=1000 G=%d k=%d" % (G, k))
    # R3 guard region: at the promise scale, B^2 >= 0.024 L^2
    for L in (400, 1000, 4000):
        B = -(-6 * L // 5)
        ok(Fr(B) ** 2 >= Fr(24, 1000) * L ** 2,
           "G2: guard condition at promise scale L=%d" % L)
    ok(16 * 192 <= 15000, "G2: U >= 2B at promise scale")
    ok(30000 >= 16 * 384, "G2: U >= 2Bcap from Bcap^4 <= nL/(30000u)")
    # R11: Sec. 9.4 algebra
    for L, B, u in ((400, 400, 3), (1000, 10**6, 3), (4000, 10**12, 7)):
        sq = Fr(L, 30000 * B * u)
        ok(sq < 1, "G2: corrected mass term < 1")
    ok(Fr(10**6, 30000 * 3) > 1, "G2: note expression sqrt(L/(30000u)) > 1")
    # proportion obstruction witness: L=400, h=B=1e7, G=1, m=cap
    L, h = 400, 10**7
    m = Fr(cap_m(L))
    b_lo = Fr(15, 14) ** 2 * h * ln_bounds_tight(Fr(4 * h * L * 1000))[0] / (m * 1)
    D = Fr(1, 2 * h * h)
    ok(b_lo > (10**12) ** 2 * D * D, "G2: proportion term > 1e12 Delta")
    # R12: promise scale
    ok(30000 * 400**3 * 3 == 5760000000000, "G2: old promise nL")
    ok(30000 * 400**4 * 3 == 2304000000000000, "G2: correct promise nL")
    ok(2304000000000000 == 400 * 5760000000000, "G2: factor L")
    ok(2304000000000000 // 286563001 > 8 * 10**6, "G2: exact ratio > 8e6")
    # (DET) at (400,480,480): holds at the J_min for M_G=h, fails at M_G=2
    m = m_low(480, 400)
    ok(Fr(m * 480, 2 * 480) / 480**2
       >= 2 * ln_bounds_tight(Fr(8 * 400 * 480 * 1000))[1],
       "G2: DET holds at (400,480,480), G=h")
    ok(Fr(m * 2, 2 * 480) / 480**2
       < 2 * ln_bounds_tight(Fr(8 * 400 * 480 * 1000))[0],
       "G2: DET fails at (400,480,480), G=2")
    # the mass term alone exceeds Delta at (400,480,480), M_G = h
    m = m_low(480, 400)
    a_lo = ln_bounds_tight(Fr(4 * 480 * 1000))[0] / (2 * m)
    ok(a_lo > Fr(1, 2 * 480 * 480) ** 2,
       "G2: mass alone exceeds Delta at (400,480,480), G=h")
    # R13: runtime summation over nb <= 2u blocks
    for n, L, u in ((1, 1, 1), (10**6, 400, 3), (10**30, 4000, 10**6)):
        n, L, u = Fr(n), Fr(L), Fr(u)
        ok(4 * u <= 30000 * n * L, "G2: 4u <= 30000 nL")
        ok(4 * u * n * L / 30000 <= (n * L) ** 2, "G2: total runtime <= nL")
    # membership arithmetic (R9)
    ok(Fr(8, 25) > Fr(29, 100) > Fr(13, 50), "G2: tier slopes")
    ok(8 * 1000 // 25 - 1 == 319 and 29 * 1000 // 100 - 1 == 289,
       "G2: tau(1000) > tier B")
    ok(8 * 4000 // 25 - 1 == 1279 and 13 * 4000 // 50 - 1 == 1039,
       "G2: tau(4000) > tier C")
    ok(2 < 127 and 2 < 2 * 400 // 5 - 1,
       "G2: dmin 2 below H_gamma3 and W_band thresholds")
    for L in (400, 1000, 4000):
        ok(_Kguard(L) ** 2 * 3136 ** L >= L * L * 3307 ** L,
           "G2: Kguard >= K at L=%d" % L)
    ok(10**4 >= 6 * 1000 // 5, "G2: (1e3,1e4) satisfies h >= 6L/5")
    ok(400 < 6 * 400 // 5 and 1000 < 6 * 1000 // 5,
       "G2: (400,400), (1000,1000) are outside R2")


def main():
    block_a()
    block_b()
    block_c()
    Ue, Ud, F2 = Fr(209069209, 164025000), Fr(171951371, 492075000), Fr(3473783051, 492075000)
    block_d(Ue, Ud, F2)
    block_e()
    block_f()
    block_g()
    block_g2()
    print("OK: %d exact checks passed (r2-sup3-506)" % CHECKS)


if __name__ == "__main__":
    main()
