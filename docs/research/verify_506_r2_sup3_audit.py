#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/r2-sup3-506.md.

Written from the definitions; it does not import the shipped verifier
verify_506_r2_sup3.py.  Standard library only; exact int/Fraction arithmetic
in every assertion; no randomness; no floating point in any assertion.

Blocks:
  A  channel constants at epsilon = 1/20
  B  constants, scale, the m cap and the guard counterexample
  C  three-point laws and the s = -2 factors
  D  the accuracy inequality (I): shipped verdicts, capped verdicts,
     exact boundary and the no-hold regions
  E  finite combinatorics (|U| <= 3, triple solve, model and ball counts)
  F  minimal-multiple rounding (Lemma 6.5) on small instances
  G  Sec. 9.4 algebra and the radius-3 promise scale
  H  runtime summation
  I  membership in R2 / H_gamma3 and status arithmetic

Run: python3 docs/research/verify_506_r2_sup3_audit.py
"""
from fractions import Fraction as Fr
from itertools import product, combinations
from math import comb

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)


# ----------------------------------------------------------------------
# Rigorous rational logarithm bounds, independent of the shipped method.
# ln 2 = 2 atanh(1/3); ln y = 2 atanh(z), z = (y-1)/(y+1), for y in [1,2).
# The atanh series has positive terms, remainder <= next geometric tail.
# ----------------------------------------------------------------------
def _atanh_bounds(z, terms):
    s = Fr(0)
    for j in range(terms):
        s += z ** (2 * j + 1) / (2 * j + 1)
    rem = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * s, 2 * (s + rem)


LN2_LO, LN2_HI = _atanh_bounds(Fr(1, 3), 140)


def ln_bounds(x, terms=80):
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
        return k * LN2_LO + lo, k * LN2_HI + hi
    return k * LN2_HI + lo, k * LN2_LO + hi


def le_sqrt_sum(a, b, d):
    """Exact test sqrt(a) + sqrt(b) <= d for Fractions a,b,d >= 0."""
    if a < 0 or b < 0 or d < 0:
        return False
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


K_ROW = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)


# ----------------------------------------------------------------------
# Block A: channel constants at epsilon = 1/20.
# ----------------------------------------------------------------------
def block_a():
    for a in range(4):
        ok(sum(K_ROW(a, y) for y in range(4)) == 1, "A: K row sum")
    p_eq_same = sum(K_ROW(0, y) * K_ROW(0, y) for y in range(4))
    p_eq_diff = sum(K_ROW(0, y) * K_ROW(1, y) for y in range(4))
    ok(p_eq_same == Fr(271, 300), "A: p_eq same")
    ok(p_eq_diff == Fr(29, 900), "A: p_eq diff")
    ok(1 - p_eq_same == Fr(29, 300), "A: mismatch same")
    ok(1 - p_eq_diff == Fr(871, 900), "A: mismatch diff")
    ok(Fr(871, 900) - Fr(29, 300) == Fr(196, 225), "A: 196/225")
    ok(p_eq_same + 3 * (1 - p_eq_same) == Fr(179, 150), "A: r=3 same")
    ok(p_eq_diff + 3 * (1 - p_eq_diff) == Fr(1321, 450), "A: r=3 diff")
    ok(2 ** 14 * 179 ** 100 <= 3 ** 25 * 150 ** 100, "A: q2 base-50")
    ok(Fr(19, 20) ** 2 + Fr(1, 60) ** 2 == Fr(65, 72), "A: orientation correct")
    ok(2 * Fr(19, 20) * Fr(1, 60) == Fr(19, 600), "A: orientation wrong")
    ok(Fr(65, 72) - Fr(19, 600) == Fr(196, 225), "A: orientation gap")
    ok(Fr(19, 20) - Fr(1, 60) == Fr(14, 15), "A: minority gap")


# ----------------------------------------------------------------------
# Block B: constants, scale, the m cap, the guard.
# ----------------------------------------------------------------------
def _Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def cap_m(L):
    return 60 * L * _Kguard(L)


def m_lower(B, L):
    return Fr(2500) * B ** 3 / L


def block_b():
    ok(30000 * 52500 == 1575000000, "B: C0 = 30000*52500")
    ok(Fr(1575000000) / 52500 == 30000, "B: C0*c_B = 30000")
    # correct constant of Lemma 4.3: (1/2)^4 * 15000^3 * 192 >= 2500^4
    ok(15000 ** 3 * 192 >= 16 * 2500 ** 4, "B: Lemma 4.3 constant (correct form)")
    # the shipped check is 16*x >= y, which is 256x weaker than x >= 16y
    ok(16 * 1 >= 16 and not (1 >= 16 * 16), "B: shipped constant check is not equivalent")
    ok(22500 > 6144 and 15000 > 6144, "B: block scale")
    ok(400 + 1 <= 2 * 400 and 3 + 1 <= 2 * 3, "B: nb <= 2u for u >= 3")

    # m is capped: at B = 10^12, L = 1000, cap < 2500 B^3 / L
    L, B = 1000, 10 ** 12
    ok(Fr(cap_m(L)) < m_lower(B, L), "B: cap below 2500 B^3/L")
    # at n = C0 N*, the note's own chain gives floor(n_b/U) >= 2500 B^3/L,
    # hence m = min(floor, cap) = cap.
    ok(cap_m(L) == 65970697666620000000, "B: cap(1000) exact")

    # guard counterexample: L=400, Bcap=3*10^7, u=3, h=B=800
    L, Bcap, u, h = 400, 3 * 10 ** 7, 3, 800
    n = 30000 * Bcap ** 4 * u // L
    n_b = n // (u + 1)
    U = iroot(n_b * L // 192, 4)
    m = min(n_b // U, 60 * L * _Kguard(L))
    ok(n == 182250000000000000000000000000000, "B: guard n exact")
    ok(U == 98705550, "B: guard U exact")
    ok(n_b // U == 461600183576303460139779, "B: guard floor exact")
    ok(m == 60 * L * _Kguard(L) == 629155200000, "B: guard m = cap")
    ok(m < 60 * L * Bcap, "B: guard m < 60 L Bcap (ABSTAIN)")
    # (DET) and (MAR) hold for a paired component |G| = 2 at h = B = 800
    J = Fr(m * 2, 2 * h)
    ok(J / h ** 2 >= 2 * ln_bounds(Fr(8 * L * Bcap * 1000))[1],
       "B: guard DET holds |G|=2")
    ok(26 * J / h ** 2 >= L + ln_bounds(Fr(64 ** 3))[1],
       "B: guard MAR holds |G|=2")

    # J_w <= 2m/h is false for m_w > 1: exact Bin(60, 3/10) illustration
    tail = sum(comb(60, j) * Fr(3, 10) ** j * Fr(7, 10) ** (60 - j)
               for j in range(13, 61))
    ok(tail > Fr(1, 2), "B: J_w upper-bound counterexample tail > 1/2")
    ok(Fr(10, 27) ** 2 < Fr(1, 4), "B: claimed exp(-2) < 1/4")

    # (DET) at (400,400,400): holds for |G| = h, fails for |G| = 2
    m = m_lower(400, 400)
    ok(Fr(m * 400, 2 * 400) / 400 ** 2
       >= 2 * ln_bounds(Fr(8 * 400 * 400 * 1000))[1],
       "B: DET holds at (400,400,400), |G|=h")
    ok(Fr(m * 2, 2 * 400) / 400 ** 2
       < 2 * ln_bounds(Fr(8 * 400 * 400 * 1000))[0],
       "B: DET fails at (400,400,400), |G|=2")
    # the two union-bound endpoints of Lemma 5.1 at L = Bcap = 400
    ok(3 * 400 * Fr(8 * 400 * 400 * 1000) ** -14 <= Fr(1, 1000),
       "B: split-set agreeing union")
    ok(Fr(8 * 400 * 400) ** 67 >= Fr(1000) ** 57,
       "B: split-set differing union")

    # (DET) fails at an admissible point: L=400, h=B=800, |G|=2, m=2500 B^3/L
    m = m_lower(800, 400)
    J = Fr(m * 2, 2 * 800)
    ok(J / 800 ** 2 < 2 * ln_bounds(Fr(8 * 400 * 800 * 1000))[0],
       "B: DET fails at (400,800,800), |G|=2")

    # (MAR) fails at an admissible point: L=400, h=B=10^7, |G|=h, m=cap
    L, h, B = 400, 10 ** 7, 10 ** 7
    m = Fr(cap_m(L))
    J = m * h / (2 * h)
    ok(26 * J / h ** 2 < 400, "B: MAR fails at (400,1e7,1e7), |G|=h")
    ok(J / h ** 2 < 2 * ln_bounds(Fr(8 * L * B * 1000))[0],
       "B: DET also fails at (400,1e7,1e7)")

    # Lemma 5.2's second inequality: the displayed constant is too weak
    ok(Fr(14, 15) ** 2 / 30 * 2 < 1, "B: (14/15)^2/30 does not follow from DET")
    ok(Fr(41, 60) ** 2 /
       (Fr(1, 30) + Fr(41, 90 * 400)) >= 13, "B: 41/60 gap exponent >= 13")

    # majority: (1/2) ln(144/23) >= ln 2 iff 144 >= 92
    ok(144 >= 92, "B: majority 144 >= 92")
    ok(Fr(1, 2) * ln_bounds(Fr(144, 23))[0] >= LN2_HI, "B: D >= ln 2")
    ok(Fr(15, 1000) < Fr(1, 24) and Fr(17, 1000) < Fr(1, 24),
       "B: per-block failures < 1/24")

    # geometric factor of sum_{j>=L} exp(-j/3) is 1/(1-e^{-1/3}) >= 25/7 > 3
    ok(Fr(27, 10) ** 3 >= Fr(25, 18) ** 3, "B: e >= (25/18)^3")
    ok(Fr(1) / (1 - Fr(18, 25)) == Fr(25, 7), "B: geometric factor 25/7")


# ----------------------------------------------------------------------
# Block C: three-point laws and factors.
# ----------------------------------------------------------------------
def _probs(a, b, c):
    Pp = Pm = P0 = Fr(0)
    for ya, yb, yc in product(range(4), repeat=3):
        p = K_ROW(a, ya) * K_ROW(b, yb) * K_ROW(c, yc)
        d = (1 if yc != ya else 0) - (1 if ya != yb else 0)
        if d == 1:
            Pp += p
        elif d == -1:
            Pm += p
        else:
            P0 += p
    return P0, Pp, Pm


def _factor(a, b, c):
    P0, Pp, Pm = _probs(a, b, c)
    return P0 + Pp / Fr(27, 10) ** 2 + Pm * Fr(28, 10) ** 2


def block_c():
    ok(_probs(0, 0, 0) == (Fr(8173, 9000), Fr(827, 18000), Fr(827, 18000)),
       "C: Ue law")
    ok(_probs(0, 0, 1) == (Fr(2567, 27000), Fr(47953, 54000), Fr(913, 54000)),
       "C: Ud law")
    Ue, Ud = _factor(0, 0, 0), _factor(0, 0, 1)
    ok(Ue == Fr(209069209, 164025000), "C: Ue exact")
    ok(Ud == Fr(171951371, 492075000), "C: Ud exact")
    ok(Ue > 1 > Ud, "C: Ue > 1 > Ud")
    ok(Ud * Ud <= Fr(1, 8), "C: Ud^2 <= 1/8")
    ok(Ue ** 25 <= 512, "C: Ue^25 <= 2^9")
    F2 = max(_factor(a, b, c) for a in range(4) for b in range(4)
             for c in range(4) if a != b)
    ok(F2 == Fr(3473783051, 492075000), "C: F2 exact")
    ok(F2 <= 8, "C: F2 <= 8")
    for a in range(4):
        for c in range(4):
            ok(_factor(a, a, c) == (Ue if c == a else Ud), "C: a=b symmetry")


# ----------------------------------------------------------------------
# Block D: the accuracy inequality (I).
# ----------------------------------------------------------------------
def i_terms(L, h, B, G, k, m):
    lo, hi = ln_bounds(Fr(4 * h * 1000))
    a_lo, a_hi = lo / (2 * m), hi / (2 * m)
    lo, hi = ln_bounds(Fr(4 ** k * h * L * 1000))
    c = Fr(15, 14) ** 2 * k * k
    b_lo, b_hi = c * h * lo / (m * G), c * h * hi / (m * G)
    return (a_lo, a_hi), (b_lo, b_hi)


def i_verdict(L, h, B, G, k, m):
    """1 = certified holds, -1 = certified fails, 0 = undecided."""
    (a_lo, a_hi), (b_lo, b_hi) = i_terms(L, h, B, G, k, m)
    D = Fr(1, 2 * h * B)
    if le_sqrt_sum(a_hi, b_hi, D):
        return 1
    if not le_sqrt_sum(a_lo, b_lo, D):
        return -1
    return 0


def i_verdict_capped(L, h, B, G, k):
    return i_verdict(L, h, B, G, k, min(m_lower(B, L), Fr(cap_m(L))))


def i_verdict_uncapped(L, h, B, G, k):
    return i_verdict(L, h, B, G, k, m_lower(B, L))


def least_hold(L, h, G, k, capped=False):
    lo, hi = 1, 10 ** 40
    fn = i_verdict_capped if capped else i_verdict_uncapped
    while fn(L, h, hi, G, k) != 1:
        hi *= 2
        if hi > 10 ** 60:
            raise AssertionError("no hold found")
    while lo < hi:
        mid = (lo + hi) // 2
        v = fn(L, h, mid, G, k)
        if v == 0:
            raise AssertionError("undecided at %d" % mid)
        if v == 1:
            hi = mid
        else:
            lo = mid + 1
    return lo


def greatest_hold_capped(L, h, G, k, start):
    lo, hi = start, 10 ** 40
    while i_verdict(L, h, hi, G, k, Fr(cap_m(L))) != -1:
        hi *= 2
        if hi > 10 ** 60:
            raise AssertionError("no fail found")
    while lo < hi:
        mid = (lo + hi + 1) // 2
        v = i_verdict(L, h, mid, G, k, Fr(cap_m(L)))
        if v == 0:
            raise AssertionError("undecided at %d" % mid)
        if v == 1:
            lo = mid
        else:
            hi = mid - 1
    return lo


def block_d():
    # The shipped table, evaluated at the uncapped m = 2500 B^3 / L.
    rows = [
        (400, 400, 400, 1, -1), (400, 400, 400, 3, -1),
        (400, 400, 10 ** 5, 1, -1), (400, 400, 10 ** 5, 3, -1),
        (400, 400, 10 ** 9, 1, 1), (400, 400, 10 ** 9, 3, 1),
        (10 ** 4, 10 ** 4, 10 ** 4, 1, -1),
        (10 ** 3, 10 ** 3, 10 ** 3, 1, -1),
        (10 ** 3, 10 ** 3, 10 ** 12, 1, 1), (10 ** 3, 10 ** 3, 10 ** 12, 3, 1),
        (10 ** 3, 10 ** 4, 10 ** 14, 1, 1), (10 ** 3, 10 ** 4, 10 ** 14, 3, 1),
    ]
    for L, h, B, k, want in rows:
        ok(i_verdict_uncapped(L, h, B, h, k) == want,
           "D: shipped verdict %s" % ((L, h, B, k),))

    # With the actual cap on m, every "holds" row of the table changes.
    ok(i_verdict_capped(400, 400, 10 ** 9, 400, 1) == -1,
       "D: capped (400,400,1e9) pair fails")
    ok(i_verdict_capped(400, 400, 10 ** 9, 400, 3) == -1,
       "D: capped (400,400,1e9) triple fails")
    ok(i_verdict_capped(10 ** 3, 10 ** 3, 10 ** 12, 1000, 1) == -1,
       "D: capped (1e3,1e3,1e12) pair fails")
    ok(i_verdict_capped(10 ** 3, 10 ** 3, 10 ** 12, 1000, 3) == -1,
       "D: capped (1e3,1e3,1e12) triple fails")
    ok(i_verdict_capped(10 ** 3, 10 ** 4, 10 ** 14, 10 ** 4, 1) == -1,
       "D: capped (1e3,1e4,1e14) pair fails")
    # exact reversal at an admissible point (h = 6L/5 = 1200, L = 1000)
    ok(i_verdict_uncapped(1000, 1200, 10 ** 12, 1200, 1) == 1,
       "D: uncapped (1000,1200,1e12) holds")
    ok(i_verdict_capped(1000, 1200, 10 ** 12, 1200, 1) == -1,
       "D: capped (1000,1200,1e12) fails")

    # step 6: an error vector within the Lemma 6.4 bound can make H_acc empty
    L, h, Bcap, G, k = 400, 800, 2 * 10 ** 7, 2, 1
    m = Fr(cap_m(L))
    (a_lo, a_hi), (b_lo, b_hi) = i_terms(L, h, Bcap, G, k, m)
    c = Fr(1, Bcap) - Fr(1, 2 * Bcap ** 2)
    ok(c * c <= b_hi, "D: H_acc-empty error within Delta")
    ok(c > Fr(1, 2 * Bcap), "D: h'=1 rejected")
    ok((1 - Fr(1, Bcap)) * (1 - Fr(1, 2 * Bcap)) < 1 - Fr(1, 2 * Bcap),
       "D: h' < Bcap stays below 1 - 1/(2Bcap)")

    # The exact boundary with the cap: B_cap, B*, B_hold.
    ok(iroot(cap_m(400) * 400 // 2500, 3) == 4651, "D: B_cap(400)")
    ok(iroot(cap_m(1000) * 1000 // 2500, 3) == 2977170, "D: B_cap(1000)")
    ok(iroot(cap_m(4000) * 4000 // 2500, 3) == 13093733799625726324,
       "D: B_cap(4000)")
    ok(least_hold(400, 400, 400, 1) == 5755751, "D: B*(400,400,G=h)")
    ok(least_hold(1000, 1200, 1200, 1) == 141332557, "D: B*(1000,1200,G=h)")
    ok(least_hold(4000, 4800, 4800, 1) == 10060005652, "D: B*(4000,4800,G=h)")
    ok(least_hold(4000, 4800, 1, 1) == 20683803416830, "D: B*(4000,4800,G=1) pair")
    ok(least_hold(4000, 4800, 1, 3) == 204566283617197, "D: B*(4000,4800,G=1) triple")
    # no B holds at L=400 or L=1000: B* exceeds B_cap and B_cap itself fails
    ok(5755751 > 4651 and i_verdict(400, 400, 4651, 400, 1, Fr(cap_m(400))) == -1,
       "D: no hold at L=400")
    ok(141332557 > 2977170
       and i_verdict(1000, 1200, 2977170, 1200, 1, Fr(cap_m(1000))) == -1,
       "D: no hold at L=1000")
    # a genuine holding region after the repair: L=4000, h=4800
    for G, k in ((4800, 1), (1, 1), (1, 3)):
        ok(i_verdict_capped(4000, 4800, 10 ** 18, G, k) == 1,
           "D: repaired hold at (4000,4800,1e18) G=%d k=%d" % (G, k))
    ok(greatest_hold_capped(4000, 4800, 1, 3, 10 ** 19)
       == 3312670446964042573644, "D: B_hold(4000,4800,G=1,triple)")
    ok(greatest_hold_capped(4000, 4800, 1, 1, 10 ** 19)
       == 10417897021535506788532, "D: B_hold(4000,4800,G=1,pair)")
    ok(greatest_hold_capped(4000, 4800, 4800, 1, 10 ** 19)
       == 472385054310353015504682, "D: B_hold(4000,4800,G=h,pair)")
    # the table's verdicts are |G| = h only; smaller |G| can reverse them
    ok(i_verdict_uncapped(400, 400, 10 ** 9, 1, 1) == -1,
       "D: (400,400,1e9) pair fails at |G|=1")
    ok(i_verdict_uncapped(10 ** 3, 10 ** 4, 10 ** 14, 2, 3) == -1,
       "D: (1e3,1e4,1e14) triple fails at |G|=2")
    ok(i_verdict_uncapped(10 ** 3, 10 ** 4, 10 ** 14, 1, 3) == -1,
       "D: (1e3,1e4,1e14) triple fails at |G|=1")

    # monotonicity in B for fixed (L,h,G,k): the boundary is a single threshold
    ok(i_verdict_capped(4000, 4800, 10 ** 10, 1, 3) == -1
       and i_verdict_capped(4000, 4800, 10 ** 15, 1, 3) == 1,
       "D: monotone in B")


# ----------------------------------------------------------------------
# Block E: finite combinatorics.
# ----------------------------------------------------------------------
def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def block_e():
    for k in range(1, 7):
        for a in product((0, 1), repeat=k):
            for b in product((0, 1), repeat=k):
                if ham(a, b) > 2:
                    continue
                for c in product((0, 1), repeat=k):
                    if ham(a, c) > 2 or ham(b, c) > 2:
                        continue
                    U = sum(1 for i in range(k) if not (a[i] == b[i] == c[i]))
                    ok(U <= 3, "E: |U| <= 3 binary k=%d" % k)
    # Z4 triples at L = 3, exhaustive
    worstU = 0
    memo = {}
    for words in product(product(range(4), repeat=3), repeat=3):
        if len(set(words)) < 3:
            continue
        if max(ham(words[0], words[1]), ham(words[0], words[2]),
               ham(words[1], words[2])) > 2:
            continue
        U = sum(1 for i in range(3) if not (words[0][i] == words[1][i] == words[2][i]))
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
            n = len(key)
            for r in range(1, min(n, 4) + 1):
                for idxs in combinations(range(n), r):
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
    ok(64 ** 3 == 262144, "E: model count")
    ok(sum(comb(400, j) * 3 ** j for j in range(4)) == 286563001,
       "E: N_ball(400)")

    # pair profile at L=2 (evidence): differing coordinate has two elevated
    # letters, agreeing coordinate one, for alpha in {1/3,1/2,2/3}.
    for w1 in product(range(4), repeat=2):
        for w2 in product(range(4), repeat=2):
            if w1 == w2 or ham(w1, w2) > 2:
                continue
            D = {i for i in range(2) if w1[i] != w2[i]}
            for alpha in (Fr(1, 3), Fr(1, 2), Fr(2, 3)):
                for i in range(2):
                    freq = [alpha * K_ROW(w1[i], l) + (1 - alpha) * K_ROW(w2[i], l)
                            for l in range(4)]
                    high = [l for l in range(4) if freq[l] > Fr(1, 60)]
                    low = [l for l in range(4) if freq[l] == Fr(1, 60)]
                    if i in D:
                        ok(len(high) == 2 and len(low) == 2,
                           "E: differing coordinate profile")
                    else:
                        ok(len(high) == 1, "E: agreeing coordinate profile")


# ----------------------------------------------------------------------
# Block F: Lemma 6.5 on small instances.
# ----------------------------------------------------------------------
def min_multiple(thetahat, Bcap):
    H = [hp for hp in range(1, Bcap + 1)
         if all(min((t * hp) % 1, 1 - (t * hp) % 1) < Fr(1, 2 * Bcap)
                for t in thetahat.values())]
    if not H:
        return None, None
    hp = min(H)
    return hp, {w: round(thetahat[w] * hp) for w in thetahat}


def compositions(h, k):
    if k == 1:
        yield (h,)
        return
    for first in range(1, h - k + 2):
        for rest in compositions(h - first, k - 1):
            yield (first,) + rest


def gcd_list(xs):
    g = 0
    for x in xs:
        a, b = g, x
        while b:
            a, b = b, a % b
        g = a
    return g


def block_f():
    tested = 0
    for h in range(2, 7):
        for Bcap in (h, 2 * h):
            for k in range(1, 4):
                for m in compositions(h, k):
                    if gcd_list(m) != 1:
                        continue
                    base = {w: Fr(m[w], h) for w in range(k)}
                    base[k] = Fr(0)
                    Delta = Fr(1, 2 * h * Bcap) - Fr(1, 10 ** 6 * h * Bcap)
                    ok(Delta < Fr(1, 2 * h * Bcap), "F: Delta below threshold")
                    for signs in product((-1, 1), repeat=k + 1):
                        thetahat = {w: base[w] + signs[w] * Delta for w in base}
                        hp, mhat = min_multiple(thetahat, Bcap)
                        ok(hp == h, "F: min H_acc = h (h=%d Bcap=%d)" % (h, Bcap))
                        ok(all(mhat[w] == m[w] for w in range(k)), "F: rounds to m")
                        ok(mhat[k] == 0, "F: spurious rounds to 0")
                        tested += 1
    ok(tested > 0, "F: instances tested")
    # strictness: at Delta = 1/(2hBcap) the threshold can fail (h=Bcap=1)
    ok(min_multiple({0: Fr(1, 2)}, 1) == (None, None),
       "F: strict inequality is sharp")
    # above the threshold the conclusion can fail
    thetahat = {0: Fr(1, 2) + Fr(1, 8) + Fr(1, 100),
                1: Fr(1, 2) + Fr(1, 8) + Fr(1, 100)}
    ok(min_multiple(thetahat, 2) == (None, None),
       "F: above threshold H_acc empty")
    # Lemma R's 1/(8hBcap) is stronger than 1/(2hBcap)
    ok(Fr(1, 8) < Fr(1, 2), "F: 1/8 < 1/2")


# ----------------------------------------------------------------------
# Block G: Sec. 9.4 algebra and the radius-3 promise scale.
# ----------------------------------------------------------------------
def block_g():
    # mass term with all n reads assigned: (sqrt(theta/n) h B)^2 at h = B
    theta = lambda B: Fr(1, B)
    for L in (400, 1000, 4000):
        for B in (L, 10 ** 6, 10 ** 12):
            n = Fr(30000) * B ** 4 * 3 / L
            sq = (theta(B) / n) * B ** 4  # (sqrt(theta/n) * h * B)^2
            ok(sq == Fr(L, 30000 * B * 3), "G: mass term corrected")
            ok(sq <= Fr(L, 30000 * 3), "G: mass term <= note expression")
    # the note's expression is not always < 1; the corrected one always is
    ok(Fr(10 ** 6, 30000 * 3) > 1, "G: note expression > 1 at L=1e6,u=3")
    for B, u in ((1, 1), (400, 3), (10 ** 18, 10 ** 6)):
        ok(Fr(1, 30000 * B * u) < 1, "G: corrected expression < 1")

    # binomial variance identity, checked by exact enumeration
    for m in (5, 10):
        for th in (Fr(1, 4), Fr(1, 2), Fr(3, 4)):
            ex2 = sum(comb(m, j) * th ** j * (1 - th) ** (m - j) * (j - m * th) ** 2
                      for j in range(m + 1))
            ok(ex2 == m * th * (1 - th), "G: binomial variance identity")
            ok(ex2 / m ** 2 == th * (1 - th) / m, "G: MLE variance identity")

    # radius-3 ball and promise scale
    L, u = 400, 3
    N_ball = sum(comb(L, j) * 3 ** j for j in range(4))
    ok(N_ball == 286563001, "G: N_ball")
    wrong = 30000 * L ** 3 * u
    right = 30000 * L ** 4 * u
    ok(wrong == 5760000000000, "G: note promise nL")
    ok(right == 2304000000000000, "G: correct promise nL")
    ok(right == wrong * L, "G: correct promise is L times the note's")
    ok(N_ball <= wrong and N_ball <= right, "G: ball fit under both scales")
    ok(Fr(wrong, N_ball) == Fr(5760000000000, 286563001), "G: note ratio")
    # N_ball * L <= 10 L^4 <= 30000 L^4 u <= nL: polynomial bound
    ok(sum(comb(L, j) * 3 ** j for j in range(4)) <= 10 * L ** 3,
       "G: N_ball <= 10 L^3 at L=400")
    for L2 in range(2, 40):
        ok(sum(comb(L2, j) * 3 ** j for j in range(4)) <= 10 * L2 ** 3,
           "G: N_ball <= 10 L^3")
    ok(10 <= 30000 * u, "G: 10 L^4 <= 30000 L^4 u")


# ----------------------------------------------------------------------
# Block H: runtime summation.
# ----------------------------------------------------------------------
def block_h():
    # per block: Bcap^2 <= sqrt(nL/(30000u)) <= nL
    for n, L, u, Bcap in ((10 ** 23, 400, 3, 10 ** 5),
                        (10 ** 27, 1000, 3, 10 ** 6),
                        (10 ** 30, 4000, 7, 10 ** 5)):
        n, L, u, Bcap = Fr(n), Fr(L), Fr(u), Fr(Bcap)
        ok(Bcap ** 4 <= n * L / (30000 * u), "H: Bcap hypothesis")
        ok(Bcap ** 2 <= n * L, "H: per-block cost <= nL")
    # total over nb <= 2u blocks: (u+1) Bcap^2 <= 2 sqrt(u n L/30000) <= nL
    for n, L, u in ((1, 1, 1), (10 ** 6, 400, 3), (10 ** 30, 4000, 10 ** 6)):
        n, L, u = Fr(n), Fr(L), Fr(u)
        ok(4 * u <= 30000 * n * L, "H: 4u <= 30000 nL")
        ok(4 * u * n * L / 30000 <= (n * L) ** 2, "H: total <= nL")


# ----------------------------------------------------------------------
# Block I: membership and status arithmetic.
# ----------------------------------------------------------------------
def K_lt(L, bound):
    """K(L) < bound, exactly."""
    return L * L * 3307 ** L <= bound * bound * 3136 ** L


def K_gt(L, bound):
    """K(L) > bound, exactly."""
    return bound * bound * 3136 ** L <= L * L * 3307 ** L


def block_i():
    # R2 = {6L/5 <= h < K}
    ok(400 < 6 * 400 // 5, "I: (400,400) not in R2")
    ok(1000 < 6 * 1000 // 5, "I: (1e3,1e3) not in R2")
    ok(10000 < 6 * 10000 // 5, "I: (1e4,1e4) not in R2")
    ok(10 ** 4 >= 6 * 1000 // 5 and K_gt(1000, 10 ** 4), "I: (1e3,1e4) in R2")
    ok(K_lt(400, 17000000), "I: K(400) < 1.7e7")
    ok(10 ** 9 > 17000000, "I: B=1e9 exceeds K(400)")
    # tiers
    ok(Fr(8, 25) > Fr(29, 100) > Fr(13, 50), "I: tier slopes")
    ok(8 * 1000 // 25 - 1 == 319, "I: tau(1000) = 319")
    ok(29 * 1000 // 100 - 1 == 289, "I: tier B at L=1000 is 289")
    ok(319 > 289, "I: tau(1000) > tier B")
    ok(8 * 4000 // 25 - 1 == 1279, "I: tau(4000) = 1279")
    ok(13 * 4000 // 50 - 1 == 1039, "I: tier C at L=4000 is 1039")
    ok(1279 > 1039, "I: tau(4000) > tier C")
    # a component of size >= 2 and diameter <= 2 has dmin <= 2, below every
    # threshold and below the W_band threshold 2L/5 - 1 at L >= 400.
    ok(2 < 127 and 2 < 2 * 400 // 5 - 1, "I: dmin 2 below thresholds")
    # Kguard >= K at the checked lengths
    for L in (400, 1000, 4000):
        ok(_Kguard(L) ** 2 * 3136 ** L >= L * L * 3307 ** L,
           "I: Kguard >= K at L=%d" % L)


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
    print("OK: %d exact checks passed (r2-sup3 audit)" % CHECKS)


if __name__ == "__main__":
    main()
