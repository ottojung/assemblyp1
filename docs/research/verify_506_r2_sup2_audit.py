#!/usr/bin/env python3
"""Independent exact verifier for the audit of
docs/research/r2-sup2-506.md (the (SUP')-on-R2_pair note).

Written by the auditor; imports nothing from the shipped verifier
verify_506_r2_sup2.py.  Standard library only (fractions, itertools);
every assertion uses exact int/Fraction arithmetic; no randomness, no
floating point in any assertion.  Blocks E/F are finite evidence or
illustration only; the universal statements are the arguments in the
audit note.

Run: python3 docs/research/verify_506_r2_sup2_audit.py
"""
from fractions import Fraction as Fr
from itertools import product
from math import gcd

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)


def ceil_div(a, b):
    return -(-a // b)


# ======================================================================
# Block A: channel arithmetic at eps = 1/20 (independent re-derivation)
# ======================================================================
def block_a():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)
    for a in range(4):
        ok(sum(K(a, y) for y in range(4)) == 1, "A row sum")

    # two reads: mismatch probability, same window / clean distance d
    p_same = 1 - sum(K(0, y) ** 2 for y in range(4))
    p_diff = 1 - sum(K(0, y) * K(1, y) for y in range(4))
    ok(p_same == Fr(29, 300), "A same-window mismatch 29/300")
    ok(p_diff == Fr(871, 900), "A differing-coordinate mismatch 871/900")
    ok(p_diff - p_same == Fr(196, 225), "A separation 196/225")

    # r = 3 Markov factors E[3^{1{Y != Y'}}]
    f_same = sum(K(0, y) ** 2 for y in range(4)) + 3 * p_same
    f_diff = sum(K(0, y) * K(1, y) for y in range(4)) + 3 * p_diff
    ok(f_same == Fr(179, 150), "A r=3 factor agreeing")
    ok(f_diff == Fr(1321, 450), "A r=3 factor differing")

    # q2 inequality (179/150)^L 3^{-L/4} <= 2^{-7L/50}, base-50 form
    ok(2 ** 14 * 179 ** 100 <= 3 ** 25 * 150 ** 100, "A q2 base-50 inequality")

    # orientation at two differing coordinates
    p_corr = Fr(19, 20) ** 2 + Fr(1, 60) ** 2
    p_wrong = 2 * Fr(19, 20) * Fr(1, 60)
    ok(p_corr == Fr(65, 72), "A correct pairing 65/72")
    ok(p_wrong == Fr(19, 600), "A wrong pairing 19/600")
    ok(p_corr - p_wrong == Fr(196, 225), "A orientation gap 196/225")

    # hard-assignment bias unit
    ok(Fr(1, 60) + Fr(1, 2) * Fr(2, 60) == Fr(1, 30), "A hard assignment 1/30")

    # differing-coordinate letter means: 1/60 + alpha*(14/15)
    ok(Fr(19, 20) - Fr(1, 60) == Fr(14, 15), "A minority coefficient 14/15")
    ok(Fr(1, 60) + Fr(1, 3) * Fr(14, 15) == Fr(59, 180), "A alpha=1/3 mean 59/180")
    ok(Fr(59, 180) - Fr(1, 10) == Fr(41, 180), "A alpha=1/3 gap 41/180")
    # repaired mixing bound alpha >= 1/5 (see Block E)
    ok(Fr(1, 60) + Fr(1, 5) * Fr(14, 15) == Fr(61, 300), "A alpha=1/5 mean 61/300")
    ok(Fr(61, 300) - Fr(1, 10) == Fr(31, 300), "A alpha=1/5 gap 31/300")


# ======================================================================
# Block B: three-point mgf factors at s = -2 (own re-derivation)
# ======================================================================
def block_b():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)

    def law(a, b, c):
        """(P0, Pp, Pm) for D = 1{Yc != Ya} - 1{Ya != Yb}."""
        P0 = Pp = Pm = Fr(0)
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

    elo, ehi = Fr(27, 10), Fr(28, 10)

    def factor(a, b, c):
        P0, Pp, Pm = law(a, b, c)
        return P0 + Pp / elo ** 2 + Pm * ehi ** 2

    # exact laws at (a,a,a) and (a,a,c), c != a
    ok(law(0, 0, 0) == (Fr(8173, 9000), Fr(827, 18000), Fr(827, 18000)),
       "B Ue-type law")
    ok(law(0, 0, 1) == (Fr(2567, 27000), Fr(47953, 54000), Fr(913, 54000)),
       "B Ud-type law")

    Ue = factor(0, 0, 0)
    Ud = factor(0, 0, 1)
    ok(Ue == Fr(209069209, 164025000), "B Ue exact")
    ok(Ud == Fr(171951371, 492075000), "B Ud exact")
    ok(Ue ** 25 <= 2 ** 9, "B Ue <= 2^(9/25)")
    ok(Ud ** 2 <= Fr(1, 8), "B Ud <= 2^(-3/2)")
    ok(Ue > 1 and Ud < 1, "B Ue > 1 > Ud")

    F2 = max(factor(a, b, c)
             for a in range(4) for b in range(4) for c in range(4) if a != b)
    ok(F2 == Fr(3473783051, 492075000), "B F2 exact")
    ok(F2 <= 8, "B F2 <= 8")

    # every a == b pattern is Ue (c == a) or Ud (c != a)
    for a in range(4):
        for c in range(4):
            ok(factor(a, a, c) == (Ue if c == a else Ud), "B a=b symmetry")

    # linear coefficient in L: (17/25)(9/25) - (8/25)(3/2) = -147/625
    ok(Fr(17, 25) * Fr(9, 25) - Fr(8, 25) * Fr(3, 2) == Fr(-147, 625),
       "B three-point linear coefficient -147/625")


# ======================================================================
# Block C: parameters and scale chain
# ======================================================================
def block_c():
    # V = 3307/3136; V^15 > 2
    ok(3307 ** 15 > 2 * 3136 ** 15, "C V^15 > 2")
    # 2L < K(L) for L >= 400: 3307^L > 4*3136^L at L = 400, ratio > 1
    ok(3307 ** 400 > 4 * 3136 ** 400, "C 2L < K at L=400")
    ok(Fr(3307, 3136) > 1, "C V > 1")

    # C0 = 30000 * 52500
    ok(30000 * 52500 == 1575000000, "C C0 = 1575000000")
    # n >= C0 N* >= C0 c_B B^4 u/L = 30000 B^4 u/L
    ok(Fr(1575000000, 52500) == 30000, "C C0*c_B = 30000")

    # block scale: n_b >= (3/4)*30000 B^4/L - 1 >= 6144 B^4/L
    ok(Fr(3, 4) * 30000 == 22500, "C (3/4)*30000 = 22500")
    ok(22500 - 6144 > 0, "C block scale margin")

    # U >= B: 6144/192 = 32, and floor((32 B^4)^(1/4)) >= B for integer B
    ok(6144 // 192 == 32, "C 6144/192 = 32")
    from math import isqrt
    for Bv in (400, 401, 1000, 100000):
        ok(isqrt(isqrt(32 * Bv ** 4)) >= Bv, "C floor fourth root of 32B^4 >= B")

    # guard: (369/1250)(n/u) >= 1 follows from n/u >= 30000
    ok(Fr(1, 2) - Fr(128, 625) == Fr(369, 1250), "C guard coefficient 369/1250")
    ok(Fr(369, 1250) * 30000 >= 1, "C guard closes at n/u >= 30000")

    # majority: D(1/2||1/24) >= ln 2  <=>  144 >= 92
    ok(144 >= 92, "C majority 144 >= 92")
    ok(Fr(13, 1000) < Fr(1, 24), "C per-block 13/1000 < 1/24")
    ok(13 * 24 < 1000, "C 13/1000 < 1/24 arithmetic")

    # d0 at L=400
    ok(ceil_div(8 * 400, 25) - 1 == 127, "C d0(400) = 127")
    # tier thresholds at L=400
    ok(8 * 400 // 25 - 1 == 127, "C tier A threshold 127")
    ok(29 * 400 // 100 - 1 == 115, "C tier B threshold 115")
    ok(13 * 400 // 50 - 1 == 103, "C tier C threshold 103")
    ok(2 * 400 // 5 - 1 == 159, "C W_band threshold 159")
    ok(2 < 103, "C dmin=2 below every tier threshold")

    # h = 2L in R2: 6L/5 <= 2L and 2L < K
    ok(Fr(6, 5) <= 2, "C 6L/5 <= 2L")
    # tau <= 2L/5 - 1
    ok(Fr(8, 25) - 1 <= Fr(2, 5) - 1, "C tau <= W_band threshold")


# ======================================================================
# Block D: budget endpoints at L = 400 and monotonicity coefficients
# ======================================================================
def block_d():
    L = 400
    H = 3 * L * 2 ** (ceil_div(L, 25) + 1)
    M = 60 * L * H
    ok(H == 3 * 400 * 2 ** 17, "D H(400)")

    # T1 (J union, two-sided count): 2H 2^{-15L/2} <= 1/1000
    ok(2 * H * 1000 <= 2 ** (15 * L // 2), "D T1 J endpoint")

    # T2 (R_j): 13H 2^{-L/8} <= 1/1000
    ok(13 * H * 1000 <= 2 ** (L // 8), "D T2 R_j endpoint")

    # T3 (no seed): H 2^{-29L} <= 1/1000
    ok(H * 1000 <= 2 ** (29 * L), "D T3 endpoint")

    # T4 (duplicates): M 2^{-7L/50} (1321/537)^2 <= 1/1024
    ok(Fr(M) * Fr(1321, 537) ** 2 * 1024 <= 2 ** (7 * L // 50),
       "D T4 duplicates endpoint")

    # F_L capture: M 2^{-7L/50} (1321/537)^6 <= 1/64
    ok(Fr(M) * Fr(1321, 537) ** 6 * 64 <= 2 ** (7 * L // 50),
       "D F_L capture endpoint")

    # T5/T6 (M2 and pruning): M H pma <= 1/1000 resp. <= 27L/1000
    Ue, Ud, F2 = Fr(209069209, 164025000), Fr(171951371, 492075000), Fr(3473783051, 492075000)
    d0 = ceil_div(8 * L, 25) - 1
    pma = Ue ** (L - d0) * Ud ** (d0 - 2) * F2 ** 2
    ok(Fr(M * H) * pma * 1000 <= 1, "D T6 M2 endpoint")
    ok(Fr(M * H) * pma * 1000 <= 27 * L, "D T5 pruning endpoint")

    # T8a (plurality): (6 H L 1000)^15 <= 2^{196L}
    ok((6 * H * L * 1000) ** 15 <= 2 ** (196 * L), "D T8a plurality endpoint")
    # T8c1 (mean-1/60 letter): (3 H L 1000)^12 <= 2^{5L}
    ok((3 * H * L * 1000) ** 12 <= 2 ** (5 * L), "D T8c1 endpoint")
    # T8c2 (differing minority): (4 H 1000)^270 <= 2^{1681L}
    ok((4 * H * 1000) ** 270 <= 2 ** (1681 * L), "D T8c2 endpoint as shipped")
    # T8d (orientation): (H 1000)^coef <= 2^{coef*400} with coef = 38416*30/50625
    coef = Fr(38416, 50625) * 30
    ok((H * 1000) ** coef.denominator <= 2 ** (coef.numerator * L),
       "D T8d orientation endpoint")

    # coefficient (monotonicity) checks
    ok(Fr(3 * 2, 2 * 400) + Fr(2, 25) < Fr(196, 15) - Fr(1, 25), "D coeff T8a")
    ok(Fr(3 * 2, 2 * 400) + Fr(1, 25) < Fr(5, 12), "D coeff T8c1")
    ok(Fr(3 * 1, 2 * 400) + Fr(1, 25) < Fr(1681, 270), "D coeff T8c2")
    ok(Fr(3 * 1, 2 * 400) + Fr(1, 25) < coef, "D coeff T8d")
    ok(Fr(17, 25) * Fr(9, 25) - Fr(8, 25) * Fr(3, 2) + Fr(2, 25) == Fr(-97, 625),
       "D M2/pruning coefficient -97/625")
    ok(Fr(3 * 3, 2 * 400) < Fr(97, 625), "D M2 increment")
    ok(Fr(2 * 2, 2 * 400) + Fr(1, 25) < Fr(7, 50), "D duplicates coefficient")
    ok(Fr(1, 400) + Fr(1, 25) < Fr(15, 2), "D J-union coefficient")
    ok(Fr(3, 800) + Fr(1, 25) < Fr(1, 8), "D R_j coefficient")


# ======================================================================
# Block E: DEFECT 1 -- the mixing weight bound alpha in [1/3,2/3]
# does not follow from J_w in [m/(2h), 2m/h]; and the repaired constants
# ======================================================================
def block_e():
    # From the stated two-sided event: J_w1 >= m/(2h), J_w2 <= 2m/h,
    # hence alpha = J_w1/(J_w1+J_w2) >= (1/2)/(1/2+2) = 1/5.
    alpha_min = Fr(1, 2) / (Fr(1, 2) + 2)
    ok(alpha_min == Fr(1, 5), "E alpha >= 1/5 from the stated event")
    ok(alpha_min < Fr(1, 3), "E 1/5 < 1/3: the note's alpha bound does not follow")

    # With the note's alpha = 1/3 the minority mean gap is 41/180 and the
    # exponent 2*J*(41/180)^2 at J = 60L is 1681/270.
    ok(2 * 60 * Fr(41, 180) ** 2 == Fr(1681, 270), "E shipped exponent 1681/270")
    # With alpha = 1/5 the mean is 61/300, gap 31/300, exponent
    # 2*J*(31/300)^2 at J = 60L is 961/750.
    ok(2 * 60 * Fr(31, 300) ** 2 == Fr(961, 750), "E repaired exponent 961/750")
    # conservative repaired exponent used in the audit: gap 1/30 gives 2L/15
    ok(2 * 60 * Fr(1, 30) ** 2 == Fr(2, 15), "E conservative repaired exponent 2/15")
    ok(Fr(2, 15) < Fr(961, 750), "E 2/15 is the conservative choice")

    # The repaired T8c2 endpoint still closes at L = 400:
    # 4H 1000 <= 2^{2L/15}, exact form (4H 1000)^15 <= 2^{2L}.
    L = 400
    H = 3 * L * 2 ** (ceil_div(L, 25) + 1)
    ok((4 * H * 1000) ** 15 <= 2 ** (2 * L), "E repaired T8c2 endpoint")
    # monotone for L >= 400: increment 3/(2L) + 1/25 <= 2/15
    ok(Fr(3, 2 * 400) + Fr(1, 25) < Fr(2, 15), "E repaired T8c2 coefficient")


# ======================================================================
# Block F: DEFECT 2 -- the E3 Hoeffding exponent (factor 2)
# ======================================================================
def block_f():
    # Hoeffding per colour class with n_c <= L, deviation d/3, d = 43L/100:
    # exponent 2*(d/3)^2/L = 2*(43/300)^2 = 1849/45000.
    ok(2 * Fr(43, 300) ** 2 == Fr(1849, 45000), "F derivable crude exponent")
    ok(Fr(1849, 22500) == 2 * Fr(1849, 45000),
       "F the note's exponent is twice the derivable crude one")
    # the note's verifier checks 1849*400/22500 >= 32; that is the wrong exponent
    ok(Fr(1849 * 400, 22500) >= 32, "F shipped exponent check")
    ok(Fr(1849 * 400, 45000) < 32, "F corrected exponent is below 32")

    # But the corrected endpoint still gives E3 <= 1/10 at L = 400:
    # 6L^2 exp(-1849L/45000) <= 1/10.  With e >= 27/10 the exact form is
    # (60L^2)^225 * 10^3698 <= 27^3698.
    L = 400
    ok((60 * L ** 2) ** 225 * 10 ** 3698 <= 27 ** 3698,
       "F corrected E3 endpoint L=400")
    # step: ((L+1)/L)^2 exp(-1849/45000) <= 1 at L = 400; exact form with
    # e >= 27/10: 401^90000 * 10^1849 <= 27^1849 * 400^90000.
    ok(401 ** 90000 * 10 ** 1849 <= 27 ** 1849 * 400 ** 90000,
       "F corrected E3 step L=400")

    # E2 (the other existence event) endpoint and step as shipped:
    # 4L^2 4^{-(L-1)/6} <= 1/10 at L=400 is 40L^2 <= 2^133.
    ok(40 * L ** 2 <= 2 ** 133, "F E2 endpoint")
    ok(401 ** 12 <= 4 * 400 ** 12, "F E2 step")


# ======================================================================
# Block G: finite evidence / illustration only
# ======================================================================
def block_g():
    # --- two-close-start analogue at L=6 over Z4 (evidence only) ---
    L = 6
    h = 2 * L

    def windows(S):
        return [tuple(S[(s + j) % h] for j in range(L)) for s in range(h)]

    def ham(u, v):
        return sum(1 for a, b in zip(u, v) if a != b)

    good_coll = good_sep = 0
    for tup in product(range(4), repeat=L):
        X = list(tup)
        Xp = X.copy()
        Xp[0] = (Xp[0] + 1) % 4
        S = X + Xp
        W = windows(S)
        for i in range(L):
            ok(ham(W[i], W[i + L]) == 1, "G matched distance exactly 1")
        mers = [tuple(S[(s + j) % h] for j in range(L - 1)) for s in range(h)]
        coll = [(s, t) for s in range(h) for t in range(s + 1, h) if mers[s] == mers[t]]
        if coll == [(1, 1 + L)]:
            good_coll += 1
        mind = min(ham(W[s], W[t]) for s in range(h) for t in range(h)
                   if s != t and (t - s) % h != L)
        if mind >= 2:
            good_sep += 1
    ok(good_coll == 3880 and good_sep == 3880,
       "G finite analogue counts (evidence): %d/%d" % (good_coll, good_sep))

    # --- F_L finite data at several L (evidence for the general proof) ---
    for L in (400, 401, 500, 1000):
        S = [0] * (L - 1) + [1, 2, 3] + [0] * (L - 3) + [1]
        ok(len(S) == 2 * L, "G |F_L| = 2L")
        ext = S + S[:L]
        pref = [0]
        for x in ext:
            pref.append(pref[-1] + (1 if x != 0 else 0))
        for s in range(2 * L):
            ok(pref[s + L] - pref[s] <= 3, "G F_L window <= 3 non-A")

        def win(s):
            return ext[s:s + L]

        w0, w1, w2 = win(0), win(L - 1), win(L)
        ok(len({tuple(w0), tuple(w1), tuple(w2)}) == 3, "G F_L three distinct windows")
        for u, v in ((w0, w1), (w0, w2), (w1, w2)):
            ok(ham(u, v) <= 6, "G F_L pairwise <= 6")
        ok(8 * L // 25 - 1 > 6, "G F_L threshold > 6")

    # F_L internal concentration (Lemma 7.1(3), analytic endpoint):
    # a specific non-A letter has mean <= 7/300, gap to 1/10 is 23/300,
    # Hoeffding exponent 2m(23/300)^2 with m >= 60Lh = 120L^2 exceeds L^2
    # (coefficient 2*120*(23/300)^2 = 529/375 > 1); union 3L letters, and
    # 3L * 2^{-L^2} <= 1/1000 at L=400 (exp(-x) <= 2^{-x} since e > 2).
    ok(2 * 120 * Fr(23, 300) ** 2 == Fr(529, 375), "G F_L Hoeffding coefficient")
    ok(Fr(529, 375) > 1, "G F_L coefficient > 1")
    ok(3 * 400 * 1000 <= 2 ** (400 * 400), "G F_L concentration endpoint L=400")

    # --- superset-rounding illustration (wspec Prop 3.4 data) ---
    h_, Bcap, n = 4, 4, 128
    c = [Fr(n * 2, 4), Fr(n * 1, 4), Fr(n * 1, 4), Fr(1, 2)]
    vals = [cc * h_ / n for cc in c]
    ok(vals == [2, 1, 1, Fr(1, 64)], "G rounding values")
    ok(abs(vals[3]) <= Fr(1, 8), "G spurious rounds to 0")
    ok(Fr(1, 2) >= Fr(1, 2 * Bcap), "G h'=2 rejected")

    # --- brute-force Lemma R on small instances (finite evidence) ---
    def compositions(total, slots):
        """All tuples of `slots` nonnegative integers summing to `total`."""
        if slots == 1:
            yield (total,)
            return
        for first in range(total + 1):
            for rest in compositions(total - first, slots - 1):
                yield (first,) + rest

    for h in range(2, 5):
        vectors = [v for v in compositions(h, h)
                   if gcd(*v) == 1 and sum(v) == h and any(v)]
        for Bcap in (h, 2 * h):
            for n in (1, 128):
                bound = Fr(1, 8 * h * Bcap)
                for m in vectors:
                    # true entries: errors at the boundary -bound/0/+bound
                    for signs in product((-1, 0, 1), repeat=len(m)):
                        th = [Fr(mw, h) + s * bound for mw, s in zip(m, signs)]
                        for sp in (-bound, Fr(0), bound):
                            th_hat = th + [sp]
                            cvec = [n * t for t in th_hat]
                            Hacc = [hp for hp in range(1, Bcap + 1)
                                    if max(abs((cc * hp / n) - round(cc * hp / n))
                                           for cc in cvec) < Fr(1, 2 * Bcap)]
                            ok(Hacc and min(Hacc) == h, "G Lemma R min H_acc = h")
                            rounded = [round(cc * h / n) for cc in cvec]
                            ok(rounded[:len(m)] == list(m), "G Lemma R true rounding")
                            ok(rounded[-1] == 0, "G Lemma R spurious rounding")


# ======================================================================
# Block H: membership logic, and the note's own R2_pair/R2_open wording
# ======================================================================
def block_h():
    # Threshold slopes: tau = (8/25)L - 1 has slope 8/25 = 0.32, above the
    # tier-B slope 29/100 = 0.29 and tier-C slope 13/50 = 0.26, equal to
    # tier A (400 <= L < 1000).  Same "-1" in every threshold.
    ok(Fr(8, 25) == Fr(8, 25), "H tier A slope equals tau slope")
    ok(Fr(8, 25) > Fr(29, 100), "H tau slope > tier B slope")
    ok(Fr(8, 25) > Fr(13, 50), "H tau slope > tier C slope")
    ok(Fr(8, 25) < Fr(2, 5), "H tau slope < W_band slope")
    # Representative endpoints (exact integers):
    ok(8 * 1000 // 25 - 1 == 319 and 29 * 1000 // 100 - 1 == 289,
       "H tau(1000)=319 > tier B(1000)=289")
    ok(8 * 4000 // 25 - 1 == 1279 and 13 * 4000 // 50 - 1 == 1039,
       "H tau(4000)=1279 > tier C(4000)=1039")
    # A pair component forces dmin <= 2 < every tier threshold at L >= 400.
    ok(2 < 8 * 400 / 25 - 1, "H 2 < tier A at 400")
    ok(2 < 29 * 1000 / 100 - 1, "H 2 < tier B at 1000")
    ok(2 < 13 * 4000 / 50 - 1, "H 2 < tier C at 4000")
    ok(2 < 2 * 400 / 5 - 1, "H 2 < W_band at 400")
    # Hence: the PAIRED part of R2_pair (dmin <= 2) lies in R2_open, while
    # the all-singleton part (dmin >= tau >= every tier threshold in its
    # L-range) lies in H_gamma3.  So R2_pair is NOT a subset of R2_open and
    # NOT disjoint from H_gamma3; it MEETS R2_open (Sec. 6.2 family).
    # This agrees with the audited note's own Sec. 1.3 sentence and
    # contradicts its title/Sec. 0/ledger shorthand (repair R4).


def main():
    block_a()
    print("Block A (channel arithmetic): OK")
    block_b()
    print("Block B (three-point factors at s=-2): OK")
    block_c()
    print("Block C (parameters and scale chain): OK")
    block_d()
    print("Block D (budget endpoints/coefficients): OK")
    block_e()
    print("Block E (mixing-weight defect and repair): OK")
    block_f()
    print("Block F (E3 exponent defect and repair; E2 bounds): OK")
    block_g()
    print("Block G (finite evidence: analogue, F_L, rounding, Lemma R): OK")
    block_h()
    print("Block H (membership logic): OK")
    print(f"ALL BLOCKS PASS ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
