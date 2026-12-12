#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-sup2-506.md (SUP' on an explicit
subclass of R2_open; Goal B).  Standard library only; exact int/Fraction
arithmetic in every assertion; no randomness; no floating point in any
assertion (float() is never used).  Finite blocks E/F are labelled
evidence/illustration only; the universal statements are the proofs in
the note.  Run: python3 docs/research/verify_506_r2_sup2.py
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


# ----------------------------------------------------------------------
# Block A: channel constants (eps = 1/20; K(a,a)=19/20, K(a,b)=1/60).
# ----------------------------------------------------------------------
def block_a():
    K = lambda a, y: Fr(19, 20) if a == y else Fr(1, 60)
    for a in range(4):
        ok(sum(K(a, y) for y in range(4)) == 1, "A: K row sum")
    p_eq_same = sum(K(0, y) * K(0, y) for y in range(4))          # 271/300
    p_eq_diff = sum(K(0, y) * K(1, y) for y in range(4))          # 29/900
    ok(p_eq_same == Fr(271, 300), "A: P(equal outputs, same letter)")
    ok(p_eq_diff == Fr(29, 900), "A: P(equal outputs, differ letters)")
    ok(1 - p_eq_same == Fr(29, 300), "A: same-window mismatch 29/300")
    ok(1 - p_eq_diff == Fr(871, 900), "A: differing mismatch 871/900")
    ok(Fr(871, 900) - Fr(29, 300) == Fr(196, 225), "A: separation 196/225")
    # r = 3 Markov factors E[3^{1{Y!=Y'}}]
    f_same = p_eq_same + 3 * (1 - p_eq_same)
    f_diff = p_eq_diff + 3 * (1 - p_eq_diff)
    ok(f_same == Fr(179, 150), "A: r=3 factor, same letter")
    ok(f_diff == Fr(1321, 450), "A: r=3 factor, differing letters")
    # audited q2 inequality (179/150)^L 3^{-L/4} <= 2^{-7L/50}, base-50 form:
    # (179/150)^100 <= 3^25 / 2^14  <=>  2^14 * 179^100 <= 3^25 * 150^100
    ok(2**14 * 179**100 <= 3**25 * 150**100, "A: q2 base-50 inequality")
    # orientation (two differing coordinates): correct vs wrong pairing
    p_corr = Fr(19, 20) ** 2 + Fr(1, 60) ** 2
    p_wrong = 2 * Fr(19, 20) * Fr(1, 60)
    ok(p_corr == Fr(65, 72), "A: correct-pairing probability 65/72")
    ok(p_wrong == Fr(19, 600), "A: wrong-pairing probability 19/600")
    ok(p_corr - p_wrong == Fr(196, 225), "A: orientation gap 196/225")
    # hard-assignment bias unit (context): 1/60 + (1/2)(2/60) = 1/30
    ok(Fr(1, 60) + Fr(1, 2) * Fr(2, 60) == Fr(1, 30), "A: hard-assignment 1/30")
    # differing-coordinate letter frequencies at mixture weight alpha:
    # P(letter a) = alpha*19/20 + (1-alpha)*1/60; gap to 1/60 is alpha*14/15
    ok(Fr(19, 20) - Fr(1, 60) == Fr(14, 15), "A: minority gap coefficient 14/15")
    # minority letter at alpha=1/3: 1/60 + (1/3)(14/15) = 59/180; gap to 1/10 is 41/180
    # (pre-repair context: alpha=1/3 does not follow from the count event, R1)
    ok(Fr(1, 60) + Fr(1, 3) * Fr(14, 15) == Fr(59, 180), "A: minority freq at alpha=1/3")
    ok(Fr(59, 180) - Fr(1, 10) == Fr(41, 180), "A: minority gap to threshold 41/180")
    # audit R1: J_w in [m/(2h), 2m/h] gives only alpha >= 1/5 (exact
    # counterexample J_w1 = m/(2h), J_w2 = 2m/h), never alpha >= 1/3.
    ok(Fr(1, 2) / (Fr(1, 2) + 2) == Fr(1, 5), "A: alpha >= 1/5 from the count event")
    ok(Fr(1, 5) < Fr(1, 3), "A: 1/5 < 1/3 (the alpha>=1/3 step is false)")
    # repaired minority mean at alpha=1/5: 1/60 + (1/5)(14/15) = 61/300,
    # gap to 1/10 is 31/300; at J >= 60L the exponent is 961/750.
    ok(Fr(1, 60) + Fr(1, 5) * Fr(14, 15) == Fr(61, 300), "A: minority freq at alpha=1/5")
    ok(Fr(61, 300) - Fr(1, 10) == Fr(31, 300), "A: minority gap to threshold 31/300")
    ok(2 * 60 * Fr(31, 300) ** 2 == Fr(961, 750), "A: repaired exponent 961/750")


# ----------------------------------------------------------------------
# Block B: parameters (V, K, Bcap/C0 arithmetic, majority constant).
# ----------------------------------------------------------------------
def block_b():
    ok(3307**15 > 2 * 3136**15, "B: V^15 > 2")
    # (2L)^2 < L^2 * V^L  <=>  3307^L > 4 * 3136^L ; endpoint L=400 + ratio
    ok(3307**400 > 4 * 3136**400, "B: 2L < K at L=400 (exact integers)")
    ok(Fr(3307, 3136) > 1, "B: step ratio 3307/3136 > 1")
    # C0 = 30000 * 52500 (Bcap >= B) dominates the block-scale constant
    ok(30000 * 52500 == 1575000000, "B: C0 = 1575000000")
    ok(Fr(6145 * 4, 3) * 52500 == 430150000, "B: block-scale constant 430150000 < C0")
    ok(430150000 < 1575000000, "B: C0 dominates")
    # at C0: n_b >= (3/4)*30000 B^4/L - 1 = 22500 B^4/L - 1 >= 6144 B^4/L
    ok(Fr(3, 4) * 30000 == 22500 and 22500 > 6144, "B: block scale at C0")
    # majority: D(1/2||1/24) >= ln 2  <=>  (1/2)ln(144/23) >= ln 2  <=>  144 >= 92
    ok(144 >= 92, "B: majority D(1/2||1/24) >= ln2 (144>=92)")
    ok(Fr(128, 625) < Fr(1, 2), "B: guard arithmetic 6144/30000=128/625 < 1/2")
    # tier threshold at L=400: 8L/25 - 1 = 127
    ok(8 * 400 // 25 - 1 == 127, "B: tier d0 at L=400 is 127")


# ----------------------------------------------------------------------
# Block C: three-point mgf factors at s=-2 (own re-derivation).
# D_coord = 1{Yc != Ya} - 1{Ya != Yb}; E[exp(-2 D)] bounded using the
# imported audited bounds e in [27/10, 28/10] (gamma-band Sec. 1, block A):
#   factor <= P0 + Pp/(27/10)^2 + Pm*(28/10)^2.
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

    P0u, Ppu, Pmu = probs(0, 0, 0)
    ok((P0u, Ppu, Pmu) == (Fr(8173, 9000), Fr(827, 18000), Fr(827, 18000)),
       "C: Ue-type three-point law")
    P0d, Ppd, Pmd = probs(0, 0, 1)
    ok((P0d, Ppd, Pmd) == (Fr(2567, 27000), Fr(47953, 54000), Fr(913, 54000)),
       "C: Ud-type three-point law")
    Ue = factor(0, 0, 0)
    Ud = factor(0, 0, 1)
    ok(Ue == Fr(209069209, 164025000), "C: Ue exact rational bound")
    ok(Ud == Fr(171951371, 492075000), "C: Ud exact rational bound")
    ok(Ud * Ud <= Fr(1, 8), "C: Ud <= 2^{-3/2}")
    ok(Ue**25 <= 512, "C: Ue <= 2^{9/25}")
    F2 = max(factor(a, b, c) for a in range(4) for b in range(4) for c in range(4) if a != b)
    ok(F2 <= 8, "C: F2 (a!=b patterns) <= 8")
    ok(F2 == Fr(3473783051, 492075000), "C: F2 exact maximum")
    # every pattern with a == b is one of the two types above (checked)
    for a in range(4):
        for c in range(4):
            if c == a:
                ok(factor(a, a, c) == Ue, "C: a=b=c factor = Ue")
            else:
                ok(factor(a, a, c) == Ud, "C: a=b!=c factor = Ud")
    return Ue, Ud, F2


# ----------------------------------------------------------------------
# Block D: budget endpoint inequalities at L=400 and coefficient checks.
# Bounds used (note Sec. 4): h <= Kguard <= 3L*2^{ceil(L/25)} <= 3L*2^{L/25+1},
# m <= 60L*Kguard.  exp(-x) <= 2^{-x} (e > 2) is used throughout.
# Endpoint integers are checked at L=400; monotonicity for L>=400 follows
# from the coefficient checks (increment of log2 bound <= k/(L ln 2) + a - c
# with ln(1+1/L) <= 1/L and imported ln 2 >= 2/3; audited gamma Sec. 1).
# ----------------------------------------------------------------------
def block_d(Ue, Ud, F2):
    L = 400
    H = 3 * L * 2 ** (ceil_div(L, 25) + 1)          # upper bound for h, Kguard
    M = 60 * L * H                                  # upper bound for m
    ok(H == 3 * 400 * 2**17, "D: H(400)")
    # T1/T7 (J-union, J-concentration): 2H * 2^{-15L/2} <= 1/1000
    ok(2 * H * 1000 <= 2 ** (15 * L // 2), "D: J-union endpoint")
    # T2 (R_j group budget): 13 H 2^{-L/8} <= 1/1000
    ok(13 * H * 1000 <= 2 ** (L // 8), "D: R_j endpoint")
    # T3 (no-seed): H 2^{-29L} <= 1/1000
    ok(H * 1000 <= 2 ** (29 * L), "D: no-seed endpoint")
    # T4 (duplicates): M * 2^{-7L/50} * (1321/537)^2 <= 1/1024
    lhs = Fr(M) * Fr(1321, 537) ** 2 * 1024
    ok(lhs <= 2 ** (7 * L // 50), "D: duplicates endpoint")
    # F_L capture (Lemma 7.1(3): clean distance <= 6):
    #   m * 2^{-7L/50} * (1321/537)^6 <= 1/64
    ok(Fr(M) * Fr(1321, 537) ** 6 * 64 <= 2 ** (7 * L // 50), "D: F_L capture endpoint")
    # T6/T5 (M2 and pruning misassignment):
    #   m h Ue^{L-d0} Ud^{d0-2} F2^2 <= 1/1000 (M2) resp. /(27L) (pruning)
    d0 = ceil_div(8 * L, 25) - 1
    ok(d0 == 127, "D: d0(400)=127")
    pma = Ue ** (L - d0) * Ud ** (d0 - 2) * F2 ** 2
    ok(Fr(M * H) * pma * 1000 <= 1, "D: M2 endpoint")
    ok(Fr(M * H) * pma * 1000 <= 27 * L, "D: pruning-mis endpoint")
    # T8a (common-coordinate plurality): 6 H L 2^{-196L/15} <= 1/1000
    ok((6 * H * L * 1000) ** 15 <= 2 ** (196 * L), "D: plurality endpoint")
    # T8c1 (any mean-1/60 letter > 1/10): 3 H L 2^{-5L/12} <= 1/1000
    ok((3 * H * L * 1000) ** 12 <= 2 ** (5 * L), "D: common-second endpoint")
    # T8c2 (differing coord, minority < 1/10): 4H 2^{-1681L/270} <= 1/1000
    # (Hoeffding: 2*J*(41/180)^2 with J>=60L gives exp(-1681L/270) <= 2^{-1681L/270})
    # (pre-repair context: alpha=1/3 is not available, R1)
    ok((4 * H * 1000) ** 270 <= 2 ** (1681 * L), "D: differing-minority endpoint")
    # audit R1 repair: alpha >= 1/5, gap 31/300, exponent 961/750 at
    # J >= 60L; the conservative gap 1/30 gives 2L/15 (also sufficient).
    ok(2 * 60 * Fr(1, 30) ** 2 == Fr(2, 15), "D: conservative repaired exponent 2/15")
    ok(Fr(2, 15) < Fr(961, 750), "D: 2/15 is the conservative choice")
    ok((4 * H * 1000) ** 15 <= 2 ** (2 * L), "D: repaired T8c2 endpoint (2L/15)")
    ok((4 * H * 1000) ** 750 <= 2 ** (961 * L), "D: repaired T8c2 endpoint (961/750)")
    ok(Fr(3, 2 * 400) + Fr(1, 25) < Fr(2, 15), "D: repaired T8c2 coefficient")
    # T8d (orientation): H exp(-(196/225)^2 * 30L) <= H 2^{-38416*30L/50625}
    coef = Fr(38416, 50625) * 30
    ok((H * 1000) ** coef.denominator <= 2 ** (coef.numerator * L),
       "D: orientation endpoint")
    # coefficient (monotonicity) checks: negative linear coefficient beats
    # the log-increment bound 3k/(2L) + (exponent of 2^{L/25} terms).
    ok(Fr(3 * 2, 2 * 400) + Fr(2, 25) < Fr(196, 15) - Fr(1, 25), "D: coeff plurality")
    ok(Fr(3 * 2, 2 * 400) + Fr(1, 25) < Fr(5, 12), "D: coeff common-second")
    ok(Fr(3 * 1, 2 * 400) + Fr(1, 25) < Fr(1681, 270), "D: coeff differing")
    ok(Fr(3 * 1, 2 * 400) + Fr(1, 25) < coef, "D: coeff orientation")
    # M2/pruning linear coefficient: log2 bits per L <=
    #   (17/25)(9/25) - (8/25)(3/2) + 2/25  =  -97/625  < 0
    ok(Fr(17, 25) * Fr(9, 25) - Fr(8, 25) * Fr(3, 2) + Fr(2, 25) == Fr(-97, 625),
       "D: M2 linear coefficient -97/625")
    ok(Fr(3 * 3, 2 * 400) < Fr(97, 625), "D: M2 log-increment < |coefficient|")
    # duplicates coefficient: -7/50 + 1/25 + 2log2-increment < 0
    ok(Fr(2 * 2, 2 * 400) + Fr(1, 25) < Fr(7, 50), "D: coeff duplicates")
    # J-union coefficient: -15/2 + 1/25 + log-increment < 0
    ok(Fr(1, 400) + Fr(1, 25) < Fr(15, 2), "D: coeff J-union")
    # R_j coefficient: -1/8 + 1/25 + 1/(400*2/3) < 0
    ok(Fr(3, 800) + Fr(1, 25) < Fr(1, 8), "D: coeff R_j")


# ----------------------------------------------------------------------
# Block E (FINITE EVIDENCE ONLY): Z4 two-close-start analogue at L=6.
# Exhaustive over all 4^6 words X; X' = X with first letter +1 mod 4.
# Checks: matched windows at distance exactly 1 for every X; some X has
# all unmatched window distances >= 2 and the only (L-1)-mer collision
# is the forced pair.  This is finite evidence for the mechanism only.
# ----------------------------------------------------------------------
def block_e():
    L = 6
    h = 2 * L

    def windows(S):
        return [tuple(S[(s + j) % h] for j in range(L)) for s in range(h)]

    def ham(u, v):
        return sum(1 for a, b in zip(u, v) if a != b)

    found = 0
    for tup in product(range(4), repeat=L):
        X = list(tup)
        Xp = X.copy()
        Xp[0] = (Xp[0] + 1) % 4
        S = X + Xp
        W = windows(S)
        for i in range(L):
            ok(ham(W[i], W[i + L]) == 1, "E: matched distance exactly 1")
        # (L-1)-mers
        mers = [tuple(S[(s + j) % h] for j in range(L - 1)) for s in range(h)]
        coll = [(s, t) for s in range(h) for t in range(s + 1, h) if mers[s] == mers[t]]
        mind = min(ham(W[s], W[t]) for s in range(h) for t in range(h)
                   if s != t and (t - s) % h != L)
        if coll == [(1, 1 + L)] and mind >= 2:
            found += 1
    ok(found > 0, "E: a good finite analogue exists")
    print(f"    (Block E: {found} of 4096 words are good at L=6; evidence only)")


# ----------------------------------------------------------------------
# Block F (FINITE ILLUSTRATION ONLY): F_L obstruction data at L=400 and a
# superset-rounding illustration.  F_L = A^{L-1} C G T A^{L-3} C.
# Letters encoded 0=A,1=C,2=G,3=T.
# ----------------------------------------------------------------------
def block_f():
    L = 400
    S = [0] * (L - 1) + [1, 2, 3] + [0] * (L - 3) + [1]
    ok(len(S) == 2 * L, "F: |F_L| = 2L")
    # non-A count of every length-L window <= 3 (prefix sums)
    ext = S + S[:L]
    pref = [0]
    for x in ext:
        pref.append(pref[-1] + (1 if x != 0 else 0))
    for s in range(2 * L):
        ok(pref[s + L] - pref[s] <= 3, "F: every F_L window has <=3 non-A letters")
    def win(s):
        return ext[s:s + L]
    def ham(u, v):
        return sum(1 for a, b in zip(u, v) if a != b)
    w0, w1, w2 = win(0), win(L - 1), win(L)
    ok(len({tuple(w0), tuple(w1), tuple(w2)}) == 3, "F: three distinct F_L windows")
    for u, v in [(w0, w1), (w0, w2), (w1, w2)]:
        ok(ham(u, v) <= 6, "F: pairwise distance <= 6")
    ok(Fr(8 * L // 25 - 1, 1) > 6, "F: tier threshold exceeds diameter 6")
    # superset rounding illustration (wspec Prop. 3.4 data):
    # S=AACA, L=2, h=4, m=(2,1,1) on (AA,AC,CA), gcd 1.  Spurious word
    # with thetahat = 1/(8*h*Bcap), Bcap=4, n=128: c_spur = 1/2.
    h_, Bcap, n = 4, 4, 128
    c = [Fr(n * 2, 4), Fr(n * 1, 4), Fr(n * 1, 4), Fr(1, 2)]  # last: spurious
    # at h'=4: c*h'/n = (2,1,1,1/64): rounds to (2,1,1,0)
    vals = [cc * h_ / n for cc in c]
    ok(vals == [2, 1, 1, Fr(1, 64)], "F: rounding illustration values")
    ok(abs(vals[3]) <= Fr(1, 8), "F: spurious rounds to 0")
    # rejection of h'=2: word AA has dist(2*2/4)=0 but AC: dist(2*1/4)=1/2 >= 1/(2Bcap)
    ok(Fr(1, 2) >= Fr(1, 2 * Bcap), "F: h'=2 rejected by distance test")


# ----------------------------------------------------------------------
# Block G: existence (XX' family) tail arithmetic.
# Separation union bound: 6 L^2 * 2^{-1849L/22500} <= 1/10 for L >= 400.
# Endpoint: exponent 1849*400/22500 >= 32 and 60*400^2 <= 2^32.
# Step: ((L+1)/L)^2 * 2^{-1849/22500} <= 1 for L >= 400, i.e.
# ((401/400)^{45000} <= 2^{1849}) at the worst case L=400.
# (L-1)-mer collision union: 4 L^2 4^{-(L-1)/6} <= 1/10 at L=400.
# ----------------------------------------------------------------------
def block_g():
    # pre-repair context: the shipped exponent 1849/22500 is twice the
    # derivable crude one (audit R2); these two checks are retained.
    ok(Fr(1849 * 400, 22500) >= 32, "G: exponent at L=400 >= 32")
    ok(60 * 400**2 <= 2**32, "G: separation endpoint")
    ok(401**45000 <= 2**1849 * 400**45000, "G: separation step (L=400 worst case)")
    # audit R2: with 3 colour classes and deviation 43L/300 per class the
    # derivable crude exponent is 2*(43/300)^2 = 1849/45000.  The corrected
    # endpoint 6L^2 exp(-1849L/45000) <= 1/10 and step still hold at L=400
    # with e >= 27/10 (exact integer forms).
    ok(2 * Fr(43, 300) ** 2 == Fr(1849, 45000), "G: corrected E3 exponent 1849/45000")
    ok(Fr(1849, 22500) == 2 * Fr(1849, 45000),
       "G: shipped exponent was twice the derivable one")
    ok(Fr(1849 * 400, 45000) < 32, "G: corrected exponent at L=400 is below 32")
    ok((60 * 400**2) ** 225 * 10**3698 <= 27**3698, "G: corrected E3 endpoint L=400")
    ok(401**90000 * 10**1849 <= 27**1849 * 400**90000, "G: corrected E3 step L=400")
    ok(4 * 400**2 * 10 <= 2**133, "G: (L-1)-mer collision endpoint")
    # step for collision bound: ((L+1)/L)^2 <= 4^{1/6} at L=400 via
    # ((401/400)^{12} <= 4) (raise to 6th power: (401/400)^2 <= 4^{1/6})
    ok(401**12 <= 4 * 400**12, "G: collision step")


# ----------------------------------------------------------------------
# Block H: membership logic (audit R4).  tau = 8L/25 - 1 has slope 8/25,
# above tier-B 29/100 and tier-C 13/50 (equal to tier A), below W_band
# 2/5.  A pair component forces dmin <= 2, below every threshold, so the
# paired part lies in R2_open.  The all-singleton part has dmin >= tau and
# lies in H_gamma3, not R2_open: R2_pair is not a subset of R2_open.
# ----------------------------------------------------------------------
def block_h():
    ok(Fr(8, 25) > Fr(29, 100), "H: tau slope > tier B slope")
    ok(Fr(8, 25) > Fr(13, 50), "H: tau slope > tier C slope")
    ok(Fr(8, 25) < Fr(2, 5), "H: tau slope < W_band slope")
    ok(8 * 1000 // 25 - 1 == 319 and 29 * 1000 // 100 - 1 == 289,
       "H: tau(1000)=319 > tier B(1000)=289")
    ok(8 * 4000 // 25 - 1 == 1279 and 13 * 4000 // 50 - 1 == 1039,
       "H: tau(4000)=1279 > tier C(4000)=1039")
    ok(8 * 400 // 25 - 1 == 127 and 2 < 127, "H: pair dmin=2 below tier A at 400")
    ok(2 * 400 // 5 - 1 == 159 and 2 < 159, "H: pair dmin=2 below W_band at 400")


def main():
    block_a()
    print("Block A (channel constants): OK")
    block_b()
    print("Block B (parameters): OK")
    Ue, Ud, F2 = block_c()
    print("Block C (three-point factors): OK")
    block_d(Ue, Ud, F2)
    print("Block D (budget endpoints/coefficients): OK")
    block_e()
    print("Block E (finite XX' analogue, evidence only): OK")
    block_f()
    print("Block F (finite F_L data + rounding illustration): OK")
    block_g()
    print("Block G (existence tails): OK")
    block_h()
    print("Block H (membership logic): OK")
    print(f"ALL BLOCKS PASS ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
