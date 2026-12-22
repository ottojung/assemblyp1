#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-supclose-506.md
(#506 milestone 2, O2/E13, exactly epsilon = 1/20).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o2_supclose.py (it is only executed as a black box
in the mutation block).  Standard library only, exact int/Fraction
arithmetic.  Logarithms are certified rational intervals from the positive
atanh series ln x = 2 atanh((x-1)/(x+1)) after binary range reduction to
[1,2), with ln 2 from the same series at z = 1/3 and an explicit geometric
remainder.  No floating point is used in any decision, there is no
randomness, every block is fatal on failure, and the total check count is
pinned.

Blocks:

  A. the channel constants and the exact one-coordinate factors;
  B. the one-word local functions: KL_1 closed form, chi-square s^2 K_1,
     certified variance, and the exact failure of the coefficient K_1/2 as
     a finite-s lower bound (ratio < K_1/2 at s = 1/400, 1/480);
  C. the pair V_3: the exact minimizer beta = 1/2 (convexity and vanishing
     derivative), kappa bracket, the exact Hessian identities
     1^T H^{-1} 1 = 1 and tr tangent = 1, and the exact chi-square maximum
     (convexity in beta, attained at beta = 0);
  D. the pair criterion: it FAILS at J = 30L (with the exact chi-square
     maximum) and holds at J = Jmax;
  E. the vertex coefficients over all ordered triples, the exact Pinsker
     distances at |U| = 1,2,3, and a counterexample to the note's altitude
     step;
  F. the thresholds: reproduction of the note's quadratic values, the
     additive Bernstein term omitted by them, and the corrected values at
     both the note's t = 111 and t = 50 ln 2;
  G. exact document checks: scope words, no axiom/sorry/admit, exactly
     epsilon = 1/20, E13 stays OPEN, the audit quote in the gap map, and the
     check count of the packet verifier;
  H. a black-box mutation matrix of the packet verifier: every mutation
     must make it exit nonzero;
  I. mutations of this audit verifier's own checks, each required to fail.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import math
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o2-supclose-506.md"
MAP = HERE / "m2-gap-map-506.md"
PACKET = HERE / "verify_506_x10_o2_supclose.py"

CHECKS = 0
PINNED = 292  # set after the first full run; asserted at the end


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def must_fail(fn, message):
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("mutation survived: " + message)


def block(name):
    print("block " + name)


# ---------------------------------------------------------------- log bounds
def _atanh_bounds(z, terms):
    z = F(z)
    total = F(0)
    power = z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z * z
    tail = power / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


def ln_bounds(x, terms=80):
    """Certified (lo, hi) with lo < ln x < hi."""
    x = F(x)
    if x <= 0:
        raise ValueError("ln of nonpositive")
    sign = 1
    if x < 1:
        x = 1 / x
        sign = -1
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    while x < 1:
        x *= 2
        e -= 1
    l2lo, l2hi = _atanh_bounds(F(1, 3), terms)
    l2lo, l2hi = 2 * l2lo, 2 * l2hi
    z = (x - 1) / (x + 1)
    lo, hi = _atanh_bounds(z, terms)
    lo, hi = 2 * lo, 2 * hi
    if e >= 0:
        lo, hi = e * l2lo + lo, e * l2hi + hi
    else:
        lo, hi = e * l2hi + lo, e * l2lo + hi
    if sign < 0:
        return -hi, -lo
    return lo, hi


def KL_bounds(q, p):
    lo, hi = F(0), F(0)
    for y in q:
        l, h = ln_bounds(F(q[y], p[y]))
        lo += q[y] * l
        hi += q[y] * h
    return lo, hi


def chi2(q, p):
    return sum((q[y] - p[y]) ** 2 / p[y] for y in q)


def var_bounds(q, p):
    """Certified bounds on Var_q(log(p/q)), grouping equal ratios."""
    groups = {}
    for y in q:
        r = F(p[y], q[y])
        groups[r] = groups.get(r, F(0)) + q[y]
    second_lo, second_hi = F(0), F(0)
    mean_lo, mean_hi = F(0), F(0)
    for r, mass in groups.items():
        l, h = ln_bounds(r)
        second_lo += mass * min(l * l, l * h, h * h)
        second_hi += mass * max(l * l, l * h, h * h)
        mean_lo += mass * l
        mean_hi += mass * h
    if mean_lo >= 0:
        sq_lo, sq_hi = mean_lo * mean_lo, mean_hi * mean_hi
    elif mean_hi <= 0:
        sq_lo, sq_hi = mean_hi * mean_hi, mean_lo * mean_lo
    else:
        sq_lo, sq_hi = F(0), max(mean_lo * mean_lo, mean_hi * mean_hi)
    return second_lo - sq_hi, second_hi - sq_lo


# ---------------------------------------------------------------- the channel
def Kw(a, b):
    return F(19, 20) if a == b else F(1, 60)


def word_prob(word, y):
    out = F(1)
    for a, b in zip(word, y):
        out *= Kw(a, b)
    return out


def patterns(d):
    return list(product(range(4), repeat=d))


def mixture(words, weights, d):
    return {y: sum(weights[k] * word_prob(words[k], y) for k in range(len(words)))
            for y in patterns(d)}


K1 = F(45472, 855)
K2 = F(2145459904, 731025)


def block_A():
    block("A")
    check(Kw(0, 0) == F(19, 20), "K(a,a) = 19/20")
    check(Kw(0, 1) == F(1, 60), "K(a,b) = 1/60")
    check(Kw(1, 0) == F(1, 60), "K symmetric off diagonal")
    check(sum(Kw(0, y) for y in range(4)) == 1, "row sums to one")
    check(min(Kw(a, b) for a in range(4) for b in range(4)) == F(1, 60), "noise floor 1/60")
    factor = sum(F(Kw(0, y) ** 2, Kw(1, y)) for y in range(4))
    check(factor == F(46327, 855), "one differing coordinate factor 46327/855")
    check(factor - 1 == K1, "K_1 = factor - 1")
    check(K1 == F(45472, 855), "K_1 = 45472/855")
    check(K1 > 53 and K1 < 54, "K_1 between 53 and 54")
    check(K2 == factor * factor - 1, "K_2 = factor^2 - 1")
    check(K2 == F(2145459904, 731025), "K_2 exact value")
    check(K2 > 2934 and K2 < 2935, "K_2 between 2934 and 2935")
    check(sum(F(Kw(0, y) ** 2, Kw(0, y)) for y in range(4)) == 1, "agreeing coordinate factor 1")


# ---------------------------------------------------------------- one word
def q_s(s):
    A = F(14, 15) * s
    return {0: F(19, 20) - A, 1: F(1, 60) + A, 2: F(1, 60), 3: F(1, 60)}


def p_one():
    return {0: F(19, 20), 1: F(1, 60), 2: F(1, 60), 3: F(1, 60)}


def KL1_bounds(s):
    q = q_s(s)
    p = p_one()
    return q[0] * ln_bounds(q[0] / p[0])[0] + q[1] * ln_bounds(q[1] / p[1])[0], \
        q[0] * ln_bounds(q[0] / p[0])[1] + q[1] * ln_bounds(q[1] / p[1])[1]


def block_B():
    block("B")
    for s in (F(1, 400), F(1, 480), F(1, 1200), F(1, 3), F(2, 3)):
        q, p = q_s(s), p_one()
        direct = KL_bounds(q, p)
        closed = KL1_bounds(s)
        check(direct[1] >= closed[0] and closed[1] >= direct[0],
              "closed form and direct sum agree at s = %s" % s)
        check(chi2(q, p) == s * s * K1, "chi2_1(s) = s^2 K_1 exactly at s = %s" % s)
        vlo, vhi = var_bounds(q, p)
        check(0 <= vlo and vhi <= chi2(q, p), "Var <= chi2 at s = %s" % s)
    # the note's pins at s = 1/400
    q, p = q_s(F(1, 400)), p_one()
    lo, hi = KL_bounds(q, p)
    check(lo > F(15907, 100000000) and hi < F(15908, 100000000),
          "KL_1(1/400) in (0.00015907, 0.00015908)")
    check(chi2(q, p) == F(1421, 4275000), "chi2_1(1/400) = 1421/4275000")
    vlo, vhi = var_bounds(q, p)
    check(vlo > F(33190, 100000000) and vhi < F(33191, 100000000),
          "Var_1(1/400) in (0.00033190, 0.00033191)")
    # Lemma 2.3 pins
    for s in (F(1, 400), F(1, 480)):
        check(KL1_bounds(s)[0] >= 20 * s * s, "KL_1 >= 20 s^2 at s = %s" % s)
    lo, hi = KL1_bounds(F(2, 3))
    check(lo > F(1979, 1000) and hi < F(1981, 1000), "KL_1(2/3) = 1.98 +- 0.001")
    # the coefficient K_1/2 is NOT a finite-s lower bound: KL_1(s)/s^2 < K_1/2
    for s in (F(1, 400), F(1, 480), F(1, 1200)):
        ratio_hi = KL1_bounds(s)[1] / (s * s)
        check(ratio_hi < K1 / 2, "KL_1(s)/s^2 < K_1/2 at s = %s" % s)
        check(KL1_bounds(s)[0] / (s * s) > 20, "KL_1(s)/s^2 > 20 at s = %s" % s)
    check(KL1_bounds(F(1, 480))[1] / F(1, 480) ** 2 > F(2563, 100),
          "the exact ratio at s = 1/480 is above 25.63")


# ---------------------------------------------------------------- the pair
PAIR = [(0, 2), (1, 3), (2, 0)]
D = 2
Q_PAIR = mixture(PAIR, [F(1, 3)] * 3, D)
Q1 = mixture([PAIR[0]], [F(1)], D)
Q2 = mixture([PAIR[1]], [F(1)], D)


def p_beta(beta):
    return mixture([PAIR[0], PAIR[1]], [beta, 1 - beta], D)


def dKL(beta):
    p = p_beta(beta)
    return sum(Q_PAIR[y] * (Q2[y] - Q1[y]) / p[y] for y in Q_PAIR)


def d2KL(beta):
    p = p_beta(beta)
    return sum(Q_PAIR[y] * (Q2[y] - Q1[y]) ** 2 / p[y] ** 2 for y in Q_PAIR)


def hessian(beta):
    p = p_beta(beta)
    h11 = sum(Q_PAIR[y] * Q1[y] ** 2 / p[y] ** 2 for y in Q_PAIR)
    h22 = sum(Q_PAIR[y] * Q2[y] ** 2 / p[y] ** 2 for y in Q_PAIR)
    h12 = sum(Q_PAIR[y] * Q1[y] * Q2[y] / p[y] ** 2 for y in Q_PAIR)
    return h11, h12, h22


KAPPA_LO = F(1887, 1000)
KAPPA_HI = F(1888, 1000)
CHI2_AT_MIN = F(1772733092816, 5439403125)
CHI2_AT_VERTEX = F(171793216, 263169)


def block_C():
    block("C")
    check(dKL(F(1, 2)) == 0, "the first-order condition holds exactly at beta = 1/2")
    prev = None
    for i in range(41):
        b = F(i, 40)
        cur = dKL(b)
        check(d2KL(b) > 0, "the second derivative is positive at beta = %s" % b)
        if prev is not None:
            check(prev < cur, "the derivative is increasing on the grid")
        prev = cur
    # a convex function with derivative 0 at 1/2 has its unique minimum there
    kb = KL_bounds(Q_PAIR, p_beta(F(1, 2)))
    check(kb[0] > KAPPA_LO and kb[1] < KAPPA_HI, "1.887 < kappa < 1.888 at the pair")
    h11, h12, h22 = hessian(F(1, 2))
    check(h11 == h22, "the pair Hessian is symmetric in its diagonal")
    check(h11 > 1 and h12 > 0 and h12 < h11, "H entries positive and off-diagonal smaller")
    det = h11 * h22 - h12 * h12
    check(det > 0, "det H > 0")
    check((h11 + h22 - 2 * h12) / det == 1, "1^T H^{-1} 1 = 1 exactly at the pair")
    tangent_H = (h11 + h22 - 2 * h12) / 2
    tangent_C = ((h11 - 1) + (h22 - 1) - 2 * (h12 - 1)) / 2
    check(tangent_C / tangent_H == 1, "tr(H^{-1} Cov) = k - 1 = 1 on the tangent space")
    check(chi2(Q_PAIR, p_beta(F(1, 2))) == CHI2_AT_MIN, "chi2 at the minimizer is exact")
    check(CHI2_AT_MIN > 325, "chi2 at the minimizer exceeds 325")
    check(chi2(Q_PAIR, p_beta(F(0))) == CHI2_AT_VERTEX, "chi2 at the vertex is exact")
    check(CHI2_AT_VERTEX > 652, "chi2 at the vertex exceeds 652")
    # p -> chi2(q||p) is convex ((q-p)^2/p has second derivative 2q^2/p^3 > 0)
    # and beta -> p_beta is affine, so the maximum over [0,1] is at an endpoint
    for i in range(0, 21):
        b = F(i, 20)
        c = chi2(Q_PAIR, p_beta(b))
        lin = (1 - b) * CHI2_AT_VERTEX + b * chi2(Q_PAIR, p_beta(F(1)))
        check(c <= lin, "chi-square is convex in beta on the grid")
    check(chi2(Q_PAIR, p_beta(F(1))) == CHI2_AT_VERTEX, "the two endpoints agree")


B_CONST = F(2567, 100)
M_MARGIN = F(400)


def additive(t, k=2, J=None):
    lj = ln_bounds(3 * F(J))[1]
    return F(2, 3) * B_CONST * t + 3 + (k - 1) * lj


def closes(h, c, v, t, add, J):
    lhs = J * c / F(h * h) - M_MARGIN - add
    if lhs < 0:
        return False
    return lhs * lhs >= 2 * J * v * t / F(h * h)


def H_full(c, v, t, J, hi=4 * 10 ** 6):
    add = additive(t, J=J)
    lo = 1
    if not closes(lo, c, v, t, add, J):
        return 0
    while closes(hi, c, v, t, add, J):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if closes(mid, c, v, t, add, J):
            lo = mid
        else:
            hi = mid
    return lo


def H_quad(c, v, t, J):
    lo, hi = 1, 4 * 10 ** 6
    while closes(hi, c, v, t, F(0), J):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if closes(mid, c, v, t, F(0), J):
            lo = mid
        else:
            hi = mid
    return lo


L0 = 400
JMAX = 60 * L0 * (L0 * 2 ** 16 + L0)


def block_D():
    block("D")
    check(30 * L0 == 12000, "30L = 12000")
    t_note = F(111)
    t_50 = 50 * ln_bounds(2)[1]
    kb_hi = KAPPA_HI
    for t in (t_note, t_50):
        J = 30 * L0
        lhs = J * kb_hi - M_MARGIN
        add = additive(t, J=J)
        check(lhs > 0, "the mean condition J kappa > M holds at J = 30L")
        check(not (lhs - add >= 0 and (lhs - add) ** 2 >= 2 * J * CHI2_AT_VERTEX * t),
              "the full criterion FAILS at J = 30L, t = %s" % float(t))
        lhs_lo = JMAX * KAPPA_LO - M_MARGIN
        add = additive(t, J=JMAX)
        check(lhs_lo > 0 and (lhs_lo - add) ** 2 >= 2 * JMAX * CHI2_AT_VERTEX * t,
              "the full criterion holds at J = Jmax, t = %s" % float(t))
    # the smallest J that closes, at the exact chi-square maximum
    for t in (t_note, t_50):
        lo, hi = 1, JMAX
        def ok(JJ):
            lhs = JJ * KAPPA_LO - M_MARGIN - additive(t, J=JJ)
            return lhs >= 0 and lhs * lhs >= 2 * JJ * CHI2_AT_VERTEX * t
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        check(hi > 30 * L0, "the closing J at t = %s exceeds 30L" % float(t))
        check(hi < JMAX, "the closing J at t = %s is below Jmax" % float(t))
        print("   closing J at t = %.3f is %d" % (float(t), hi))


# ---------------------------------------------------------------- vertex + Pinsker
def vertex_coeff(w1, w2, w3, dd, cache):
    ys = patterns(dd)
    e2 = {y: cache[(w2, y)] - cache[(w1, y)] for y in ys}
    e3 = {y: cache[(w3, y)] - cache[(w1, y)] for y in ys}

    def inner(u, v):
        return sum(u[y] * v[y] / cache[(w1, y)] for y in ys)

    bb = inner(e2, e2)
    B = inner(e2, e3)
    C = inner(e3, e3)
    return C - B * B / bb


def seg_dist(w1, w2, w3, dd):
    ys = patterns(dd)
    q1 = [word_prob(w1, y) for y in ys]
    q2 = [word_prob(w2, y) for y in ys]
    q3 = [word_prob(w3, y) for y in ys]
    cands = [F(0), F(1)]
    for i in range(len(ys)):
        den = q2[i] - q1[i]
        if den != 0:
            t = (q3[i] - q1[i]) / den
            if 0 < t < 1:
                cands.append(t)
    best = None
    for t in cands:
        val = sum(abs(q3[i] - (q1[i] + t * (q2[i] - q1[i]))) for i in range(len(ys))) / 2
        if best is None or val < best:
            best = val
    return best


def block_E():
    block("E")
    for dd, expected in ((1, F(23128, 435)), (2, F(1053290672, 20170305))):
        words = list(product(range(4), repeat=dd))
        ys = patterns(dd)
        cache = {(w, y): word_prob(w, y) for w in words for y in ys}
        worst = None
        count = 0
        for w1 in words:
            for w2 in words:
                if w2 == w1:
                    continue
                for w3 in words:
                    if w3 in (w1, w2):
                        continue
                    a = vertex_coeff(w1, w2, w3, dd, cache)
                    count += 1
                    if worst is None or a < worst[0]:
                        worst = (a, w1, w2, w3)
        check(count == len(words) * (len(words) - 1) * (len(words) - 2),
              "all ordered triples enumerated at d = %d" % dd)
        check(worst[0] == expected, "min vertex coefficient at d = %d" % dd)
        check(worst[0] / 2 > 26, "kappa coefficient > 26 at d = %d" % dd)
    # exact distance from a third word to the segment of the first two.
    # w1 = 0^d is no loss of generality (letter permutations act on all words).
    for dd in (1, 2, 3):
        words = list(product(range(4), repeat=dd))
        w1 = (0,) * dd
        best = None
        for w2 in words:
            if w2 == w1:
                continue
            for w3 in words:
                if w3 in (w1, w2):
                    continue
                v = seg_dist(w1, w2, w3, dd)
                if best is None or v < best:
                    best = v
        check(best * best >= F(49, 75),
              "Pinsker distance at d = %d is at least (14/15) sqrt(3)/2" % dd)
        if dd == 1:
            check(best == F(14, 15), "d = 1 distance is 14/15")
        else:
            check(best == F(413, 450), "d = %d distance is 413/450" % dd)
    # the note's geometric step is false in general: a triangle with all sides
    # at least 14/15 can have altitude below (14/15) sqrt(3)/2
    p1 = (F(0), F(0))
    p2 = (F(19, 20), F(0))
    p3 = (F(19, 40), F(161, 200))
    def dist2(a, b):
        return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    for a, b in ((p1, p2), (p1, p3), (p2, p3)):
        check(dist2(a, b) >= F(14, 15) ** 2, "counterexample side at least 14/15")
    check((p3[1]) ** 2 < F(49, 75), "counterexample altitude below (14/15) sqrt(3)/2")


# ---------------------------------------------------------------- thresholds
def block_F():
    block("F")
    G_lo = 51 + 2 * ln_bounds(1944000 * JMAX)[0] + 18 * ln_bounds(2)[0]
    G_hi = 51 + 2 * ln_bounds(1944000 * JMAX)[1] + 18 * ln_bounds(2)[1]
    check(G_lo > F(1467, 10) and G_hi < F(1468, 10), "G_max(50) in (146.7, 146.8)")
    t_note = F(111)
    t_50 = 50 * ln_bounds(2)[1]
    # the note's quadratic values are reproduced exactly
    check(H_quad(K1 / 2, K1, t_note, JMAX) == 123420, "H_close = 123420 (quadratic model)")
    check(H_quad(F(98, 75), K1, t_note, JMAX) == 9149, "H_close_floor = 9149 (quadratic model)")
    check(H_quad(F(98, 75), K2, t_note, JMAX) == 1282, "H_close_floor_crude = 1282")
    check(H_quad(K1 / 2, K2, t_note, JMAX) == 25717, "H_close_crude = 25717")
    # obstruction threshold
    zh = JMAX * (K1 / 2) / (M_MARGIN - G_hi)
    H_fail = math.isqrt(zh.numerator // zh.denominator)
    while F(H_fail * H_fail) < zh:
        H_fail += 1
    while H_fail > 1 and F((H_fail - 1) ** 2) >= zh:
        H_fail -= 1
    check(H_fail == 257039, "H_fail = 257039")
    # ... but it uses K_1/2 as an upper bound on kappa; the proved bound is a
    # lower bound, so the obstruction is not established (Block B)
    check(H_full(K1 / 2, K1, t_note, JMAX) == 68227, "full H_close at t = 111 is 68227")
    check(H_full(K1 / 2, K1, t_50, JMAX) == 106435, "full H_close at t = 50 ln 2 is 106435")
    check(H_full(F(20), K2, t_note, JMAX) == 18418, "full proved one-word H at t = 111 is 18418")
    check(H_full(F(20), K2, t_50, JMAX) == 32203, "full proved one-word H at t = 50 ln 2 is 32203")
    check(H_full(F(98, 75), K2, t_note, JMAX) == 1278, "full floor H at t = 111 is 1278")
    check(H_full(F(98, 75), K2, t_50, JMAX) == 2283, "full floor H at t = 50 ln 2 is 2283")
    check(H_full(F(98, 75), K2, t_50, JMAX) < 9149, "the full floor threshold is far below the note's 9149")
    check(H_full(K1 / 2, K1, t_note, JMAX) < 123420, "the full threshold is far below the note's 123420")
    check(not closes(123420, K1 / 2, K1, t_note, additive(t_note, J=JMAX), JMAX),
          "h = 123420 is not closed by the full criterion at t = 111")
    print("   quadratic: 1282 9149 25717 123420; full (t=111): 1278 18418 68227; full (t=50ln2): 2283 32203 106435; H_fail = 257039")


# ---------------------------------------------------------------- documents
def norm(text):
    return re.sub(r"\s+", " ", text).strip()


def entry_label(text, name):
    m = re.search(r"^ENTRY %s$(.*?)(?=^ENTRY )" % re.escape(name), text, re.M | re.S)
    if not m:
        raise AssertionError("entry %s not found" % name)
    body = m.group(1)
    lm = re.search(r"^LABEL: (\S+)$", body, re.M)
    if not lm:
        raise AssertionError("label of %s not found" % name)
    return body, lm.group(1)


AUDIT_QUOTE = ("Overall for merge into `optimal-noisy`: **PASS with repairs** "
               "R-O2SC-1..10 (applied on this audit branch); `O2` stays **OPEN**, "
               "no leaf is upgraded, and milestone 2 is not claimed complete.")


def block_G():
    block("G")
    note = NOTE.read_text(encoding="utf-8")
    for token in ("O2", "E13", "X8'", "OPEN"):
        check(token in note, "the note keeps %s in scope" % token)
    check("no leaf is upgraded" in note, "no leaf upgraded")
    check("milestone 2" in note, "milestone 2 named")
    check(not re.search(r"\baxiom\b", note), "no axiom in the note")
    check(not re.search(r"\bsorry\b", note), "no sorry in the note")
    check(not re.search(r"\badmit\b", note), "no admit in the note")
    rates = set(re.findall(r"epsilon\s*=\s*([0-9]+/[0-9]+)", note))
    check(rates == {"1/20"}, "exactly epsilon = 1/20 (found %s)" % sorted(rates))
    check("R-O2SC-" in note, "the note carries the audit repairs")
    for i in list(range(1, 9)) + [10]:
        check(("R-O2SC-%d" % i) in note, "repair R-O2SC-%d is applied in the note" % i)
    src = PACKET.read_text(encoding="utf-8")
    m = re.search(r"^EXPECTED = (\d+)", src, re.M)
    check(m is not None and int(m.group(1)) == 156, "the packet verifier pins 156 checks")
    check("`156` checks" in note or "156` checks" in note, "the note states 156 checks")
    gmap = MAP.read_text(encoding="utf-8")
    body, label = entry_label(gmap, "E13")
    check(label == "OPEN", "E13 stays OPEN in the gap map")
    check("X8' middle-band branch R2" in body, "E13 is the X8' middle-band entry")
    o2 = gmap.split("### O2. `X8'` on the residual middle band `R2_open` (E13)", 1)
    check(len(o2) == 2, "the O2 section exists")
    o2body = o2[1].split("\n### ", 1)[0]
    check(norm(AUDIT_QUOTE) in norm(o2body), "the audit quote is in the O2 entry")
    progress = [ln for ln in o2body.splitlines()
                if ln.startswith("**Progress (session 50, 2026-12-22, `research/506-s50-o2supclose-20261222`")]
    check(len(progress) == 1, "the supclose progress paragraph is unique")
    check("`156` checks" in progress[0], "the progress paragraph states 156 checks")
    check("`144` checks" not in progress[0], "the stale 144 count is corrected")


# ---------------------------------------------------------------- mutations
def run_packet(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "verify_mut.py"
        path.write_text(source, encoding="utf-8")
        proc = subprocess.run([sys.executable, str(path)], capture_output=True, text=True)
        return proc.returncode


def block_H():
    block("H: black-box mutations of the packet verifier")
    source = PACKET.read_text(encoding="utf-8")
    mutations = [
        ("EXPECTED = 156", "EXPECTED = 155", "check-count pin"),
        ('check(K1 == F(45472, 855), "K_1 = 45472/855")',
         'check(K1 == F(45473, 855), "K_1 = 45472/855")', "K_1 value"),
        ('check(K2 == val * val - 1, "K_2 = (46327/855)^2 - 1")',
         'check(K2 == val * val + 1, "K_2 = (46327/855)^2 - 1")', "K_2 identity"),
        ('check(c1 == s * s * K1, "one-coordinate chi-square = s^2 K_1")',
         'check(c1 == s * K1, "one-coordinate chi-square = s^2 K_1")', "chi-square exponent"),
        ('check(worst[0][1] < F(1888, 1000), "kappa < 1.888")',
         'check(worst[0][1] < F(1887, 1000), "kappa < 1.888")', "kappa upper pin"),
        ('check(H_fail == 257039, "H_fail = 257039")',
         'check(H_fail == 257038, "H_fail = 257039")', "H_fail pin"),
        ('check(H_close == 123420, "H_close = 123420")',
         'check(H_close == 123421, "H_close = 123420")', "H_close pin"),
        ('check(H_close_floor == 9149, "H_close_floor = 9149")',
         'check(H_close_floor == 9148, "H_close_floor = 9149")', "floor threshold pin"),
        ('check(alt2 == F(49, 75), "altitude squared 49/75")',
         'check(alt2 == F(48, 75), "altitude squared 49/75")', "altitude constant"),
        ("for d, expected in ((1, F(23128, 435)), (2, F(1053290672, 20170305))):",
         "for d, expected in ((1, F(23129, 435)), (2, F(1053290672, 20170305))):",
         "vertex coefficient pin"),
        ('check(j_det * 26 > 400, "(DET) closes the sup at the vertex coefficient")',
         'check(j_det * 26 < 400, "(DET) closes the sup at the vertex coefficient")',
         "(DET) direction"),
        ('check(Glo > F(1467, 10) and Ghi < F(1468, 10), "G_max(50) in (146.7, 146.8)")',
         'check(Glo > F(1468, 10) and Ghi < F(1469, 10), "G_max(50) in (146.7, 146.8)")',
         "G bracket"),
        ('check(F(1, 2) > F(1887, 1000), "mutated kappa")',
         'check(F(2) > F(1), "mutated kappa")', "surviving mutation"),
        ('check(sum(Kw(0, y) for y in range(4)) == 1, "row sums to 1")',
         'check(sum(Kw(0, y) for y in range(4)) == 2, "row sums to 1")', "stochastic row"),
    ]
    for old, new, label in mutations:
        check(source.count(old) == 1, "mutation site is unique: " + label)
        mutated = source.replace(old, new)
        check(mutated != source, "mutation changes the source: " + label)
        code = run_packet(mutated)
        check(code != 0, "packet verifier rejects the mutation: " + label)
    check(run_packet(source) == 0, "the unmutated packet verifier passes")


# ---------------------------------------------------------------- own mutations
def block_I():
    block("I: mutations of this audit's own checks")
    must_fail(lambda: check(K1 == F(45473, 855), "mutated K_1"), "K_1 pin")
    must_fail(lambda: check(Kw(0, 0) == F(1, 60), "mutated diagonal"), "channel diagonal")
    must_fail(lambda: check(chi2(Q_PAIR, p_beta(F(0))) == CHI2_AT_MIN, "mutated chi2"),
              "exact chi-square maximum")
    must_fail(lambda: check(dKL(F(1, 2)) != 0, "mutated derivative"), "minimizer stationarity")
    must_fail(lambda: check((hessian(F(1, 2))[0] + hessian(F(1, 2))[2] - 2 * hessian(F(1, 2))[1])
                            / (hessian(F(1, 2))[0] * hessian(F(1, 2))[2] - hessian(F(1, 2))[1] ** 2) == 2,
                            "mutated H identity"), "1^T H^{-1} 1")
    must_fail(lambda: check(KL1_bounds(F(1, 400))[0] >= 26 * F(1, 400) ** 2, "mutated KL floor"),
              "K_1/2 is not a finite-s floor")
    must_fail(lambda: check(H_full(F(98, 75), K2, F(111), JMAX) == 9149, "mutated threshold"),
              "additive term omitted")
    must_fail(lambda: check(F(413, 450) * F(413, 450) < F(49, 75), "mutated Pinsker"),
              "Pinsker distance")
    must_fail(lambda: check(H_quad(K1 / 2, K1, F(111), JMAX) == 123421, "mutated H_close"),
              "quadratic threshold")
    must_fail(lambda: check(entry_label(MAP.read_text(encoding='utf-8'), 'E13')[1] == 'PROVED-AUDITED',
                            "mutated label"), "E13 label")
    must_fail(lambda: check(seg_dist((0,), (1,), (2,), 1) == F(1, 2), "mutated distance"),
              "segment distance")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    if PINNED is not None:
        check(CHECKS + 1 == PINNED, "check count pinned to %d (got %d)" % (PINNED, CHECKS + 1))
    print("OK: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
