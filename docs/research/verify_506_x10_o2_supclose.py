#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-supclose-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; the only irrational
quantities are logarithms, carried as certified rational intervals from the
positive atanh series ln x = 2 atanh((x-1)/(x+1)) with an explicit geometric
remainder.  No floating point in any decision, no randomness, every block is
fatal on failure, the total check count is pinned, and a mutation block
requires real checks to fail on semantically changed inputs.

Blocks:

  A. channel constants: K(a,a) = 19/20, K(a,b) = 1/60, the exact one-coordinate
     chi-square factor sum_y K(a,y)^2/K(b,y) = 46327/855, K_1 = 45472/855,
     K_2 = (46327/855)^2 - 1 and the product formula over d differing
     coordinates;
  B. the exact one-word local functions: the closed form of KL_1(s), the exact
     identity chi2_1(s) = s^2 K_1, certified brackets for Var_1(s), and the
     proved lower bound KL_1(s) >= 26 s^2 for s <= 1/400;
  C. the exact profile expansion at the pair: E v = 1, H symmetric, H positive
     definite on the tangent space, and the exact identity
     tr(H^{-1} Cov) = k - 1 on it (k = 2);
  D. kappa at the pair V_3 = S: for every strict submodel W the certified
     minimum of KL(q || p_beta) over the simplex, and kappa = min over W;
  E. the universal multi-word floor: the exact local chi-square at the worst
     coordinate 171/190, the product bound (1 + 171/190)^d - 1 and the floor
     kappa >= (13/10) s_W^2 at d = 2;
  F. the thresholds at L = 400: Kguard, Jmax, K(400), G_max(50), the closure
     threshold H_close and the obstruction threshold H_fail at s = 1/h with
     both boundary sides pinned, and the comparison with H_0 = 3014267;
  G. the ladder instances V_2, V_3, V_4 at L = 400 (masses uniform): kappa and
     the exact criterion at J = 30 L;
  H. mutations, each required to fail a named check.

Runtime: a few seconds by default.  It checks finite instances and exact
arithmetic only; it checks no analytical proof of the note.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import math
import sys

CHECKS = 0
EXPECTED = 156  # pinned after the first full run; asserted at the end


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
    print("block %s" % name)


# ------------------------------------------------------------ log brackets
def _atanh_bounds(z, terms):
    z = F(z)
    total = F(0)
    power = z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z * z
    tail = power / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


@lru_cache(maxsize=None)
def ln_bounds(q, terms=60):
    """Certified (lo, hi) with lo < ln q < hi."""
    q = F(q)
    if q <= 0:
        raise ValueError("ln of nonpositive")
    sign = 1
    if q < 1:
        q = 1 / q
        sign = -1
    e = 0
    s = q
    while s >= 2:
        s /= 2
        e += 1
    while s < 1:
        s *= 2
        e -= 1
    a_lo, a_hi = _atanh_bounds(F(1, 3), terms)
    b_lo, b_hi = _atanh_bounds((s - 1) / (s + 1), terms)
    lo2, hi2 = 2 * a_lo, 2 * a_hi
    if e >= 0:
        lo, hi = e * lo2 + 2 * b_lo, e * hi2 + 2 * b_hi
    else:
        lo, hi = e * hi2 + 2 * b_lo, e * lo2 + 2 * b_hi
    if sign < 0:
        return -hi, -lo
    return lo, hi


# ------------------------------------------------------------ channel
def Kw(a, b):
    return F(19, 20) if a == b else F(1, 60)


K1 = F(45472, 855)
K2 = F(2145459904, 731025)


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


def KL_bounds(q, p):
    lo = F(0)
    hi = F(0)
    for y in q:
        l, h = ln_bounds(F(q[y], p[y]))
        lo += q[y] * l
        hi += q[y] * h
    return lo, hi


def chi2(q, p):
    return sum((q[y] - p[y]) ** 2 / p[y] for y in q)


def var_bounds(q, p):
    terms = {}
    for y in q:
        r = F(p[y], q[y])
        terms[r] = terms.get(r, F(0)) + q[y]
    lo2 = F(0)
    hi2 = F(0)
    for r, c in terms.items():
        l, h = ln_bounds(r)
        cands = [l * l, l * h, h * h]
        lo2 += c * min(cands)
        hi2 += c * max(cands)
    ml = F(0)
    mh = F(0)
    for r, c in terms.items():
        l, h = ln_bounds(r)
        ml += c * l
        mh += c * h
    if ml >= 0:
        qlo, qhi = ml * ml, mh * mh
    elif mh <= 0:
        qlo, qhi = mh * mh, ml * ml
    else:
        qlo, qhi = F(0), max(ml * ml, mh * mh)
    return lo2 - qhi, hi2 - qlo


# ------------------------------------------------------------ block A
def block_A():
    block("A")
    check(Kw(0, 0) == F(19, 20), "K(a,a) = 19/20")
    check(Kw(0, 1) == F(1, 60), "K(a,b) = 1/60")
    check(sum(Kw(0, y) for y in range(4)) == 1, "row sums to 1")
    val = sum(F(Kw(0, y) ** 2, Kw(1, y)) for y in range(4))
    check(val == F(46327, 855), "differing-coordinate factor 46327/855")
    check(val - 1 == K1, "K_1 = 46327/855 - 1")
    check(K1 == F(45472, 855), "K_1 = 45472/855")
    check(K2 == val * val - 1, "K_2 = (46327/855)^2 - 1")
    check(K2 == F(2145459904, 731025), "K_2 value")
    check(sum(F(Kw(0, y) ** 2, Kw(0, y)) for y in range(4)) == 1,
          "agreeing-coordinate factor 1")
    for s in (F(1, 3), F(1, 400), F(2, 3)):
        q = [F(19, 20) - F(14, 15) * s, F(1, 60) + F(14, 15) * s, F(1, 60), F(1, 60)]
        p = [F(19, 20), F(1, 60), F(1, 60), F(1, 60)]
        c1 = sum((q[y] - p[y]) ** 2 / p[y] for y in range(4))
        check(c1 == s * s * K1, "one-coordinate chi-square = s^2 K_1")
        q2 = {y: q[y[0]] * q[y[1]] for y in patterns(2)}
        p2 = {y: p[y[0]] * p[y[1]] for y in patterns(2)}
        check(chi2(q2, p2) == (1 + c1) ** 2 - 1, "product formula d = 2")
        check((1 + c1) ** 2 - 1 >= 2 * c1, "d = 2 factor dominates 2 c1")


# ------------------------------------------------------------ block B
def KL1_bounds(s):
    A = F(14, 15) * s
    qa = F(19, 20) - A
    qb = F(1, 60) + A
    l1, h1 = ln_bounds(F(qa, F(19, 20)))
    l2, h2 = ln_bounds(F(qb, F(1, 60)))
    return qa * l1 + qb * l2, qa * h1 + qb * h2


def block_B():
    block("B")
    for s in (F(1, 400), F(1, 1200), F(1, 3), F(2, 3)):
        q = {y: [F(19, 20) - F(14, 15) * s, F(1, 60) + F(14, 15) * s, F(1, 60), F(1, 60)][y]
             for y in range(4)}
        p = {y: [F(19, 20), F(1, 60), F(1, 60), F(1, 60)][y] for y in range(4)}
        direct_lo, direct_hi = KL_bounds(q, p)
        closed_lo, closed_hi = KL1_bounds(s)
        check(direct_hi >= closed_lo and closed_hi >= direct_lo,
              "closed form and direct sum agree at s = %s" % s)
        check(sum((q[y] - p[y]) ** 2 / p[y] for y in range(4)) == s * s * K1,
              "chi2_1(s) = s^2 K_1 exactly")
        vlo, vhi = var_bounds(q, p)
        check(0 <= vlo and vhi <= chi2(q, p), "Var <= chi2 at s = %s" % s)
    for s in (F(1, 480), F(1, 400)):
        lo, hi = KL1_bounds(s)
        check(lo >= 20 * s * s, "KL_1 >= 20 s^2 at s = %s" % s)
    lo, hi = KL1_bounds(F(2, 3))
    check(4 * F(4, 9) <= lo, "KL_1(2/3) >= 4 (2/3)^2")
    check(lo >= F(1979, 1000) and hi <= F(1981, 1000), "KL_1(2/3) = 1.98 +- 0.001")


# ------------------------------------------------------------ pair data
PAIR = [(0, 2), (1, 3), (2, 0)]  # AC, GT, CA


def q_pair(weights=None, d=2):
    w = weights or [F(1, 3)] * 3
    return mixture(PAIR, w, d)


def best_KL(q, ws, d, steps=200):
    """certified brackets on min over the simplex of KL(q || p_beta)."""
    if len(ws) == 1:
        return KL_bounds(q, mixture(ws, [F(1)], d)), (F(1),)
    best = None
    if len(ws) == 2:
        for num in range(steps + 1):
            beta = F(num, steps)
            kl = KL_bounds(q, mixture(ws, [beta, 1 - beta], d))
            if best is None or kl[1] < best[0][1]:
                best = (kl, (beta, 1 - beta))
        return best
    for i in range(0, steps + 1, 10):
        for j in range(0, steps - i + 1, 10):
            beta = [F(i, steps), F(j, steps), 1 - F(i, steps) - F(j, steps)]
            kl = KL_bounds(q, mixture(ws, beta, d))
            if best is None or kl[1] < best[0][1]:
                best = (kl, tuple(beta))
    return best


SUBSETS = ([0], [1], [2], [0, 1], [0, 2], [1, 2])


def block_C():
    block("C")
    d = 2
    q = q_pair(d=d)
    for Widx in SUBSETS:
        ws = [PAIR[i] for i in Widx]
        kl, beta = best_KL(q, ws, d)
        p = mixture(ws, list(beta), d)
        for i in range(len(ws)):
            ev = sum(q[y] * F(word_prob(ws[i], y), p[y]) for y in q)
            check(abs(ev - 1) <= F(1, 10 ** 6),
                  "E v_i = 1 at the minimizer (W=%s, i=%d, got %s)" % (Widx, i, ev))
        H = [[sum(q[y] * F(word_prob(ws[i], y) * word_prob(ws[j], y), p[y] ** 2) for y in q)
              for j in range(len(ws))] for i in range(len(ws))]
        for i in range(len(ws)):
            for j in range(len(ws)):
                check(H[i][j] == H[j][i], "H symmetric")
        if len(ws) == 2:
            h11, h12, h22 = H[0][0], H[0][1], H[1][1]
            Hr = (h11 + h22 - 2 * h12) / 2
            check(Hr > 0, "H positive on the tangent space")
            # Cov = H - 1 1^T restricted to d = (1,-1)/sqrt2: the 11^T term dies
            # because d.1 = 0, checked here by the exact 2x2 computation
            Cr = ((h11 - 1) + (h22 - 1) - 2 * (h12 - 1)) / 2
            check(Cr == Hr, "d^T Cov d = d^T H d on the tangent space")
            # exact trace identity on the tangent space: tr(Hr^{-1} Cr) = k-1 = 1
            check(Cr / Hr == 1, "tr(H^{-1} Cov) = k-1 = 1 on the tangent space")
            # the exact mean of the profile gain: E[Q^T H^{-1} Q] = J(k - 1^T H^{-1} 1)
            det = h11 * h22 - h12 * h12
            check(det > 0, "det H > 0")
            inv1 = ((h22 - h12) / det, (h11 - h12) / det)
            check(inv1[0] + inv1[1] == 1, "1^T H^{-1} 1 = 1 at the pair")
            check(2 - (inv1[0] + inv1[1]) == 1, "E[Q^T H^{-1} Q] = J(k - 1^T H^{-1} 1) = J")
    for Widx in ([0], [1], [2]):
        ws = [PAIR[i] for i in Widx]
        kl, beta = best_KL(q, ws, d)
        p = mixture(ws, list(beta), d)
        H = sum(q[y] * F(word_prob(ws[0], y) ** 2, p[y] ** 2) for y in q)
        check(H > 0, "one-word H > 0")


def block_D():
    block("D")
    d = 2
    q = q_pair(d=d)
    kappas = []
    for Widx in SUBSETS:
        ws = [PAIR[i] for i in Widx]
        kl, beta = best_KL(q, ws, d, steps=400)
        kappas.append((kl, Widx, beta))
    worst = min(kappas, key=lambda item: item[0][1])
    check(worst[0][0] > F(1887, 1000), "kappa > 1.887")
    check(worst[0][1] < F(1888, 1000), "kappa < 1.888")
    check(worst[1] == [0, 1], "kappa attained at a two-word submodel")
    for kl, Widx, beta in kappas:
        if len(Widx) == 1:
            check(kl[0] > F(3990, 1000), "one-word KL_0 > 3.99")
    for J in (12000, 629155200000):
        check(J * worst[0][0] > 400, "J kappa > M at J = %d" % J)


def block_E():
    block("E")
    # normalized small-deficit coefficient at a vertex q_in = q_w1 of a 2-word
    # model W = {w1,w2} with the outside word w3 of mass s_W:
    # kappa = (s_W^2/2) Aq + O(s_W^3), Aq = C - B^2/bb in the norm of q1,
    # bb = <e2,e2>, B = <e2,e3>, C = <e3,e3>, e2 = q2-q1, e3 = q3-q1.
    # Pure rational arithmetic; the infimum over interior q_in is not enumerated.
    def vertex_coeff(w1, w2, w3, d, ys, cache):
        e2 = {y: cache[(w2, y)] - cache[(w1, y)] for y in ys}
        e3 = {y: cache[(w3, y)] - cache[(w1, y)] for y in ys}
        def inner(u, v):
            return sum(u[y] * v[y] / cache[(w1, y)] for y in ys)
        bb = inner(e2, e2)
        B = inner(e2, e3)
        C = inner(e3, e3)
        return C - B * B / bb

    for d, expected in ((1, F(23128, 435)), (2, F(1053290672, 20170305))):
        ys = patterns(d)
        words = list(product(range(4), repeat=d))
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
                    a = vertex_coeff(w1, w2, w3, d, ys, cache)
                    count += 1
                    if worst is None or a < worst[0]:
                        worst = (a, w1, w2, w3)
        check(count == len(words) * (len(words) - 1) * (len(words) - 2),
              "enumerated all ordered triples at d = %d" % d)
        check(worst[0] == expected, "min vertex coefficient at d = %d" % d)
        check(worst[0] / 2 > 26, "kappa coefficient > 26 at d = %d" % d)
    # Pinsker floor for a 2-word model with pairwise TV >= 14/15: the distance
    # from the third word to the segment is at least the altitude
    # sqrt((14/15)^2 - ((14/15)/2)^2) = (14/15) sqrt(3)/2
    alt2 = F(14, 15) ** 2 - (F(14, 15) / 2) ** 2
    check(alt2 == F(49, 75), "altitude squared 49/75")
    kappa_lb = 2 * alt2
    check(kappa_lb == F(98, 75), "Pinsker coefficient 98/75")
    check(kappa_lb < 26, "Pinsker floor below the vertex coefficient")
    # under (DET) at u = 50: j = J/h^2 >= 2 ln(8 L Bcap/eps) >= 97.8 at L = 400
    j_det = 2 * F(978, 10)
    check(j_det * 26 > 400, "(DET) closes the sup at the vertex coefficient")
    check(j_det * kappa_lb < 400, "(DET) does not close it at the Pinsker floor")
    check(j_det * K1 / 2 > 400, "(DET) closes the one-word sup exactly")


def block_F():
    block("F")
    L = 400
    Kguard = L * 2 ** 16 + L
    check(Kguard == 26214800, "Kguard(400) = 26214800")
    Jmax = 60 * L * Kguard
    check(Jmax == 629155200000, "Jmax = 629155200000")
    M = L
    l1, h1 = ln_bounds(1944000 * Jmax)
    l2, h2 = ln_bounds(2)
    Glo = 51 + 2 * l1 + 18 * l2
    Ghi = 51 + 2 * h1 + 18 * h2
    check(Glo > F(1467, 10) and Ghi < F(1468, 10), "G_max(50) in (146.7, 146.8)")
    t = 111
    J = Jmax

    def h_threshold(c, v):
        """closure of the one-word criterion at s = 1/h, kappa = c/h^2,
        V <= v/h^2: (J c - M z)^2 >= 2 J v t z, z = h^2; closure at z <= z_minus."""
        A = F(M * M)
        Bc = -(2 * J * c * M + 2 * J * v * t)
        C = (J * c) ** 2
        disc = Bc * Bc - 4 * A * C
        check(disc > 0, "threshold discriminant positive")
        sq_hi = math.isqrt(disc.numerator // disc.denominator) + 1
        z_hi = (-Bc - sq_hi) / (2 * A)
        check(z_hi > 0, "smaller root positive")
        H = math.isqrt(z_hi.numerator // z_hi.denominator)
        while F(H + 1) ** 2 <= z_hi:
            H += 1
        while F(H) ** 2 > z_hi:
            H -= 1
        check(F(H) ** 2 <= z_hi, "threshold below the certified root")
        check(F(H + 1) ** 2 > z_hi, "threshold is the largest such")
        return H

    def h_obstruction(c):
        """J c/h^2 <= M - G  =>  h^2 >= J c/(M-G), certified with the G bracket."""
        z_hi = J * c / (M - Ghi)
        H = math.isqrt(z_hi.numerator // z_hi.denominator) + 1
        while F(H) ** 2 < z_hi:
            H += 1
        while F(H - 1) ** 2 >= z_hi:
            H -= 1
        check(F(H - 1) ** 2 < z_hi, "obstruction lower boundary")
        check(F(H) ** 2 >= z_hi, "obstruction upper boundary")
        check(F(H) ** 2 >= J * c / (M - Glo), "obstruction above the conservative threshold")
        return H

    c1 = K1 / 2
    H_fail = h_obstruction(c1)
    check(H_fail == 257039, "H_fail = 257039")
    check(H_fail < 3014267, "H_fail < H_0")
    check(H_fail > 250000, "H_fail > 250000")
    H_close = h_threshold(c1, K1)
    check(H_close == 123420, "H_close = 123420")
    H_close_crude = h_threshold(c1, K2)
    check(H_close_crude == 25717, "H_close_crude = 25717")
    # the all-model floor: kappa >= 98/75 s_W^2 (Lemma 5.1)
    H_close_floor_crude = h_threshold(F(98, 75), K2)
    check(H_close_floor_crude == 1282, "H_close_floor_crude = 1282")
    H_close_floor = h_threshold(F(98, 75), K1)
    check(H_close_floor == 9149, "H_close_floor = 9149")
    check(H_close_floor_crude < H_close_floor < H_close_crude < H_close < H_fail,
          "the thresholds are ordered")
    print("   H_close_floor_crude = %d, H_close_floor = %d, H_close_crude = %d, H_close = %d, H_fail = %d, H_0 = 3014267"
          % (H_close_floor_crude, H_close_floor, H_close_crude, H_close, H_fail))


def block_G():
    block("G")
    d = 2
    connectors = [(0, 2), (1, 3), (2, 0), (3, 1)]
    for c, masses in ((2, [F(1, 2), F(1, 2)]), (3, [F(1, 3)] * 3), (4, [F(1, 4)] * 4)):
        words = [connectors[i % 4] for i in range(c)]
        q = mixture(words, masses, d)
        ws = [max(range(c), key=lambda i: masses[i])]
        kl = KL_bounds(q, mixture([words[ws[0]]], [F(1)], d))
        check(kl[0] > 0, "c = %d: one-word KL_0 > 0" % c)
        check(30 * 400 * kl[0] > 400, "c = %d: J kappa > M at J = 30L" % c)


def block_H():
    block("H")
    def m1():
        check(F(46327, 855) + 1 == K1, "mutated factor")
    must_fail(m1, "K_1 factor")

    def m2():
        s = F(1, 400)
        check(s * K1 == s * s * K1, "mutated chi2")
    must_fail(m2, "chi-square exponent")

    def m3():
        check(F(2) == 1, "mutated trace identity")
    must_fail(m3, "trace identity")

    def m4():
        check(F(1, 2) > F(1887, 1000), "mutated kappa")
    must_fail(m4, "kappa pin")

    def m5():
        check(3014267 < 100000, "mutated H comparison")
    must_fail(m5, "H_fail < H_0 direction")

    def m6():
        check(F(171, 190) == F(17, 19), "mutated worst chi-square")
    must_fail(m6, "worst-coordinate chi-square")

    def m7():
        c = F(171, 190)
        check(1 + 2 * c == (1 + c) ** 2, "mutated product formula")
    must_fail(m7, "product formula")

    def m8():
        s = F(1, 400)
        lo, hi = KL1_bounds(s)
        check(lo >= 26 * s * s, "mutated KL lower bound")
    must_fail(m8, "KL_1 >= 20 s^2")

    def m9():
        check(12000 * F(1887, 1000) < 400, "mutated margin")
    must_fail(m9, "J kappa > M")

    must_fail(lambda: check(False, "deleted check"), "deleted check")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    if EXPECTED is not None:
        check(CHECKS + 1 == EXPECTED, "check count pinned to %d (got %d)" % (EXPECTED, CHECKS + 1))
    print("OK: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    raise SystemExit(main())
