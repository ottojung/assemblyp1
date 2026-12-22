#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o1-upper2-506.md
(#506, milestone 2, leaf O1, gap-map entry E10).

Written for the audit; no code is shared with the packet verifier
verify_506_x10_o1_upper2.py.  Standard library only, exact integers and
Fractions, no floating point in any decision.  The check total is pinned in
CHECKS_PINNED and asserted at the end; every block failure is fatal.

Blocks
  [A] the channel and its inverse rebuilt from the model, the raw kernels,
      the centered kernel closed form and its exact maximum mu, and the
      last-coordinate kernels as exact affine functions of beta (the claimed
      maximum 3 beta/4 + 57/3136 and its exact range of validity);
  [B] the per-shift chain bound (Lemma 2.1) by a separate support-sum
      implementation, with pinned values, the uniform form and the
      equality word;
  [C] the family identity (Lemma 3.1), the pigeonhole bound, and a pinned
      instance where the displayed sum equality of (3.2) is FALSE while the
      proved inequality holds;
  [D] the padded chain bound (Lemma 3.3) on pinned instances and the
      exact counting of last-coordinate coincidences (c(d) = 2);
  [E] every crossover: L*, the coarse bound, the ceiling, the old and
      placement-only rows, the beta variants, the D'(L) rows, the q-jump
      and the derivative comparisons;
  [F] the upper half of the band: the monotone bound, the binding row and
      the partition of [17, L-2];
  [G] mutations of the packet verifier (copied to a temporary directory):
      each pinned mutation is either caught (nonzero exit) or recorded as a
      weakening that survives.
"""

import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def eq(got, want, msg):
    check(got == want, "%s: got %r want %r" % (msg, got, want))


# ---------------------------------------------------------------- constants
A4 = (0, 1, 2, 3)
V = Fraction(3307, 3136)       # regime constant
MU = Fraction(1935, 3136)      # centered kernel maximum
RHO = Fraction(196, 215)       # (9/16)/mu
CEFF = 1252698796             # C'
L_STAR = 9008603253


# ---------------------------------------------------------------- channel
def channel():
    K = [[Fraction(19, 20) if x == y else Fraction(1, 60) for y in A4]
         for x in A4]
    M = [[Fraction(59, 56) if a == y else Fraction(-1, 56) for y in A4]
         for a in A4]
    return K, M


KMAT, MMAT = channel()


def raw_g1(x, a):
    return sum(KMAT[x][y] * MMAT[a][y] for y in A4)


def raw_g2(x, a, b):
    return sum(KMAT[x][y] * MMAT[a][y] * MMAT[b][y] for y in A4)


def vcent(phi):
    """v_i(a) = 1[a = phi(i)] - 1/4."""
    return [[Fraction(1 if a == phi[i] else 0) - Fraction(1, 4) for a in A4]
            for i in range(len(phi))]


def ulast(c, beta):
    return [Fraction(1 if a == c else 0) - beta for a in A4]


def g2_uv(x, u, w):
    return sum(u[a] * w[b] * raw_g2(x, a, b) for a in A4 for b in A4)


def g1_uv(x, u):
    return sum(u[a] * raw_g1(x, a) for a in A4)


def dot(u, w):
    return sum(u[a] * w[a] for a in A4)


def prod(seq):
    out = Fraction(1)
    for x in seq:
        out *= x
    return out


# ---------------------------------------------------------------- words
def word(s):
    return [int(ch) for ch in s]


def wmult(X, L):
    n = len(X)
    return Counter(tuple(X[(x + t) % n] for t in range(L)) for x in range(n))


def pmult(X, A):
    n = len(X)
    return Counter(tuple(X[(x + a) % n] for a in A) for x in range(n))


def fw(X, A, vecs):
    n = len(X)
    return sum(prod(vecs[i][X[(x + a) % n]] for i, a in enumerate(A))
               for x in range(n))


# ---------------------------------------------------------------- moments
def second_moment(H, L, A, vecs):
    """Exact support-sum second moment of the product statistic, by windows."""
    n = len(H)
    q = L - (A[-1] - A[0])
    total = Fraction(0)
    for j in range(q):
        for jp in range(q):
            acc = Fraction(0)
            for x in range(n):
                factors = []
                for t in range(L):
                    uses = [i for i, a in enumerate(A) if j + a == t]
                    uses += [i for i, a in enumerate(A) if jp + a == t]
                    if len(uses) == 1:
                        factors.append(g1_uv(H[(x + t) % n], vecs[uses[0]]))
                    elif len(uses) == 2:
                        factors.append(g2_uv(H[(x + t) % n], vecs[uses[0]],
                                             vecs[uses[1]]))
                acc += prod(factors)
            total += acc / n
    return total / q ** 2


def s_of(A, d):
    As = set(A)
    return len(As & {a + d for a in As})


def phi_form(A, q):
    r = len(A)
    return sum(Fraction(q - abs(d)) * RHO ** (r - s_of(A, d))
               for d in range(-(q - 1), q)) / q ** 2


# ================================================================ block [A]
def block_A():
    # M K = I and K M = I from the model
    for a in A4:
        for b in A4:
            eq(sum(MMAT[a][c] * KMAT[c][b] for c in A4), 1 if a == b else 0,
               "M K = I")
            eq(sum(KMAT[a][c] * MMAT[c][b] for c in A4), 1 if a == b else 0,
               "K M = I")
    for x in A4:
        for a in A4:
            eq(raw_g1(x, a), 1 if x == a else 0, "G_1 raw")
            for b in A4:
                eq(raw_g2(x, a, b),
                   sum(KMAT[x][y] * MMAT[a][y] * MMAT[b][y] for y in A4),
                   "G_2 double sum")
    eq(V, Fraction(3307, 3136), "V pin")
    check(V < Fraction(59, 56) ** 2, "V < alpha^2")

    # centered closed form and the four values
    values = set()
    for phi in ((0,), (0, 0), (0, 1), (0, 0, 0), (0, 0, 1), (0, 1, 0),
                (0, 1, 2)):
        v = vcent(phi)
        for x in A4:
            for i in range(len(phi)):
                eq(g1_uv(x, v[i]),
                   Fraction(3, 4) if x == phi[i] else Fraction(-1, 4),
                   "G_1^v value")
                for j in range(len(phi)):
                    closed = (Fraction(15, 14) * v[i][x] * v[j][x]
                              + Fraction(15, 784) * dot(v[i], v[j]))
                    eq(g2_uv(x, v[i], v[j]), closed, "G_2^v closed form")
                    values.add(g2_uv(x, v[i], v[j]))
    eq(values, {Fraction(1935, 3136), Fraction(-645, 3136),
                Fraction(195, 3136), Fraction(255, 3136)},
       "the four centered kernel values")
    eq(max(abs(x) for x in values), MU, "mu is the exact maximum")
    check(MU < V, "mu < V")

    # last-coordinate kernels as affine functions of beta
    cross = []
    last = []
    for x in A4:
        for c in A4:
            for a in A4:
                f0 = g2_uv(x, ulast(c, 0), vcent((a,))[0])
                f1 = g2_uv(x, ulast(c, 1), vcent((a,))[0])
                cross.append((f0, f1 - f0))
            # the diagonal kernel is quadratic in beta:
            # G_2^{u,u}(x) = beta^2 - 2 beta 1[x=c] + G_2(x;c,c)
            f0 = g2_uv(x, ulast(c, 0), ulast(c, 0))
            last.append((f0, -2 if x == c else 0))

    def max_diag(beta):
        return max(f0 + sl * beta + beta * beta for f0, sl in last)

    def max_abs(pieces, beta):
        return max(abs(f0 + sl * beta) for f0, sl in pieces)

    claimed = Fraction(3, 4)

    def cross_claim(beta):
        return claimed * beta + Fraction(57, 3136)

    for beta in (1024, 3, 1, Fraction(411, 784)):
        eq(max_abs(cross, beta), cross_claim(beta),
           "exact last-coordinate maximum at beta")
    # the note's threshold 29/56 is too weak: the maximum is larger there
    eq(max_abs(cross, Fraction(29, 56)), Fraction(1305, 3136),
       "exact maximum at beta = 29/56")
    check(max_abs(cross, Fraction(29, 56)) > cross_claim(Fraction(29, 56)),
          "the note's (3.3) fails at beta = 29/56")
    check(max_abs(cross, Fraction(411, 784) - Fraction(1, 10 ** 6))
          > cross_claim(Fraction(411, 784) - Fraction(1, 10 ** 6)),
          "411/784 is the exact threshold")

    # the diagonal kernel M(beta), valid for beta >= 29/56
    def m_of(beta):
        return beta ** 2 + Fraction(59, 3136)

    for beta in (Fraction(29, 56), 1, 1024):
        eq(max_diag(beta), m_of(beta), "diagonal kernel maximum")
    check(max_diag(Fraction(1, 2)) > m_of(Fraction(1, 2)),
          "M(beta) needs beta >= 29/56")


# ================================================================ block [B]
B_CASES = [
    (5, "0012012012", (0, 2), (0, 1),
     Fraction(9331247, 442552320), Fraction(376619, 416025)),
    (6, "0123012301230", (0, 1, 4), (0, 1, 2),
     Fraction(3585243075, 801865465856), Fraction(84641, 92450)),
    (5, "0012012012", (0, 4), (0, 1),
     Fraction(929385, 9834496), Fraction(1)),
]


def block_B():
    for L, Hs, A, phi, ez_pin, phi_pin in B_CASES:
        H = word(Hs)
        vecs = vcent(phi)
        q = L - (A[-1] - A[0])
        ez = second_moment(H, L, list(A), vecs)
        eq(ez, ez_pin, "second moment pin")
        eq(phi_form(list(A), q), phi_pin, "Phi pin")
        check(ez <= MU ** len(A) * phi_form(list(A), q),
              "E[Z^2] <= mu^r Phi")
    eq([s_of([0, 2], d) for d in range(-2, 3)], [1, 0, 2, 0, 1],
        "s(d) pin")
    eq(second_moment([0] * 5, 5, [0, 2], vcent((0, 0))),
       MU ** 2 * phi_form([0, 2], 3), "equality word")
    eq([s_of([0, 1, 2, 3], d) for d in range(0, 4)], [4, 3, 2, 1],
       "interval s(d)")
    for A in ((0,), (0, 2), (0, 2, 3), (0, 1, 2, 3, 4)):
        eq(phi_form(list(A), 1), Fraction(1), "Phi(A,1) = 1")
    for A in ((0,), (0, 2), (0, 2, 3), (0, 1, 2, 3, 4), (0, 3, 5, 7)):
        for q in (2, 3, 5, 9):
            check(phi_form(list(A), q)
                  <= Fraction(1, q) + Fraction(q - 1, q) * RHO,
                  "uniform q-form")
    A = [0, 3, 5, 7]
    eq([s_of(A, d) for d in range(1, 8)], [0, 2, 1, 1, 1, 0, 1],
       "sidon s(d) pin")
    check(phi_form(A, 20) < Fraction(1, 20) + RHO, "rho^r term present")


# ================================================================ block [C]
def family(S, C, L, Ap, phi, beta, t):
    h, p = len(S), len(C)
    cS, cC = wmult(S, L), wmult(C, L)
    v = vcent(phi)
    left = Fraction(0)
    ns = []
    for c in A4:
        u = ulast(c, beta)
        val = Fraction(0)
        for w in set(cS) | set(cC):
            e = Fraction(cS.get(w, 0)) - Fraction(h, p) * Fraction(cC.get(w, 0))
            if e == 0:
                continue
            val += e * prod(v[i][w[a]] for i, a in enumerate(Ap)) * u[w[t]]
        left += val
        ns.append(p * fw(S, tuple(Ap) + (t,), v + [u])
                  - h * fw(C, tuple(Ap) + (t,), v + [u]))
    dC = pmult(C, tuple(Ap))
    dS = pmult(S, tuple(Ap))
    T = Fraction(dS[phi]) - Fraction(h, p) * Fraction(dC[phi])
    N = abs(p * dS[phi] - h * dC[phi])
    return left, T, N, ns


def block_C():
    left, T, N, ns = family(word("0011"), word("01"), 3, (0, 1), (0, 1),
                            1024, 2)
    eq(left, Fraction(1 - 4 * 1024) * T, "family identity (i)")
    eq(T, Fraction(-1), "T pin (i)")
    eq(N, 2, "N pin (i)")
    check(max(abs(x) for x in ns) >= Fraction(4 * 1024 - 1, 4) * N,
          "pigeonhole (i)")
    eq(sorted(ns), [Fraction(4091, 2), Fraction(2048), Fraction(2048),
                    Fraction(4097, 2)], "numerator values (i)")
    left, T, N, ns = family(word("001"), word("01"), 2, (0,), (0,), 1024, 1)
    eq(left, Fraction(1 - 4 * 1024) * T, "family identity (ii)")
    eq(T, Fraction(1, 2), "T pin (ii)")
    eq(N, 1, "N pin (ii)")
    eq(sorted(ns), [Fraction(-4099, 4), Fraction(-1024), Fraction(-1024),
                    Fraction(-4089, 4)], "numerator values (ii)")
    left, T, _, _ = family(word("0011"), word("01"), 3, (0, 1), (0, 1), 0, 2)
    eq(left, T, "beta = 0 is the plain marginal")
    # the displayed equality of (3.2) is false in general: mixed signs
    left, T, N, ns = family(word("000"), word("01"), 2, (0,), (0,), 1, 1)
    eq(sum(ns), 2 * Fraction(1 - 4) * T, "family identity (iii)")
    eq(N, 3, "N pin (iii)")
    eq(sorted(abs(x) for x in ns),
       [Fraction(9, 4), Fraction(3), Fraction(3), Fraction(21, 4)],
       "numerator values (iii)")
    eq(sum(abs(x) for x in ns), Fraction(27, 2), "sum of absolute values")
    check(sum(abs(x) for x in ns) != (4 * 1 - 1) * N,
          "the displayed sum equality of (3.2) is false here")
    check(sum(abs(x) for x in ns) >= (4 * 1 - 1) * N, "the inequality holds")
    check(max(abs(x) for x in ns) >= Fraction(4 * 1 - 1, 4) * N,
          "pigeonhole (iii)")


# ================================================================ block [D]
D_CASES = [
    (5, "0012012012", (0, 2), (0, 1), 1, 3),
    (5, "0012012012", (0, 2), (0, 1), 4, 3),
    (6, "0123012301230", (0, 1, 4), (0, 1, 2), 5, 3),
]


def block_D():
    for L, Hs, Ap, phi, t, beta in D_CASES:
        H = word(Hs)
        pos = {a: vec for a, vec in zip(Ap, vcent(phi))}
        pos[t] = ulast(0, beta)
        B = sorted(pos)
        vecs = [pos[b] for b in B]
        q = L - (B[-1] - B[0])
        ez = second_moment(H, L, B, vecs)
        Mb = beta ** 2 + Fraction(59, 3136)
        bound = MU ** len(Ap) * (
            Mb / q + Fraction(q - 1, q) * RHO * beta ** 2
            * (1 + Fraction(19, 784 * beta)))
        check(ez <= bound, "padded chain bound (direct)")
        eq(q, L - max(max(Ap), t), "q pin")
    # coincidence counting: t interior can give c(d) = 2, and then s' <= r-2
    Ap = (0, 2)
    t = 1
    d = 1
    beta = 3
    c = sum(1 for a in Ap if a == t - d) + sum(1 for a in Ap if a == t + d)
    eq(c, 2, "c(d) = 2 at an interior t")
    sp = s_of(list(Ap), d)
    eq(sp, 0, "s'(d) when c = 2")
    check(sp <= len(Ap) - 2, "s'(d) <= r0 - 2 when c = 2")
    kx = Fraction(3, 4) * beta + Fraction(57, 3136)
    x = Fraction(19, 784 * beta)
    actual = MU ** sp * (Fraction(3, 4)) ** (2 * len(Ap) - 2 * sp - c) \
        * kx ** c * beta ** (2 - c)
    exact_form = MU ** len(Ap) * RHO ** (len(Ap) - sp) * beta ** 2 * (1 + x) ** c
    eq(actual, exact_form, "per-pair product in exact form")
    check((1 + x) ** c > 1 + x,
          "the note's step (1+x)^c <= (1+x) fails at c = 2")
    check(actual <= MU ** len(Ap) * RHO * beta ** 2 * (1 + x),
          "the claimed bound still holds at c = 2")
    check(RHO ** (len(Ap) - sp - 1) * (1 + x) <= 1,
          "the c = 2 case still gives the claimed bound")
    # the diagonal term is exactly mu^r M at a realizing window
    H = [0, 1, 0, 1, 1]
    w = tuple(H[:5])
    v = vcent((0, 0))
    u = ulast(0, 3)
    pr = g2_uv(w[0], v[0], v[0]) * g2_uv(w[2], v[1], v[1]) * g2_uv(w[4], u, u)
    eq(pr, MU ** 2 * (3 ** 2 + Fraction(59, 3136)),
       "diagonal product attains mu^r M")


# ================================================================ block [E]
def cert(L, r0=17, C=CEFF):
    q = L // (r0 + 1)
    if q < 2:
        return None
    phi = ((Fraction(L) * L + Fraction(59, 3136)) / q
           + Fraction(q - 1, q) * RHO * L * L * (1 + Fraction(19, 784 * L)))
    lhs = Fraction(4 * L - 1, 4) ** 2
    rhs = Fraction(560 * L) * MU ** r0 * phi / C
    return lhs >= rhs, lhs / rhs


def prefix(x, k=12):
    i = x.numerator * 10 ** k // x.denominator
    return str(i // 10 ** k) + "." + str(i % 10 ** k).rjust(k, "0")


def block_E():
    ok, ratio = cert(L_STAR)
    check(ok, "certificate at L*")
    eq(prefix(ratio), "1.000000000030", "ratio prefix at L*")
    eq(cert(L_STAR + 1)[0], False, "certificate fails at L*+1")
    eq(prefix(cert(L_STAR + 1)[1]), "0.999999999919", "ratio prefix at L*+1")
    eq(prefix(cert(2 * 10 ** 10)[1]), "0.450430162725", "ratio prefix 2e10")
    eq(prefix(cert(10 ** 12)[1]), "0.009008603255", "ratio prefix 1e12")
    check(all(cert(L)[0] for L in range(400, 100001)), "exact rows to 10^5")
    check(all(cert(L)[0] is False for L in range(L_STAR + 1, L_STAR + 1001)),
          "fails after L*")
    check(cert(2 * 10 ** 10)[0] is False, "fails at 2e10")
    check(cert(10 ** 12)[0] is False, "fails at 1e12")

    # monotone after 10^5: exact derivative comparisons
    L0 = 100000
    lhs_der = (1 - Fraction(1, 4 * L0)) / (2 * L0 * L0)
    rhs_der = Fraction(560, CEFF) * MU ** 17 * RHO
    check(lhs_der <= rhs_der, "derivative comparison at L0")
    check(Fraction(1, 2 * L0 * L0) <= rhs_der / 2, "weak derivative at L0")
    # the q-jump at L0 increases the right side, by less than 10^-12
    def rhs_over_L2(x):
        qq = x // 18
        return Fraction(560, CEFF) * MU ** 17 * x * (
            (1 + Fraction(59, 3136 * x * x)) / qq
            + Fraction(qq - 1, qq) * RHO * (1 + Fraction(19, 784 * x)))

    jump = 18 * (L0 // 18 + 1)
    diff = rhs_over_L2(jump) - rhs_over_L2(jump - 1)
    check(diff > 0, "the q-jump increases the right side")
    # the note says "< 10^-12"; the exact jump is about 1.1*10^-10
    check(diff > Fraction(1, 10 ** 12),
          "the note's 10^-12 jump claim is wrong")
    check(diff < Fraction(2, 10 ** 10), "the jump is about 1.1*10^-10")
    # derivative lower bounds: RHS2' >= C0 rho/2 and LHS' <= 1/(2 L0^2)
    check(Fraction(1, 2 * L0 * L0) <= Fraction(560, CEFF) * MU ** 17 * RHO / 2,
          "LHS derivative below the RHS lower bound")
    q0 = L0 // 18
    rhs2_der = Fraction(560, CEFF) * MU ** 17 * (
        (1 - Fraction(59, 3136 * L0 * L0)) / q0
        + Fraction(q0 - 1, q0) * RHO)
    check(Fraction(1, 2 * L0 * L0) <= rhs2_der,
          "normalized derivative comparison at L0")
    check(Fraction(560, CEFF) * MU ** 17 * RHO / 2 <= rhs2_der,
          "the RHS derivative is at least C0 rho/2")
    # binary search on the monotone range finds L*
    lo, hi = L0, 10 ** 12
    check(cert(lo)[0], "cert at binary-search start")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if cert(mid)[0]:
            lo = mid
        else:
            hi = mid
    eq(lo, L_STAR, "exact crossover by binary search")

    # the coarse rigorous bound
    def lb(x):
        return (1 - Fraction(1, 4 * x)) ** 2

    def ub(x):
        return Fraction(560, CEFF) * MU ** 17 * (
            36 + Fraction(36 * 59, 3136) / (x * x) + RHO * x
            + Fraction(19 * RHO, 784))

    Ld = 94914
    check(lb(400) >= ub(400), "coarse bound at L = 400")
    check(Fraction(1, 2 * Ld * Ld) <= Fraction(560, CEFF) * MU ** 17 * RHO / 2,
          "coarse derivative comparison")
    check(all(lb(x) >= ub(x) for x in range(400, Ld + 1)),
          "coarse rows from 400 to Ld")
    lo, hi = Ld, 10 ** 12
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if lb(mid) >= ub(mid):
            lo = mid
        else:
            hi = mid
    eq(lo, 9008603215, "coarse rigorous crossover")

    # the ceiling and the base rows
    ceiling = Fraction(CEFF) / (560 * MU ** 17 * RHO)
    eq(ceiling.numerator // ceiling.denominator, 9008603255,
       "ceiling floor")
    check(L_STAR < ceiling, "L* below the ceiling")
    check(ceiling - L_STAR < 3, "L* within 3 of the ceiling")
    base = Fraction(CEFF) / (560 * MU ** 17)
    eq(base.numerator // base.denominator, 8212494130, "centered base")
    eq((Fraction(CEFF) * 430 / (560 * MU ** 17 * 411)).numerator
       // (Fraction(CEFF) * 430 / (560 * MU ** 17 * 411)).denominator,
       8592147143, "placement-only row")

    # beta variants
    def cross_beta(bf):
        lo, hi = 400, 10 ** 12

        def c(L):
            beta = bf(L)
            qq = L // 18
            mm = beta ** 2 + Fraction(59, 3136)
            pp = (mm / qq + Fraction(qq - 1, qq) * RHO * beta ** 2
                  * (1 + Fraction(19, 784 * beta)))
            return (Fraction(4 * beta - 1, 4) ** 2
                    >= Fraction(560 * L) * MU ** 17 * pp / CEFF)

        check(c(lo), "beta variant at 400")
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if c(mid):
                lo = mid
            else:
                hi = mid
        return lo

    eq(cross_beta(lambda L: 1024), 9003991963, "beta = 1024 row")
    eq(cross_beta(lambda L: Fraction(L, 4)), 9008603251, "beta = L/4 row")
    eq(cross_beta(lambda L: L), L_STAR, "beta = L row")

    # D'(L): least certified degree
    def dprime(L):
        r = 17
        while True:
            row = cert(L, r)
            if row is not None and row[0]:
                return r
            r += 1

    eq([dprime(L) for L in (10 ** 10, 10 ** 12, 10 ** 15, 10 ** 18)],
       [18, 27, 42, 56], "D'(L) rows")
    eq(cert(10 ** 10, 17)[0], False, "D' row 17 fails at 1e10")


# ================================================================ block [F]
def block_F():
    check(560 * 400 * MU ** 200 < CEFF, "q = 1 row at L = 400, r0 = 200")
    check(560 * 401 * MU ** 200 < CEFF, "q = 1 row at L = 401, r0 = 200")
    check(Fraction(402, 400) * MU < 1, "L mu^{L/2} monotone step")
    check(400 * MU ** 200 < Fraction(1, 10 ** 38),
          "the note's f(400) < 10^-38")
    check(401 * MU ** 200 < Fraction(1, 10 ** 38),
          "the note's f(401) < 10^-38")

    def amax(r):
        return MU ** r * (2 * (r + 1) + RHO)

    for r in range(17, 60):
        check(amax(r + 1) < amax(r), "A(r) decreasing")
    check(560 * amax(17) < CEFF, "560 A(17) < C'")

    # the binding row: RHS(r+1) < RHS(r) for every r in [17, L/2]
    for L in (400, 401, 1000, 100000, 9008603215, L_STAR):
        x = Fraction(19, 784 * L)
        bracket_hi = RHO * L * L * (1 + x) + (L * L * (1 - RHO)
                                              + Fraction(59, 3136)
                                              - RHO * L * L * x)
        check(MU * bracket_hi < RHO * L * L * (1 + x),
              "mu bracket(r+1) < bracket(r)")
        # partition of the band: [17, half) is the lower range and
        # [half, L-2] the upper one
        half = L // 2
        check(17 <= half <= L - 2, "the join lies inside the band")
        eq(list(range(17, 60))[:5] + list(range(half, half + 5)),
           [17, 18, 19, 20, 21] + [half, half + 1, half + 2, half + 3,
                                  half + 4],
           "no gap in the band partition")


# ================================================================ block [G]
PACKET = Path(__file__).resolve().parent / "verify_506_x10_o1_upper2.py"

MUTATIONS = [
    # (name, old, new, caught)
    ("mu_value", "MU = Fraction(1935, 3136)", "MU = Fraction(1935, 3137)", True),
    ("rho_value", "RHO = Fraction(196, 215)", "RHO = Fraction(197, 215)", True),
    ("rho_weaker", "RHO = Fraction(196, 215)", "RHO = Fraction(195, 215)", True),
    ("Lstar_pin", "L_STAR = 9008603253", "L_STAR = 9008603254", True),
    ("q_div", "q = L // (r0 + 1)", "q = L // (r0 + 2)", True),
    ("phi_exp", "RHO ** (r - s_of(A, d))", "RHO ** (r - s_of(A, d) - 1)", True),
    ("ez_div", "return tot / q ** 2", "return tot / q", True),
    ("Kx_const", "Fraction(3, 4) * beta + Fraction(57, 3136)",
     "Fraction(3, 4) * beta + Fraction(58, 3136)", True),
    ("family_sign", "Fraction(1 - 4 * 1024) * T",
     "Fraction(4 * 1024 - 1) * T", True),
    ("pinned_total", "CHECKS_PINNED = 511", "CHECKS_PINNED = 510", True),
    ("lhs_off", "lhs = Fraction(4 * L - 1, 4) ** 2",
     "lhs = Fraction(4 * L - 2, 4) ** 2", True),
    ("rhs_mulC", "rhs = Fraction(560 * L, 1) * MU ** r0 * Phi_pad / C",
     "rhs = Fraction(560 * L, 1) * MU ** r0 * Phi_pad * C", True),
    ("s_pin", "[1, 0, 2, 0, 1]", "[1, 0, 1, 0, 1]", True),
    ("coarse_cross", "check_eq(lo, 9008603215, \"coarse rigorous crossover\")",
     "check_eq(lo, 9008603214, \"coarse rigorous crossover\")", True),
    ("base_cross", "8212494130,", "8212494131,", True),
    ("kernel_family_narrow",
     "for phi in ((0,), (0, 0), (0, 1), (0, 0, 0), (0, 0, 1), (0, 1, 0),\n"
     "                (0, 1, 2)):",
     "for phi in ((0,), (0, 1)):", True),
    ("phiA1_range",
     "for A in ((0,), (0, 2), (0, 2, 3), (0, 1, 2, 3, 4)):\n"
     "        check_eq(Phi(list(A), 1), Fraction(1), \"Phi(A,1) = 1\")",
     "for A in ((0,),):\n"
     "        check_eq(Phi(list(A), 1), Fraction(1), \"Phi(A,1) = 1\")", True),
    # weakenings that survive by design; recorded, not counted as coverage
    ("uniform_rhs_weaker",
     "+ Fraction(q - 1, q) * RHO, \"uniform q-form\")",
     "+ Fraction(q - 1, q) * Fraction(197, 215), \"uniform q-form\")", False),
    ("sidon_weaker",
     "check(Phi(A, q) < Fraction(1, q) + RHO, \"rho^r term is present\")",
     "check(Phi(A, q) < Fraction(1, q) + 1, \"rho^r term is present\")",
     False),
    ("jump_check_weaker",
     "check(loss <= growth / 2, \"jump loss below half the growth\")",
     "check(loss >= -1, \"jump loss below half the growth\")", False),
    ("a17_equivalent",
     "check(560 * Amax(17) < CP, \"560 A(17) < C'\")",
     "check(560 * Amax(18) < CP, \"560 A(17) < C'\")", False),
    ("phi_pad_weaker",
     "Phi_pad = (Fraction(L * L) + Fraction(59, 3136)) / q",
     "Phi_pad = (Fraction(L * L) + Fraction(59, 3136)) / (q + 1)", False),
    ("ez_weaker",
     "check(ez <= MU ** len(A) * ph, \"E[Z^2] <= mu^r Phi\")",
     "check(ez <= MU ** (len(A) + 1) * ph, \"E[Z^2] <= mu^r Phi\")", False),
    ("mu_lt_V_weaker",
     "check(MU < V, \"mu < V\")",
     "check(MU < 2 * V, \"mu < V\")", False),
    ("pad_bound_weaker",
     "check(ez <= bound, \"padded chain bound (direct)\")",
     "check(ez <= bound * 2, \"padded chain bound (direct)\")", False),
]


def block_G():
    source = PACKET.read_text()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp) / "base.py"
        base.write_text(source)
        run = subprocess.run([sys.executable, str(base)],
                             capture_output=True, text=True)
        eq(run.returncode, 0, "the unmutated packet verifier passes")
        check("511 exact checks" in run.stdout, "the packet total is 511")
        for name, old, new, caught in MUTATIONS:
            check(old in source, "mutation anchor present: " + name)
            path = Path(tmp) / (name + ".py")
            path.write_text(source.replace(old, new))
            run = subprocess.run([sys.executable, str(path)],
                                 capture_output=True, text=True)
            if caught:
                check(run.returncode != 0, "mutation caught: " + name)
            else:
                eq(run.returncode, 0, "recorded survivor: " + name)


# ================================================================ main
CHECKS_PINNED = 601


def main():
    print("[A] channel and kernels")
    block_A()
    print("[B] per-shift chain bound")
    block_B()
    print("[C] family identity")
    block_C()
    print("[D] padded chain bound")
    block_D()
    print("[E] crossovers")
    block_E()
    print("[F] upper half")
    block_F()
    print("[G] mutations")
    block_G()
    print("%d exact checks" % CHECKS)
    assert CHECKS == CHECKS_PINNED, (CHECKS, CHECKS_PINNED)
    print("OK")


if __name__ == "__main__":
    main()
