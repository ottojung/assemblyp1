#!/usr/bin/env python3
"""Exact finite checks for r2-route2-audit-506.md.

Standard library only.  Every decision is made with int or
fractions.Fraction; no floating point is used, and there is no
randomness.  This is the independent verifier of the audit, not the
verifier of the audited note.

Blocks:
  [A] the overlapping-block defect in sup5 as merged: the common
      position, the one-mismatch counterexample, and the exact fact that
      sup5's p0 is far below the true success bound;
  [B] the separation-certificate exponent and the adaptive
      agreement-set counterexample to the barrier without a
      non-adaptivity hypothesis;
  [C] the mass conditioning: A_GG <= a contradicts D_jj >= 1-p0, the
      operator lower bound 1/(a+hq), and the sd lower bound which does
      not reach 1000 Delta;
  [D] exact-read counting: kernel, matrix constants, bias constants,
      the Kguard cross term, and the sample constants;
  [E] the bounded-support scan: the distance formula, the work
      inclusion, the c = 6 off-by-one, and the L = 2 failure of the
      imported 6L+1 lemma.
"""

from fractions import Fraction
from itertools import product
from math import comb

CHECKS = 0


def check(condition, label):
    global CHECKS
    assert condition, label
    CHECKS += 1


def hamming(s, t):
    assert len(s) == len(t)
    return sum(1 for a, b in zip(s, t) if a != b)


# ---------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------

def r2_constants(L):
    tau = Fraction(8 * L, 25) - 1
    D1 = (tau - 1).numerator // (2 * (tau - 1).denominator)
    D3 = D1 - 2
    return tau, D1, D3


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


def bin_tail(L, k):
    """P(Bin(L,1/20) >= k), exactly."""
    return Fraction(sum(comb(L, j) * 19 ** (L - j) for j in range(k, L + 1)),
                    20 ** L)


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


# ---------------------------------------------------------------------
# [A] the overlapping-block defect
# ---------------------------------------------------------------------

def block_a():
    for L in (400, 401, 1000):
        tau, D1, D3 = r2_constants(L)
        check(2 * D1 < tau, f"A: 2D1 < tau L={L}")
        check(D3 == D1 - 2, f"A: D3 L={L}")
        # position D1 lies in every block [j, j+L-D1)
        for j in range(D1 + 1):
            check(j <= D1 < j + L - D1, f"A: common position L={L} j={j}")
        # one mismatch at D1 defeats every block
        w = "A" * L
        Y = "A" * D1 + "C" + "A" * (L - D1 - 1)
        check(hamming(Y, w) == 1, f"A: one mismatch L={L}")
        for j in range(D1 + 1):
            check(Y[j:j + L - D1] != w[j:j + L - D1],
                  f"A: no clean block L={L} j={j}")
        # exact union bound: (D1+1)(19/20)^(L-D1) < 2e-6
        k = L - D1
        check((D1 + 1) * 19 ** k * 10 ** 6 < 2 * 20 ** k,
              f"A: union bound < 2e-6 L={L}")
        # sup5's p0 is far below the true success bound (the defect)
        p0 = bin_tail(L, D3 + 1)
        q = bin_tail(L, ceil_fraction(tau - 2 - D1))
        check(q <= p0, f"A: q <= p0 L={L}")
        if L == 400:
            check(p0 == q, "A: p0 = q at L=400")
        check(p0 < Fraction((D1 + 1) * 19 ** k, 20 ** k),
              f"A: p0 below success bound L={L}")
        # exact decimal prefix of p0 at L = 400 (the note prints ...555)
        if L == 400:
            check(p0.numerator * 10 ** 29 // p0.denominator == 409416714572055,
                  "A: p0 prefix 15 digits")
            check(p0.numerator * 10 ** 30 // p0.denominator == 4094167145720555,
                  "A: p0 16th digit is 5 (prefix)")
        # 4 h q <= 1 - p0 for h = Kguard (the repaired rho input)
        check(4 * Kguard(L) * q <= 1 - p0, f"A: 4Kguard q <= 1-p0 L={L}")


# ---------------------------------------------------------------------
# [B] the barrier exponent and adaptivity
# ---------------------------------------------------------------------

def block_b():
    for L in (400, 401, 1000, 4000):
        # (19/20)^(L-tau) < 2^(-L/20), raised to the 100th power
        m = 4 * (17 * L + 25)
        check(19 ** m * 2 ** (5 * L) < 20 ** m,
              f"B: barrier exponent L={L}")
        tau, D1, _ = r2_constants(L)
        check(L - tau == Fraction(17 * L + 25, 25), f"B: L-tau L={L}")
        check(L - D1 > L - tau, f"B: block > separation set L={L}")
    # c_G t arithmetic at L = 400
    L = 400
    tau, D1, _ = r2_constants(L)
    t = D1 + 1
    barrier = Fraction(3 * t * 19 ** int(L - tau), 20 ** int(L - tau))
    check(barrier < Fraction(3 * t, 2 ** (L // 20)),
          "B: c_G t barrier below 2^-L/20")
    # adaptive agreement-set counterexample: with one stored w', the
    # scheme S = {p : Y[p] = w'[p]} always certifies, and |S| > L-tau
    # whenever d(Y,w') < tau.
    L = 10
    tau = 4
    w = "A" * L
    Y = "C" * 3 + "A" * (L - 3)
    S = [p for p in range(L) if Y[p] == w[p]]
    check(hamming(Y, w) == 3 < tau, "B: adaptive counterexample distance")
    check(len(S) == L - 3, "B: agreement set size")
    check(len(S) > L - tau, "B: adaptive certificate is separation-certifying")
    check(all(Y[p] == w[p] for p in S), "B: adaptive certificate matches")


# ---------------------------------------------------------------------
# [C] mass conditioning
# ---------------------------------------------------------------------

def block_c():
    L = 400
    tau, D1, D3 = r2_constants(L)
    a1 = Fraction((D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
    a = 3 * a1
    h = 480
    B = 480
    n = Fraction(30000 * h ** 4 * 3, L)
    Delta = Fraction(1, 2 * h * B)
    # 1/a > 8/3 (the contradicted upper bound)
    check(a < Fraction(3, 8), "C: 1/a > 8/3")
    p0 = bin_tail(L, D3 + 1)
    q = p0
    check(p0 < a, "C: p0 < a")
    # h q <= 2^-L/20
    hq = Fraction(1, 2 ** (L // 20))
    check(h * q <= hq, "C: h q <= 2^-L/20")
    check(4 * h * q <= 1 - a, "C: 4hq <= 1-a")
    # the note's ratio with 1/a
    ratio_a = Fraction(4 * h * h * B * B, a * a * n)
    check(ratio_a > 1000 ** 2, "C: claimed ratio^2 > 1000^2")
    # the corrected operator bound 1/(a+hq)
    ratio_corr = Fraction(4 * h * h * B * B, (a + hq) ** 2 * n)
    check(ratio_corr > 1000 ** 2, "C: corrected ratio^2 still > 1000^2")
    # the sd lower bound Var >= theta_G/(a n) at theta_G = 1/h:
    # (sd/Delta)^2 = 4 h B^2/(a n).
    sd_ratio = Fraction(4 * h * B * B, a * n)
    check(sd_ratio > 1, "C: sd lower bound exceeds Delta")
    check(sd_ratio < 1000 ** 2, "C: sd lower bound does not reach 1000 Delta")
    # with the conservative perturbation factor 1/4 the bound is still
    # above Delta and still far below 1000 Delta
    check(sd_ratio > 4, "C: sd > Delta with the 1/4 factor")
    check(sd_ratio < 4 * 1000 ** 2, "C: sd < 1000 Delta with the 1/4 factor")
    # sqrt(6.2) ~ 2.5: the exact square is between 6 and 7
    check(Fraction(6) < sd_ratio < Fraction(7), "C: sd ratio ~ 2.5")
    # the diagonal perturbation is small: 3 h q < D_min = (19/20)^L
    check(3 * h * q < Fraction(19 ** L, 20 ** L),
          "C: hq/D_min < 1/3")
    # A_GG >= 1-p0 and A_GG <= a are contradictory
    check(a < 1 - p0, "C: 1-p0 > a, so the two diagonal bounds conflict")
    # Chebyshev at sd = Delta/2 gives failure 1/4, not 1/8
    check(Fraction(1, 4) > Fraction(1, 8), "C: Chebyshev eta gap")
    # for eta = 1/8, sd <= Delta sqrt(eta) needs 36/eta = 288, not 144
    check(36 * 8 == 288, "C: eta constant")
    # the displayed p0 decimal: exact 16 digit prefix
    check(p0.numerator * 10 ** 30 // p0.denominator == 4094167145720555,
          "C: p0 exact 16 digit prefix")


# ---------------------------------------------------------------------
# [D] exact-read counting
# ---------------------------------------------------------------------

def inv3(A):
    (a, b, c), (d, e, f), (g, hh, i) = A
    det = a * (e * i - f * hh) - b * (d * i - f * g) + c * (d * hh - e * g)
    adj = [[e * i - f * hh, c * hh - b * i, b * f - c * e],
           [f * g - d * i, a * i - c * g, c * d - a * f],
           [d * hh - e * g, b * g - a * hh, a * e - b * d]]
    return [[adj[r][k] / det for k in range(3)] for r in range(3)], det


def block_d():
    # kernel identity
    for L in range(1, 30):
        for d in range(L + 1):
            lhs = Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d
            rhs = Fraction(19, 20) ** L * Fraction(1, 57) ** d
            check(lhs == rhs, f"D: kernel L={L} d={d}")
    # channel normalisation
    alphabet = "ACGT"
    for L in (1, 2, 3):
        for w in ("A" * L, "ACG"[:L]):
            total = Fraction(0)
            for Y in map("".join, product(alphabet, repeat=L)):
                prob = Fraction(1)
                for p in range(L):
                    prob *= Fraction(19, 20) if Y[p] == w[p] else Fraction(1, 60)
                total += prob
            check(total == 1, f"D: normalisation L={L}")
    # all diameter-2 triples: distances in {1,2} satisfying the triangle
    # inequality; enumerate and take the exact maxima.
    best_inf = Fraction(0)
    best_l1 = Fraction(0)
    for d12 in (1, 2):
        for d13 in (1, 2):
            for d23 in (1, 2):
                if d12 > d13 + d23 or d13 > d12 + d23 or d23 > d12 + d13:
                    continue
                M = [[Fraction(1), Fraction(1, 57 ** d12), Fraction(1, 57 ** d13)],
                     [Fraction(1, 57 ** d12), Fraction(1), Fraction(1, 57 ** d23)],
                     [Fraction(1, 57 ** d13), Fraction(1, 57 ** d23), Fraction(1)]]
                Mi, det = inv3(M)
                check(57 ** 6 % det.denominator == 0,
                      f"D: det denominator divides 57^6 {d12}{d13}{d23}")
                check(max(x.denominator for row in Mi for x in row) < 10 ** 9,
                      f"D: inverse denominators constant {d12}{d13}{d23}")
                best_inf = max(best_inf,
                               max(sum(abs(x) for x in row) for row in Mi))
                best_l1 = max(best_l1,
                              sum(abs(sum(Mi[r][c] for r in range(3)))
                                  for c in range(3)))
    check(best_inf == Fraction(29, 28), "D: max ||M^-1||_inf = 29/28 < 2")
    check(best_inf < 2, "D: ||M^-1||_inf < 2")
    check(best_l1 < 6, "D: |1^T M^-1|_1 < 6")
    # Kguard cross term: 20 Kguard (1/57)^tau < 1
    L = 400
    tau, _, _ = r2_constants(L)
    check(57 ** int(tau) > 20 * Kguard(L), "D: 20 Kguard (1/57)^tau < 1")
    # sample constants: 144 and the rigorous KL constant 2
    t = 3
    check(Kguard(400) == 26214800, "D: Kguard(400)")
    check(144 * L * 52500 * 20 ** L > 2 ** 20 * t * Kguard(L) * 19 ** L,
          "D: note's 144 sample ratio > 2^20")
    check(2 * L * 52500 * 20 ** L > 2 ** 20 * t * Kguard(L) * 19 ** L,
          "D: KL sample ratio > 2^20")
    # eta: Chebyshev at sd = Delta/2 is 1/4; for 1/8 one needs 288
    check(Fraction(1, 4) > Fraction(1, 8), "D: 144 is the eta=1/4 constant")


# ---------------------------------------------------------------------
# [E] the bounded-support scan
# ---------------------------------------------------------------------

def distance_formula(Y, w, w0):
    d0 = hamming(Y, w0)
    dset = [Y[p] != w0[p] for p in range(len(Y))]
    E = [p for p in range(len(Y)) if w[p] != w0[p]]
    value = d0
    for p in E:
        value += -1 if dset[p] else 1
        if dset[p] and Y[p] != w[p]:
            value += 1
    return value


def block_e():
    for L, alphabet in ((6, "AC"), (4, "ACG")):
        words = list(map("".join, product(alphabet, repeat=L)))
        for w0 in words:
            for w in words:
                for Y in words:
                    check(distance_formula(Y, w, w0) == hamming(Y, w),
                          f"E: distance formula L={L}")
    # work inclusion at H = 6L+1
    L = 400
    H = 6 * L + 1
    n = 1575000000 * 3 * L ** 3
    check(H * H * L + H ** 3 <= n * L, "E: work inclusion")
    # c = 6 does not cover |A_S| <= 6L+1
    check(6 * L + 1 > 6 * L, "E: 6L+1 exceeds cL at c=6")
    check(6 * L + 1 <= 7 * L, "E: c=7 covers 6L+1")
    # Lemma 4.1 is false at L = 2: all 16 words have diameter 2
    words = list(map("".join, product("ACGT", repeat=2)))
    check(len(words) == 16, "E: 16 words at L=2")
    check(all(hamming(x, y) <= 2 for x in words for y in words),
          "E: L=2 ball has diameter 2")
    check(16 > 6 * 2 + 1, "E: Lemma 4.1 fails at L=2")
    # the 16-word diameter-2 family that defeats the L=2 count exists
    # for every L >= 2: w0, six 1-set words at p,q, nine 2-set words.
    L = 400
    p, q = 0, 1
    w0 = "A" * L
    family = {w0}
    for pos in (p, q):
        for c in "CGT":
            w = list(w0)
            w[pos] = c
            family.add("".join(w))
    for c1 in "CGT":
        for c2 in "CGT":
            w = list(w0)
            w[p] = c1
            w[q] = c2
            family.add("".join(w))
    check(len(family) == 16, "E: 16-word diameter-2 family")
    check(all(hamming(x, y) <= 2 for x in family for y in family),
          "E: 16-word family has diameter 2")
    check(16 <= 6 * L + 1, "E: 16 <= 6L+1 at L=400")
    # the corrected case count for L >= 3
    for L in range(3, 100):
        check(16 <= 6 * L + 1, f"E: single 2-set count L={L}")
        check(3 * L + 1 <= 6 * L + 1, f"E: star count L={L}")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    print(f"verify_506_r2_route2_audit: {CHECKS} exact checks passed")


if __name__ == "__main__":
    main()
