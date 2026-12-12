#!/usr/bin/env python3
"""Independent exact checks for the audit of r2-sup-algorithm-506.md.

Standard library only; exact int/Fraction arithmetic; no floating point in
any assertion.  The search for the two explicit good words in Block F is a
seeded, deterministic scan of a fixed list; the words themselves are
hard-coded so the checks do not depend on the scan.

Blocks:
  A  channel constants at eps = 1/20, recomputed from the 4x4 matrix;
  B  the planted family L = 30m, h = 2^m (m >= 134): band inequalities,
     segment length, union bound, exact membership thresholds;
  C  superpolynomiality: the text's binomial chain on finite grids;
  D  exact per-pair collision probabilities of the modification lemma,
     computed by a Z4 union-find with potentials (independent of any
     enumeration), for small h > 4L;
  E  exhaustive Z4 enumeration at h = 9, L = 2, p = 4 (all 4^9 words);
  F  two explicit good Z4 words (h = 13, L = 3 and h = 17, L = 4) and the
     de Bruijn singleton argument on them;
  G  tiny brute-force spectrum-fibre checks over Z4;
  H  the superset-scope rounding inequalities for (SUP');
  I  the output-size exponent of (SUP') as a function of the radius r;
  J  the Bcap >= B algebra, and W_band subset H_gamma3 from the tiers.
"""

from __future__ import annotations

import collections
import itertools
from fractions import Fraction
from math import comb, factorial

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def circ(word: tuple[int, ...], start: int, length: int) -> tuple[int, ...]:
    h = len(word)
    return tuple(word[(start + j) % h] for j in range(length))


def hamming(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    return sum(x != y for x, y in zip(a, b))


# --------------------------------------------------------------------------
# A: channel constants
# --------------------------------------------------------------------------

def block_a() -> None:
    stay = Fraction(19, 20)
    switch = Fraction(1, 60)
    K = [[stay if a == b else switch for b in range(4)] for a in range(4)]
    for a in range(4):
        check(sum(K[a]) == 1, "A: row sums to 1")
    p_same = 1 - sum(K[0][z] ** 2 for z in range(4))
    check(p_same == Fraction(29, 300), "A: same-window coordinate differs 29/300")
    p_diff = 1 - sum(K[0][z] * K[1][z] for z in range(4))
    check(p_diff == Fraction(871, 900), "A: differing coordinate differs 871/900")
    check(p_diff - p_same == Fraction(196, 225), "A: separation 196/225")
    # mean read-pair distance for underlying Hamming distance d
    for d in range(0, 8):
        L = 12
        mean = (L - d) * p_same + d * p_diff
        check(mean == Fraction(29 * L, 300) + d * Fraction(196, 225),
              "A: pair-distance mean 29L/300 + 196d/225")
        # variance of the pair distance: sum of independent coordinate terms
        var = (L - d) * p_same * (1 - p_same) + d * p_diff * (1 - p_diff)
        check(var >= 0, "A: pair-distance variance nonnegative")
    hard_err = switch + Fraction(1, 2) * (2 * switch)
    check(hard_err == Fraction(1, 30), "A: distance-one hard-assignment error 1/30")
    # marginal letter law of a read from a merged distance-one pair
    marginal = [Fraction(1, 2) * (K[0][z] + K[1][z]) for z in range(4)]
    check(marginal == [Fraction(29, 60), Fraction(29, 60),
                       Fraction(1, 60), Fraction(1, 60)],
          "A: merged-cluster marginal (29/60,29/60,1/60,1/60)")


# --------------------------------------------------------------------------
# B: the planted family parameters
# --------------------------------------------------------------------------

def block_b() -> None:
    V = Fraction(3307, 3136)
    check(V > 1, "B: V > 1")
    check(3307 ** 15 > 2 * 3136 ** 15, "B: V^15 > 2")
    for m in range(134, 261):
        L = 30 * m
        h = 2 ** m
        check(h > 4 * L, "B: h > 4L (p+L < h)")
        check(5 * h >= 6 * L, "B: h >= 6L/5")
        check(h * 3136 ** (15 * m) < L * 3307 ** (15 * m),
              "B: h < L*V^{L/2} <= K(L)")
        check(Fraction(13 * L, 50) - 1 > 2, "B: outside H_gamma3 tier C")
        check(Fraction(2 * L, 5) - 1 > 2, "B: outside W_band")
        check((L - 1 + 2) // 3 == 10 * m, "B: ceil((L-1)/3) = 10m")
        bound = Fraction(2 ** (2 * m - 1)) * Fraction(1, 4 ** (10 * m))
        check(bound == Fraction(1, 2 ** (18 * m + 1)),
              "B: union bound (h^2/2)4^{-10m} = 2^{-18m-1}")
        check(bound <= Fraction(1, 2), "B: union bound <= 1/2")
        check(2 ** m >= m * m, "B: 2^m >= m^2")


# --------------------------------------------------------------------------
# C: superpolynomiality
# --------------------------------------------------------------------------

def block_c() -> None:
    for k in range(0, 7):
        for A0 in range(1, 6):
            # Smallest m >= 134 with 2^m > A0 (30m)^k (bounded search).
            m = 134
            while m < 2000 and 2 ** m <= A0 * (30 * m) ** k:
                m += 1
            check(m < 2000, "C: the inequality is reached")
            check(2 ** m > A0 * (30 * m) ** k, "C: 2^m > A0 (30m)^k")
            if m >= 2 * (k + 1):
                check(comb(m, k + 1) <= 2 ** m, "C: binom(m,k+1) <= 2^m")
                check(Fraction(comb(m, k + 1))
                      >= Fraction((m - k) ** (k + 1), factorial(k + 1)),
                      "C: binom(m,k+1) >= (m-k)^{k+1}/(k+1)!")
                check(Fraction((m - k) ** (k + 1), factorial(k + 1))
                      >= Fraction(m ** (k + 1),
                                 2 ** (k + 1) * factorial(k + 1)),
                      "C: (m-k)^{k+1} >= (m/2)^{k+1}")
            # The text threshold is checked when it is small enough.
            threshold = A0 * 30 ** k * 2 ** (k + 1) * factorial(k + 1)
            if threshold <= 2000:
                check(2 ** (threshold + 1) > A0 * (30 * (threshold + 1)) ** k,
                      "C: the text threshold is sufficient in this case")


# --------------------------------------------------------------------------
# D: exact per-pair collision probabilities by Z4 union-find
# --------------------------------------------------------------------------

def collision_probability(h: int, L: int, p: int, s: int, t: int) -> Fraction:
    """Pr_X[(L-1)-mers of Y at s and t are equal], exactly, over (Z4)^h."""
    def phi(x: int) -> int:
        return x - p if p <= x < p + L else x

    def c(x: int) -> int:
        return 1 if x in (p, p + L - 1) else 0

    parent: dict[int, int] = {}
    pot: dict[int, int] = {}

    def find(x: int) -> tuple[int, int]:
        if x not in parent:
            parent[x] = x
            pot[x] = 0
            return x, 0
        if parent[x] == x:
            return x, 0
        root, d = find(parent[x])
        parent[x] = root
        pot[x] = (pot[x] + d) % 4
        return root, pot[x]

    vertices: set[int] = set()
    for j in range(L - 1):
        u = phi(s + j)
        v = phi(t + j)
        w = (c(s + j) - c(t + j)) % 4
        vertices.add(u)
        vertices.add(v)
        ru, du = find(u)
        rv, dv = find(v)
        if ru == rv:
            if (du - dv - w) % 4 != 0:
                return Fraction(0)
        else:
            parent[ru] = rv
            pot[ru] = (w + dv - du) % 4
    roots = {find(x)[0] for x in vertices}
    return Fraction(4) ** (len(roots) - len(vertices))


def block_d() -> None:
    for (h, L) in [(13, 3), (17, 4), (21, 5), (25, 6), (33, 8)]:
        p = 2 * L
        check(h > 4 * L, "D: h > 4L")
        ell = (L - 1 + 2) // 3
        bound = Fraction(1, 4 ** ell)
        for s in range(h):
            for t in range(s + 1, h):
                check(collision_probability(h, L, p, s, t) <= bound,
                      f"D: pair ({s},{t}) collision probability <= 4^-ell")
        for s in range(L):
            check(collision_probability(h, L, p, s, s + p) == 0,
                  "D: copy-aligned pair has probability 0")


# --------------------------------------------------------------------------
# E: exhaustive Z4 analogue at h = 9, L = 2, p = 4
# --------------------------------------------------------------------------

def block_e() -> None:
    h, L, p = 9, 2, 4
    pair_counts: collections.Counter[tuple[int, int]] = collections.Counter()
    planted_ok = True
    total = 0
    for X in itertools.product(range(4), repeat=h):
        Y = list(X)
        for x in range(p, p + L):
            Y[x] = X[x - p]
        Y[p] = (X[0] + 1) % 4
        Y[p + L - 1] = (X[L - 1] + 1) % 4
        Yt = tuple(Y)
        total += 1
        if hamming(circ(Yt, 0, L), circ(Yt, p, L)) != 2:
            planted_ok = False
        subs = [circ(Yt, s, L - 1) for s in range(h)]
        by_sub: dict[tuple[int, ...], list[int]] = {}
        for s, sub in enumerate(subs):
            by_sub.setdefault(sub, []).append(s)
        for starts in by_sub.values():
            for i in range(len(starts)):
                for j in range(i + 1, len(starts)):
                    pair_counts[(starts[i], starts[j])] += 1
    check(total == 4 ** h, "E: enumerated all 4^9 base words")
    check(planted_ok, "E: planted windows at distance exactly 2 for every word")
    bound = Fraction(1, 4 ** ((L - 1 + 2) // 3))
    for s in range(h):
        for t in range(s + 1, h):
            check(Fraction(pair_counts.get((s, t), 0), total) <= bound,
                  f"E: pair ({s},{t}) frequency <= 4^-ell")
    for s in range(L):
        check(pair_counts.get((s, s + p), 0) == 0,
              "E: copy-aligned pair frequency 0")


# --------------------------------------------------------------------------
# F: explicit good words and the de Bruijn singleton argument
# --------------------------------------------------------------------------

GOOD_WORDS = [
    (13, 3, (3, 2, 1, 0, 0, 3, 0, 2, 2, 0, 1, 1, 3)),
    (17, 4, (1, 1, 3, 3, 2, 3, 2, 2, 2, 1, 3, 0, 3, 0, 1, 0, 1)),
]


def block_f() -> None:
    for (h, L, Y) in GOOD_WORDS:
        p = 2 * L
        check(len(Y) == h, "F: word length h")
        check(h > 4 * L, "F: h > 4L")
        subs = [circ(Y, s, L - 1) for s in range(h)]
        check(len(set(subs)) == h, "F: all (L-1)-mers distinct")
        wins = [circ(Y, s, L) for s in range(h)]
        check(len(set(wins)) == h, "F: all L-windows distinct")
        check(hamming(circ(Y, 0, L), circ(Y, p, L)) == 2,
              "F: planted pair at distance exactly 2")
        dmin = min(hamming(wins[s], wins[t])
                   for s in range(h) for t in range(s + 1, h))
        check(dmin <= 2, "F: dmin <= 2")
        check(all(tuple(Y[(i + d) % h] for i in range(h)) != Y
                  for d in range(1, h)), "F: primitive")
        # de Bruijn graph: vertices (L-1)-mers, edges L-windows; each
        # vertex occurs once, so indegree = outdegree = 1; follow the cycle.
        succ = {circ(Y, s, L - 1): circ(Y, s + 1, L - 1) for s in range(h)}
        start = circ(Y, 0, L - 1)
        seen = 0
        v = start
        for _ in range(h):
            v = succ[v]
            seen += 1
        check(v == start and seen == h, "F: de Bruijn graph is one cycle")


# --------------------------------------------------------------------------
# G: tiny brute-force spectrum fibres over Z4
# --------------------------------------------------------------------------

def block_g() -> None:
    for (w, L) in [((0, 1, 2, 3), 2), ((0, 0, 1, 2, 3), 3)]:
        h = len(w)
        spectrum = collections.Counter(circ(w, s, L) for s in range(h))
        rotations = {w[i:] + w[:i] for i in range(h)}
        matches = []
        for t in itertools.product(range(4), repeat=h):
            if collections.Counter(circ(t, s, L) for s in range(h)) == spectrum:
                matches.append(t)
        check(len(matches) == h, "G: exactly h words share the spectrum")
        check(all(t in rotations for t in matches),
              "G: every same-spectrum word is a rotation")
        check(len(set(circ(w, s, L - 1) for s in range(h))) == h,
              "G: all (L-1)-mers distinct in the tiny example")


# --------------------------------------------------------------------------
# H: the superset-scope rounding inequalities
# --------------------------------------------------------------------------

def block_h() -> None:
    for h in [2, 3, 5, 10, 4020]:
        for ratio in [Fraction(1), Fraction(5, 4), Fraction(2), Fraction(10)]:
            Bcap = ratio * h
            check(Fraction(1, 8 * Bcap) < Fraction(1, 2),
                  "H: spurious weight rounds to 0")
            check(Fraction(1, h) - Fraction(1, 8 * Bcap)
                  >= Fraction(1, 2 * Bcap),
                  "H: rejection margin survives the superset")


# --------------------------------------------------------------------------
# I: the output-size exponent of (SUP')
# --------------------------------------------------------------------------

def block_i() -> None:
    # At the promise scale nL = C c_B L^4 u (B = L), |Ahat| is at most
    # (nL/u)^{1/4} L^r, so |Ahat|/(nL) is proportional to L^{r-3}.
    for r in range(0, 7):
        ratio_5 = (Fraction(10 ** (5 * (r - 3))) if r >= 3
                   else Fraction(1, 10 ** (5 * (3 - r))))
        ratio_6 = (Fraction(10 ** (6 * (r - 3))) if r >= 3
                   else Fraction(1, 10 ** (6 * (3 - r))))
        if r <= 3:
            check(ratio_5 <= 1 and ratio_6 <= 1,
                  "I: r <= 3 keeps the output O(nL)")
            check(ratio_6 <= ratio_5, "I: r <= 3 ratio does not grow")
        else:
            check(ratio_6 > ratio_5 > 1,
                  "I: r >= 4 ratio grows with L")


# --------------------------------------------------------------------------
# J: Bcap >= B, and W_band subset H_gamma3
# --------------------------------------------------------------------------

def block_j() -> None:
    cB = Fraction(1, 52500)
    for u in [3, 10, 100]:
        for Gamma in [Fraction(1), Fraction(10), Fraction(100)]:
            for C in [Fraction(10 ** 13), Fraction(10 ** 15)]:
                if Gamma <= C * cB * u:
                    B = 1000
                    nL = C * cB * B ** 4 * u ** 2  # n = C cB B^4 u / L
                    check(Gamma * B ** 4 * u <= nL,
                          "J: Bcap >= B when Gamma <= C cB u")
    # W_band subset H_gamma3 from the tier thresholds 2/5 > 8/25 > 29/100 > 13/50
    check(Fraction(2, 5) > Fraction(8, 25), "J: 2/5 > 8/25")
    check(Fraction(8, 25) > Fraction(29, 100), "J: 8/25 > 29/100")
    check(Fraction(29, 100) > Fraction(13, 50), "J: 29/100 > 13/50")
    for L in [400, 999, 1000, 3999, 4000, 4020, 10 ** 6]:
        tier = (Fraction(8 * L, 25) - 1 if L < 1000 else
                Fraction(29 * L, 100) - 1 if L < 4000 else
                Fraction(13 * L, 50) - 1)
        check(Fraction(2 * L, 5) - 1 >= tier,
              "J: W_band threshold above the H_gamma3 tier")


def main() -> int:
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    block_j()
    print(f"OK: {CHECKS} exact checks passed (r2-sup-algorithm-audit-506)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
