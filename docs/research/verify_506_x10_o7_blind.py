#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o7-blind-506.md (#506, leaf O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Own code: no code shared with any other
506 verifier.  Peak memory is small (no table larger than 4^6).

The checks are grouped as in the note's Section 7:

  [A] N_tot(R,L) against brute-force shape enumeration;
  [B] the exact counting hypothesis, the 93^R chain, the order edge;
  [C] a prime in (2^{L-2},2^{L-1}) and the window-collision union bound;
  [D] the toy pigeonhole instance L = 16, R = 2;
  [E] max |union of q shapes| = min(L, 1+q(r-1));
  [F] the order-2 in-class pair AACACC/AACCAC at L = 4;
  [G] the boundary example AACC/ACAC at L = 3;
  [H] the reversal read-law identity q_{rev w}(y) = q_w(rev y);
  [I] K invertible, and the read law determines the L-spectrum;
  [J] mutations: each decision flips when one input is changed.

Run:  python3 verify_506_x10_o7_blind.py
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb

CHECKS = 0
ALPHABET = "ACGT"
Q = 4


def check(condition, message):
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1


# ---------------------------------------------------------------- read law

def K_matrix():
    return [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(Q)]
            for a in range(Q)]


def matmul(A, B):
    return [[sum((A[i][t] * B[t][j] for t in range(len(B))), Fraction(0))
             for j in range(len(B[0]))] for i in range(len(A))]


def read_law(word, L):
    """Exact law of one noisy read of length L from the circular word."""
    h = len(word)
    K = K_matrix()
    index = [ALPHABET.index(c) for c in word]
    law = {}
    for Y in product(range(Q), repeat=L):
        probability = Fraction(0)
        for i in range(h):
            term = Fraction(1)
            for j in range(L):
                term *= K[index[(i + j) % h]][Y[j]]
            probability += term
        law[Y] = probability / h
    return law


def spectrum(word, L):
    h = len(word)
    counts = {}
    for i in range(h):
        window = "".join(word[(i + j) % h] for j in range(L))
        counts[window] = counts.get(window, 0) + 1
    return counts


def rotations(word):
    h = len(word)
    return {"".join(word[(i + j) % h] for j in range(h)) for i in range(h)}


def shapes(L, R):
    out = []
    for size in range(1, R + 1):
        for rest in combinations(range(1, L), size - 1):
            out.append((0,) + rest)
    return out


def counts_at(word, J):
    h = len(word)
    counts = {}
    for i in range(h):
        pattern = "".join(word[(i + j) % h] for j in J)
        counts[pattern] = counts.get(pattern, 0) + 1
    return counts


def profile(word, J):
    h = len(word)
    return {p: Fraction(c, h) for p, c in counts_at(word, J).items()}


def N_tot(R, L):
    return sum(comb(L - 1, s - 1) * 4 ** s for s in range(1, min(R, L) + 1))


def hypothesis(L, R):
    return 2 ** (L - 1) >= L + (L - 1) * N_tot(R, L)


# ------------------------------------------------------------------- [A]

def block_A():
    for L in range(2, 10):
        for R in range(1, L + 1):
            brute = 0
            for size in range(1, R + 1):
                brute += len(list(combinations(range(1, L), size - 1))) * 4 ** size
            check(N_tot(R, L) == brute, "N_tot formula vs brute force at L=%d R=%d" % (L, R))
    for L in (8, 16, 32):
        check(all(N_tot(R, L) <= N_tot(R + 1, L) for R in range(1, L)),
              "N_tot is nondecreasing in R at L=%d" % L)
    # R beyond L adds no shape
    check(N_tot(10, 6) == N_tot(6, 6), "N_tot(R>L) == N_tot(L)")


# ------------------------------------------------------------------- [B]

def max_order(L):
    """Largest R with the exact counting hypothesis at L (None if R=1 fails)."""
    total = 0
    best = 0
    for R in range(1, L + 1):
        total += comb(L - 1, R - 1) * 4 ** R
        if 2 ** (L - 1) >= L + (L - 1) * total:
            best = R
        else:
            break
    return best


def block_B():
    for L in range(128, 4001):
        check(hypothesis(L, L // 8), "counting hypothesis at L=%d" % L)
    check(hypothesis(8, 1), "hypothesis holds at L=8, R=1 (exact)")
    check(hypothesis(16, 2), "hypothesis holds at L=16, R=2 (toy)")
    # chain constants
    check(93 ** 8 < 2 ** 53, "93^8 < 2^53")
    for L in list(range(128, 301)) + list(range(400, 4001, 97)):
        R = L // 8
        check(N_tot(R, L) <= R * 93 ** R, "N_tot <= R 93^R at L=%d" % L)
        check(2 ** (11 * L + 64) >= L ** 128, "2^(11L+64) >= L^128 at L=%d" % L)
        check(2048 * L ** 128 >= (L + 1) ** 128, "monotone step at L=%d" % L)
    # exact order edge (computed only; no proof beyond floor(L/8) is claimed)
    edges = {64: 10, 128: 21, 256: 43, 512: 86, 1024: 173}
    for L, expected in edges.items():
        check(max_order(L) == expected, "exact order edge at L=%d is %d" % (L, expected))
    # the edge check is informative: at L=128 order 32 fails
    check(not hypothesis(128, 32), "hypothesis fails at L=128, R=32")


# ------------------------------------------------------------------- [C]

def is_prime(m):
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def block_C():
    for L in range(8, 33):
        lo, hi = 2 ** (L - 2), 2 ** (L - 1)
        small = next(n for n in range(lo + 1, hi) if is_prime(n))
        large = next(n for n in range(hi - 1, lo, -1) if is_prime(n))
        for h in (small, large):
            check(h < hi and h > lo, "prime in the Bertrand interval at L=%d" % L)
            check(h * (h - 1) < 4 ** (L - 1), "window union bound at L=%d h=%d" % (L, h))
            # the count used by the pigeonhole at this h
            check(2 * (h * (h - 1) // 2) < 4 ** (L - 1), "2 C(h,2) < 4^(L-1)")


# ------------------------------------------------------------------- [D]

def block_D():
    L, R = 16, 2
    check(hypothesis(L, R), "toy hypothesis L=16 R=2")
    N = N_tot(R, L)
    check(N == 244, "N_tot(2,16) == 244")
    hmin, hmax = 2 ** (L - 2) + 1, 2 ** (L - 1) - 1
    check(hmin < hmax, "toy interval nonempty")
    check(4 ** hmin > 2 * hmin * (hmin + 1) ** N, "toy pigeonhole at h_min")
    check(4 ** hmax > 2 * hmax * (hmax + 1) ** N, "toy pigeonhole at h_max")


# ------------------------------------------------------------------- [E]

def block_E():
    for L in range(3, 7):
        all_shapes = [J for size in range(1, L + 1) for J in shapes(L, size)]
        for r in range(1, L + 1):
            allowed = [J for J in all_shapes if len(J) <= r]
            for q in range(1, 4):
                best = 0
                for tup in product(range(len(allowed)), repeat=q):
                    union = set()
                    for index in tup:
                        union |= set(allowed[index])
                    best = max(best, len(union))
                check(best == min(L, 1 + q * (r - 1)),
                      "union bound L=%d r=%d q=%d" % (L, r, q))


# ------------------------------------------------------------------- [F]

def block_F():
    S, G, L = "AACACC", "AACCAC", 4
    for J in shapes(L, 2):
        check(profile(S, J) == profile(G, J), "order-2 profile at %r" % (J,))
    check(spectrum(S, L) != spectrum(G, L), "4-spectra differ")
    for w in (S, G):
        h = len(w)
        fibre = [candidate for candidate in
                 ("".join(p) for p in product(ALPHABET, repeat=h))
                 if spectrum(candidate, L) == spectrum(w, L)]
        rots = rotations(w)
        check(len(fibre) == h and set(fibre) == rots,
              "singleton 4-spectrum fibre is the rotation class of %s" % w)
    qS, qG = read_law(S, L), read_law(G, L)
    tv = sum((abs(qS[y] - qG[y]) for y in qS), Fraction(0)) / 2
    check(tv == Fraction(85064, 151875), "exact read-law TV for the order-2 pair")


# ------------------------------------------------------------------- [G]

def joint_at(word, L, U):
    law = read_law(word, L)
    out = {}
    for y, p in law.items():
        key = tuple(y[j] for j in U)
        out[key] = out.get(key, Fraction(0)) + p
    return out


def block_G():
    S, G, L = "AACC", "ACAC", 3
    check(profile(S, (0,)) == profile(G, (0,)), "order-1 profile equal")
    for U in ((0,), (2,)):
        check(joint_at(S, L, U) == joint_at(G, L, U),
              "single-coordinate joint at %r equal" % (U,))
    jS, jG = joint_at(S, L, (0, 2)), joint_at(G, L, (0, 2))
    check(jS != jG, "two-coordinate joint at {0,2} differs")
    check(jS[(0, 0)] == Fraction(19, 1200), "Pr_S[AA at {0,2}] = 19/1200")
    check(jG[(0, 0)] == Fraction(65, 144), "Pr_g[AA at {0,2}] = 65/144")
    tv = sum((abs(jS[k] - jG[k]) for k in jS), Fraction(0)) / 2
    check(tv == Fraction(196, 225), "exact joint TV at {0,2}")


# ------------------------------------------------------------------- [H]

def block_H():
    w, L = "AACC", 3
    qw, qr = read_law(w, L), read_law(w[::-1], L)
    check(all(qr[y] == qw[y[::-1]] for y in qw),
          "reversal read-law identity q_{rev w}(y) = q_w(rev y)")


# ------------------------------------------------------------------- [I]

def block_I():
    K = K_matrix()
    # K = (1/60)(56 I + J), so K^{-1} = 15/14 I - 1/56 J
    M = [[Fraction(15, 14) - Fraction(1, 56) if i == j else Fraction(-1, 56)
          for j in range(Q)] for i in range(Q)]
    identity = [[Fraction(1) if i == j else Fraction(0) for j in range(Q)]
                for i in range(Q)]
    check(matmul(K, M) == identity, "K M = I exactly")
    for h in range(3, 6):
        words = ["".join(p) for p in product(ALPHABET, repeat=h)]
        by_q, by_d = {}, {}
        for w in words:
            qkey = tuple(sorted(read_law(w, 2).items()))
            by_q.setdefault(qkey, []).append(w)
            dkey = tuple(sorted(spectrum(w, 2).items()))
            by_d.setdefault(dkey, []).append(w)
        check(sorted(map(sorted, by_q.values())) == sorted(map(sorted, by_d.values())),
              "q partitions words exactly as D_2 does at h=%d" % h)
        # singleton-fibre classes are exactly the rotation classes
        for group in by_d.values():
            if len(group) == h:
                check(all(w in rotations(group[0]) for w in group),
                      "singleton fibre at h=%d is one rotation class" % h)


# ------------------------------------------------------------------- [J]

def block_J():
    # 1. binomial unimodality step: holds for R <= (L-1)/2, fails beyond
    L = 10
    check(all(comb(L - 1, s - 1) <= comb(L - 1, 4) for s in range(1, 6)),
          "unimodality step holds at R=5 <= (L-1)/2")
    check(comb(L - 1, 4) > comb(L - 1, 6),
          "unimodality step would fail at R=7 (mutation)")
    # 2. union bound: 1+q(r-1) is exact, 1+q*r is not
    L, r, q = 5, 2, 2
    allowed = [J for size in range(1, r + 1) for J in shapes(L, size)]
    best = max(len(set(allowed[a]) | set(allowed[b]))
               for a in range(len(allowed)) for b in range(len(allowed)))
    check(best == min(L, 1 + q * (r - 1)), "exact union maximum")
    check(min(L, 1 + q * r) != best, "the 1+q*r mutation is wrong")
    # 3. TV mutation: a pair with itself has TV 0; the real pair does not
    S, G, L = "AACACC", "AACCAC", 4
    qS, qG = read_law(S, L), read_law(G, L)
    tv_self = sum((abs(qS[y] - qS[y]) for y in qS), Fraction(0)) / 2
    tv_pair = sum((abs(qS[y] - qG[y]) for y in qS), Fraction(0)) / 2
    check(tv_self == 0 and tv_pair != 0, "TV mutation")
    # 4. boundary mutation: single coordinates equal, pair not
    check(joint_at("AACC", 3, (0,)) == joint_at("ACAC", 3, (0,)) and
          joint_at("AACC", 3, (0, 2)) != joint_at("ACAC", 3, (0, 2)),
          "span mutation at the boundary example")
    # 5. order mutation: the order-2 pair first differs at order 3
    check(any(profile(S, J) != profile(G, J) for J in shapes(L, 3)),
          "the order-2 pair is not order-3 blind")
    # 6. hypothesis mutation: R = L/8 holds, R = L/4 fails at L = 128
    check(hypothesis(128, 16) and not hypothesis(128, 32),
          "order-edge mutation at L=128")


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
    block_J()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
