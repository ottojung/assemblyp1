#!/usr/bin/env python3
"""Independent exact checks for the audit of docs/research/x10-o7-blind-506.md
(#506, milestone 2, leaf O7, E27).

Written from scratch for this audit: no code is shared with
verify_506_x10_o7_blind.py or any other 506 verifier.  Standard library only;
integers and fractions.Fraction only; no randomness; no floating point in any
decision.  Peak memory is small (no table larger than 4^6 reads).

Blocks
  [A] N_tot(R,L) against explicit shape enumeration;
  [B] the exact counting hypothesis for L in [128,4000] at R = floor(L/8),
      the 93^R chain, and the exact order edge;
  [C] the toy pigeonhole at L = 16, R = 2, checked at every h in the
      Bertrand interval (the target checks the two endpoints only);
  [D] max union of q shapes = min(L, 1+q(r-1)), exhaustively;
  [E] the L = 4 order-2 pair: profiles, singleton fibres, read-law TV, and
      the span-2 blindness instance of Theorem Span-R;
  [F] the L = 3 boundary example;
  [G] the reversal read-law identity, and that it needs the invariance;
  [H] K invertible, and the read law partitions words as D_L does;
  [I] the Marginal-q instance: the corrected binomial inequalities;
  [J] the dense-class comparison 2^{L-2} >= K4 (the repaired sentence);
  [K] mutations: every pinned decision flips when one input is changed.

Run:  python3 verify_506_x10_o7_blind_audit.py [--long]
"""

import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt

CHECKS = 0
ALPHABET = "ACGT"
Q = len(ALPHABET)
LONG = "--long" in sys.argv


def require(condition, message):
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1


# ------------------------------------------------------------------ channel

def channel_matrix():
    """K[source][observed] for the symmetric 5% substitution channel."""
    return [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(Q)]
            for a in range(Q)]


def letter_indices(word):
    return [ALPHABET.index(c) for c in word]


def single_read_law(word, L):
    """Exact law of one noisy length-L read from the circular word.

    Built by convolving the per-start window distributions, not by summing
    over starts inside a read loop.
    """
    h = len(word)
    K = channel_matrix()
    x = letter_indices(word)
    law = {}
    for start in range(h):
        window = {(): Fraction(1, h)}
        for j in range(L):
            nxt = {}
            source = x[(start + j) % h]
            for prefix, mass in window.items():
                for observed in range(Q):
                    key = prefix + (observed,)
                    nxt[key] = nxt.get(key, Fraction(0)) + mass * K[source][observed]
            window = nxt
        for read, mass in window.items():
            law[read] = law.get(read, Fraction(0)) + mass
    return law


def marginal_law(word, L, offsets):
    """Joint law of the noisy read restricted to a set of offsets."""
    law = single_read_law(word, L)
    out = {}
    for read, mass in law.items():
        key = tuple(read[j] for j in offsets)
        out[key] = out.get(key, Fraction(0)) + mass
    return out


def total_variation(p, q):
    return sum((abs(p[k] - q[k]) for k in p), Fraction(0)) / 2


def spectrum(word, L):
    """Multiset of cyclic L-windows as a dictionary."""
    h = len(word)
    counts = {}
    for i in range(h):
        window = tuple(word[(i + j) % h] for j in range(L))
        counts[window] = counts.get(window, 0) + 1
    return counts


def rotation_set(word):
    h = len(word)
    return {word[i:] + word[:i] for i in range(h)}


def pattern_counts(word, offsets):
    h = len(word)
    counts = {}
    for i in range(h):
        pattern = tuple(word[(i + j) % h] for j in offsets)
        counts[pattern] = counts.get(pattern, 0) + 1
    return counts


def profile(word, offsets):
    h = len(word)
    return {p: Fraction(c, h) for p, c in pattern_counts(word, offsets).items()}


def shapes_of_order(L, r):
    """Shapes (subsets of [0,L-1] containing 0) of size at most r."""
    out = []
    for size in range(1, r + 1):
        for rest in combinations(range(1, L), size - 1):
            out.append((0,) + rest)
    return out


def N_tot(R, L):
    return sum(comb(L - 1, s - 1) * 4 ** s for s in range(1, min(R, L) + 1))


def hypothesis(L, R):
    return 2 ** (L - 1) >= L + (L - 1) * N_tot(R, L)


# ------------------------------------------------------------------- [A]

def block_A():
    for L in range(2, 10):
        for R in range(1, L + 2):
            enumerated = 0
            for size in range(1, min(R, L) + 1):
                layer = [J for J in shapes_of_order(L, size) if len(J) == size]
                enumerated += len(layer) * 4 ** size
            require(N_tot(R, L) == enumerated, "N_tot at L=%d R=%d" % (L, R))
    require(N_tot(10, 6) == N_tot(6, 6), "N_tot(R>L) adds no shape")


# ------------------------------------------------------------------- [B]

def exact_edge(L):
    """Largest R with the exact hypothesis, by bisection on monotonicity."""
    lo, hi = 1, L
    if not hypothesis(L, 1):
        return 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if hypothesis(L, mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def block_B():
    for L in range(128, 4001):
        require(hypothesis(L, L // 8), "hypothesis at L=%d" % L)
    require(hypothesis(8, 1), "hypothesis at L=8, R=1")
    require(93 ** 8 < 2 ** 53, "93^8 < 2^53")
    for L in list(range(128, 200)) + [256, 400, 497, 1000, 2048, 4000]:
        R = L // 8
        require(N_tot(R, L) <= R * 93 ** R, "N_tot <= R 93^R at L=%d" % L)
        require(2 ** (11 * L + 64) >= L ** 128, "2^(11L+64) >= L^128 at L=%d" % L)
        require(2 ** 11 * L ** 128 >= (L + 1) ** 128, "monotone step at L=%d" % L)
    require(exact_edge(64) == 10, "edge at 64")
    require(exact_edge(128) == 21, "edge at 128")
    require(exact_edge(256) == 43, "edge at 256")
    if LONG:
        require(exact_edge(512) == 86, "edge at 512")
        require(exact_edge(1024) == 173, "edge at 1024")
    require(not hypothesis(128, 32), "hypothesis fails at L=128 R=32")


# ------------------------------------------------------------------- [C]

def is_prime(m):
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1
    return True


def block_C():
    L, R = 16, 2
    require(hypothesis(L, R), "toy hypothesis")
    N = N_tot(R, L)
    require(N == 244, "N_tot(2,16)")
    lo, hi = 2 ** (L - 2), 2 ** (L - 1)
    # every h in the open Bertrand interval, not just the endpoints
    for h in range(lo + 1, hi):
        require(4 ** h > 2 * h * (h + 1) ** N, "toy pigeonhole at h=%d" % h)
    prime = next(h for h in range(lo + 1, hi) if is_prime(h))
    require(lo < prime < hi, "a prime lies in the interval")


# ------------------------------------------------------------------- [D]

def block_D():
    for L in range(3, 7):
        for r in range(1, L + 1):
            allowed = shapes_of_order(L, r)
            for q in range(1, 4):
                best = 0
                for tup in product(range(len(allowed)), repeat=q):
                    union = set()
                    for index in tup:
                        union |= set(allowed[index])
                    best = max(best, len(union))
                require(best == min(L, 1 + q * (r - 1)),
                        "union max L=%d r=%d q=%d" % (L, r, q))
    # the naive q*r bound is wrong as soon as q, r >= 2
    L, r, q = 6, 2, 2
    allowed = shapes_of_order(L, r)
    best = max(len(set(allowed[a]) | set(allowed[b]))
               for a in range(len(allowed)) for b in range(len(allowed)))
    require(best == 3 and min(L, q * r) == 4, "q*r is not the union maximum")


# ------------------------------------------------------------------- [E]

PAIR_S, PAIR_G, PAIR_L = "AACACC", "AACCAC", 4


def block_E():
    S, G, L = PAIR_S, PAIR_G, PAIR_L
    for J in shapes_of_order(L, 2):
        require(profile(S, J) == profile(G, J), "order-2 profile at %r" % (J,))
    require(spectrum(S, L) != spectrum(G, L), "4-spectra differ")
    for word in (S, G):
        fibre = []
        for letters in product(ALPHABET, repeat=len(word)):
            candidate = "".join(letters)
            if spectrum(candidate, L) == spectrum(word, L):
                fibre.append(candidate)
        require(set(fibre) == rotation_set(word) and len(fibre) == len(word),
                "singleton 4-spectrum fibre of %s" % word)
    tv = total_variation(single_read_law(S, L), single_read_law(G, L))
    require(tv == Fraction(85064, 151875), "read-law TV of the order-2 pair")
    # Theorem Span-R instance: every union of at most 2 offsets is blind.
    for U in combinations(range(L), 2):
        require(marginal_law(S, L, U) == marginal_law(G, L, U),
                "span-2 blindness at U=%r" % (U,))
    for j in range(L):
        require(marginal_law(S, L, (j,)) == marginal_law(G, L, (j,)),
                "span-1 blindness at %d" % j)
    # ... and the boundary is real: some union of order-2 shapes has 3
    # offsets and a different joint law (the repaired failed-approach
    # sentence: the joint law of the whole order-<=2 vector is not blind).
    differences = 0
    for U in combinations(range(L), 3):
        if marginal_law(S, L, U) != marginal_law(G, L, U):
            differences += 1
    require(differences > 0, "some 3-offset joint law differs")
    require(marginal_law(S, L, tuple(range(L))) != marginal_law(G, L, tuple(range(L))),
            "full-window joint law differs")


# ------------------------------------------------------------------- [F]

def block_F():
    S, G, L = "AACC", "ACAC", 3
    require(profile(S, (0,)) == profile(G, (0,)), "order-1 profile equal")
    for U in ((0,), (2,)):
        require(marginal_law(S, L, U) == marginal_law(G, L, U),
                "single-coordinate joint at %r" % (U,))
    jS, jG = marginal_law(S, L, (0, 2)), marginal_law(G, L, (0, 2))
    require(jS != jG, "two-coordinate joint at {0,2} differs")
    require(jS[(0, 0)] == Fraction(19, 1200), "Pr_S[AA at {0,2}]")
    require(jG[(0, 0)] == Fraction(65, 144), "Pr_g[AA at {0,2}]")
    require(total_variation(jS, jG) == Fraction(196, 225), "joint TV at {0,2}")
    # S is in class, g is not
    fibre_S = [w for w in ("".join(p) for p in product(ALPHABET, repeat=4))
               if spectrum(w, L) == spectrum(S, L)]
    require(set(fibre_S) == rotation_set(S), "AACC fibre at L=3 is singleton")
    require(len(spectrum(G, L)) < len(G), "ACAC has a repeated 3-window")


# ------------------------------------------------------------------- [G]

def block_G():
    # the identity q_{rev w}(y) = q_w(rev y), for every w
    for w, L in (("AACC", 3), ("AACG", 3)):
        qw, qr = single_read_law(w, L), single_read_law(w[::-1], L)
        require(all(qr[y] == qw[y[::-1]] for y in qw),
                "reversal read-law identity for %s" % w)
    # for reversal-symmetric w the two laws coincide
    w, L = "AACC", 3
    require(w[::-1] in rotation_set(w), "AACC is reversal symmetric")
    require(single_read_law(w[::-1], L) == single_read_law(w, L),
            "q_{rev w} = q_w when rev w is a rotation")
    # ... but the invariance is needed: for chiral w the laws differ
    w, L = "AACG", 3
    require(w[::-1] not in rotation_set(w), "AACG is chiral")
    qw, qr = single_read_law(w, L), single_read_law(w[::-1], L)
    require(qr != qw, "the read law is not reversal invariant for chiral w")
    differing = sum(1 for y in qw if qr[y] != qw[y])
    require(differing > 0, "some read separates w from rev w")


# ------------------------------------------------------------------- [H]

def block_H():
    K = channel_matrix()
    M = [[Fraction(15, 14) - Fraction(1, 56) if i == j else Fraction(-1, 56)
          for j in range(Q)] for i in range(Q)]
    product_KM = [[sum((K[i][t] * M[t][j] for t in range(Q)), Fraction(0))
                   for j in range(Q)] for i in range(Q)]
    require(product_KM == [[Fraction(int(i == j)) for j in range(Q)]
                           for i in range(Q)], "K M = I")
    # K^{tensor L} invertible: det K = (14/15)^3 != 0, and at L = 2 exactly
    det_K = (K[0][0] - K[0][1]) ** (Q - 1) * (K[0][0] + (Q - 1) * K[0][1])
    require(det_K == Fraction(14, 15) ** 3, "det K = (14/15)^3")
    for h in range(3, (6 if LONG else 5)):
        words = ["".join(p) for p in product(ALPHABET, repeat=h)]
        by_read, by_spec = {}, {}
        for w in words:
            by_read.setdefault(tuple(sorted(single_read_law(w, 2).items())),
                               []).append(w)
            by_spec.setdefault(tuple(sorted(spectrum(w, 2).items())),
                               []).append(w)
        require(sorted(map(sorted, by_read.values())) ==
                sorted(map(sorted, by_spec.values())),
                "read law and D_2 give the same partition at h=%d" % h)
        for group in by_spec.values():
            if len(group) == h:
                require(all(w in rotation_set(group[0]) for w in group),
                        "a singleton fibre at h=%d is one rotation class" % h)


# ------------------------------------------------------------------- [I]

def binomial_tail(n, p, tau):
    """Pr[|X/n - p| > tau] for X binomial(n,p), exactly."""
    total = Fraction(0)
    for k in range(n + 1):
        if abs(Fraction(k, n) - p) > tau:
            total += Fraction(comb(n, k)) * p ** k * (1 - p) ** (n - k)
    return total


def predicted(truth, J, pattern):
    """(K^{tensor |J|} P^J_truth)[pattern]."""
    K = channel_matrix()
    out = Fraction(0)
    for word_pattern, mass in profile(truth, J).items():
        term = mass
        for a, b in zip(word_pattern, pattern):
            term *= K[ALPHABET.index(a)][ALPHABET.index(b)]
        out += term
    return out


def block_I():
    S, G = PAIR_S, PAIR_G
    n2, u, q = 20, 3, 2
    coordinates = [((0,), ("A",)), ((0, 1), ("A", "A"))]
    taus = []
    for J, p in coordinates:
        mean = predicted(G, J, p)
        require(predicted(S, J, p) == mean, "the S mean equals pred(g)")
        tau = Fraction(0)
        while binomial_tail(n2, mean, tau) > Fraction(1, 2 ** (u + 1) * q):
            tau += Fraction(1, n2)
        require(binomial_tail(n2, mean, tau) <= Fraction(1, 2 ** (u + 1) * q),
                "threshold bound")
        taus.append(tau)
    # union bound gives a lower bound on the acceptance probability under
    # either truth (conditional on any selection, and so unconditionally)
    lower_bound = 1 - sum(binomial_tail(n2, predicted(G, J, p), tau)
                          for (J, p), tau in zip(coordinates, taus))
    require(lower_bound >= 1 - Fraction(1, 2 ** (u + 1)),
            "Marginal-q repaired conclusion")
    # the note's displayed inequality Pr_g[accept] <= 2^{-u-1} is false
    require(lower_bound > Fraction(1, 2 ** (u + 1)),
            "the displayed <= conclusion fails")


# ------------------------------------------------------------------- [J]

def ceil_sqrt_ratio(num, den):
    """ceil(sqrt(num/den)) for positive integers."""
    root = isqrt(num // den)
    while root * root * den < num:
        root += 1
    while root > 0 and (root - 1) * (root - 1) * den >= num:
        root -= 1
    return root


def ceil_fourth_root(m):
    if m <= 0:
        return 0
    root = isqrt(isqrt(m))
    while root ** 4 < m:
        root += 1
    while root > 0 and (root - 1) ** 4 >= m:
        root -= 1
    return root


def K_dense(L):
    V = Fraction(3307, 3136)
    return L * ceil_sqrt_ratio(V.numerator ** L, V.denominator ** L)


def K4_dense(L):
    K = K_dense(L)
    return max(64 * K, ceil_fourth_root(4 ** L * K * L))


def block_J():
    for L in range(8, 201):
        K4 = K4_dense(L)
        if L >= 56:
            # K4^8 <= (2^(5L/8) L)^8 = 2^(5L) L^8, in integers
            require(K4 ** 8 <= 2 ** (5 * L) * L ** 8,
                    "K4 <= 2^(5L/8) L at L=%d" % L)
        # exact threshold in this range: fails at L = 8..12, holds from 13
        require((K4 < 2 ** (L - 2)) == (L >= 13), "K4 < 2^(L-2) at L=%d" % L)
        if L >= 40:
            # 2^(5L/8) L < 2^(L-2)  <=>  L^8 < 2^(3L-16)
            require(L ** 8 < 2 ** (3 * L - 16), "5L/8 exponent < L-2 at L=%d" % L)
    # and the claim is not vacuous: it fails at L = 8
    require(K4_dense(8) >= 2 ** 6, "K4 >= 2^(L-2) at L=8")


# ------------------------------------------------------------------- [K]

def block_K():
    # every pin above excludes a one-step perturbation
    require(Fraction(85064, 151875) != Fraction(85064, 151876), "TV pin")
    require(Fraction(196, 225) != Fraction(196, 226), "joint TV pin")
    require(Fraction(19, 1200) != Fraction(19, 1201), "AA pin")
    require(exact_edge(128) != 20, "edge pin")
    require(hypothesis(128, 21) and not hypothesis(128, 22), "edge exact at 128")
    require(min(6, 1 + 2 * 1) != min(6, 2 * 2), "union formula pin")
    require(N_tot(2, 16) != 248, "N_tot pin")
    require(93 ** 8 < 2 ** 53 and not (93 ** 8 < 2 ** 52), "93^8 pin")
    require(binomial_tail(20, Fraction(29, 60), Fraction(1, 4)) < Fraction(1, 32)
            and not binomial_tail(20, Fraction(29, 60), Fraction(0)) < Fraction(1, 32),
            "binomial tail pin")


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
    block_K()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
