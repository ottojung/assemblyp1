#!/usr/bin/env python3
"""Independent finite checks for the count-one witness profile audit (#506).

This script was written by the auditor, not by the note's author.  It uses
exact integer/Fraction arithmetic only and re-derives the bounded claims of
docs/research/count-one-witness-profiles-506.md with independent code:

* the 5% channel constants and the placement-average variance bound;
* the de Bruijn obstruction on independently constructed de Bruijn cycles,
  including the pattern-count identity, absence of short count-one patterns,
  primitivity and singleton spectra on exhaustive small instances;
* the dense-prefix arithmetic for the de Bruijn truth G=4^(L-1);
* the profile-search test interval with a budget-derived ceiling U>=G;
* finite evidence for degree-2 count-one pairs in the near-full sparse
  Bernoulli family;
* reciprocal rounding.

It is finite evidence, not a proof and not an end-to-end noisy simulation.
"""

from fractions import Fraction
from itertools import product, combinations
from collections import Counter
import math


# ---------------------------------------------------------------- channel

K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
     for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
     for a in range(4)]
V = Fraction(3307, 3136)
U = Fraction(59, 3136)
ALPHA = Fraction(59, 56)


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def check_channel(checks):
    for a in range(4):
        for b in range(4):
            assert sum(K[a][c] * M[c][b] for c in range(4)) == (1 if a == b else 0)
            checks["channel_inverse"] += 1
    v = sum(K[0][y] * M[0][y] ** 2 for y in range(4))
    u = sum(K[0][y] * M[1][y] ** 2 for y in range(4))
    assert v == V and u == U
    assert ALPHA ** 2 > V > 1 > U
    checks["channel_constants"] += 1


# ------------------------------------------------------- de Bruijn cycles

def debruijn_euler(sigma, k):
    """A cyclic de Bruijn sequence of order k via Hierholzer (independent code)."""
    if k == 1:
        return list(range(sigma))
    vertices = list(product(range(sigma), repeat=k - 1))
    adj = {v: [v[1:] + (a,) for a in range(sigma)] for v in vertices}
    start = vertices[0]
    stack = [start]
    circuit = []
    while stack:
        v = stack[-1]
        if adj[v]:
            w = adj[v].pop()
            stack.append(w)
        else:
            circuit.append(stack.pop())
    circuit.reverse()
    # circuit has sigma^k + 1 vertices; the edge labels are the last letters
    seq = [e[-1] for e in circuit[1:]]
    assert len(seq) == sigma ** k
    return seq


def canon(s):
    h = len(s)
    return min(tuple(s[(i + j) % h] for j in range(h)) for i in range(h))


def spectrum(s, L):
    h = len(s)
    return tuple(sorted(Counter(tuple(s[(i + j) % h] for j in range(L))
                                for i in range(h)).items()))


def primitive(s):
    h = len(s)
    return not any(h % p == 0 and all(s[i] == s[i % p] for i in range(h))
                   for p in range(1, h))


def pattern_count(s, offsets, letters):
    h = len(s)
    return sum(1 for i in range(h)
               if all(s[(i + d) % h] == a for d, a in zip(offsets, letters)))


def check_debruijn(checks):
    cases = [(2, 3), (2, 4), (3, 2), (4, 2), (2, 2), (3, 1)]
    for sigma, k in cases:
        seq = debruijn_euler(sigma, k)
        G = sigma ** k
        L = k + 1
        assert len(seq) == G
        kmers = Counter(tuple(seq[(i + j) % G] for j in range(k)) for i in range(G))
        lmers = Counter(tuple(seq[(i + j) % G] for j in range(L)) for i in range(G))
        assert len(kmers) == G and max(kmers.values()) == 1
        assert len(lmers) == G and max(lmers.values()) == 1
        assert primitive(seq)
        letters = Counter(seq)
        assert len(letters) == sigma and set(letters.values()) == {sigma ** (k - 1)}
        checks["debruijn_structure"] += 1

        for r in range(1, min(k, 4) + 1):
            for offsets in combinations(range(k), r):
                for chosen in product(range(sigma), repeat=r):
                    c = pattern_count(seq, offsets, chosen)
                    assert c == sigma ** (k - r), (sigma, k, offsets, chosen, c)
                    checks["debruijn_pattern_counts"] += 1

        # no count-one pattern of degree < k and span < k
        for r in range(1, k):
            for offsets in combinations(range(k), r):
                for chosen in product(range(sigma), repeat=r):
                    assert pattern_count(seq, offsets, chosen) > 1
                    checks["debruijn_no_short_count_one"] += 1

        # span <= L-2 = k-1 forces degree >= L-1 in the DNA case
        if sigma == 4:
            for r in range(1, k + 1):
                for offsets in combinations(range(k), r):
                    for chosen in product(range(sigma), repeat=r):
                        assert pattern_count(seq, offsets, chosen) >= 1
                        if pattern_count(seq, offsets, chosen) == 1:
                            assert r == k


def check_singleton_spectra(checks):
    # exhaustive small instances, independent of the note's verifier
    for sigma, k in [(2, 3), (2, 4), (3, 2)]:
        seq = debruijn_euler(sigma, k)
        G = sigma ** k
        L = k + 1
        groups = Counter()
        for s in product(range(sigma), repeat=G):
            groups[(spectrum(s, L), canon(s))] += 1
        spec = spectrum(seq, L)
        classes = {c for (sp, c) in groups if sp == spec}
        assert len(classes) == 1, (sigma, k, len(classes))
        checks["singleton_exhaustive_cases"] += 1
        checks["singleton_exhaustive_words"] += sigma ** G


# ---------------------------------------------- placement variance bound

def check_variance_bound(checks):
    # small exact noisy enumeration: circular truths of length 4 with L=2,3
    truths = [[0, 1, 2, 3], [0, 0, 1, 1], [0, 1, 0, 1]]
    for seq in truths:
        G = len(seq)
        for L in (2, 3):
            if L > G:
                continue
            reads = list(product(range(4), repeat=L))
            law = {}
            for y in reads:
                law[y] = sum(Fraction(1, G)
                             * prod(K[seq[(s + i) % G]][y[i]] for i in range(L))
                             for s in range(G))
            assert sum(law.values()) == 1
            for r in (1, 2):
                for offsets in combinations(range(L), r):
                    for chosen in product(range(4), repeat=r):
                        c = pattern_count(seq, offsets, chosen)
                        if c != 1:
                            continue
                        X = {y: prod(M[chosen[i]][y[offsets[i]]]
                                    for i in range(r)) for y in reads}
                        mean = sum(law[y] * X[y] for y in reads)
                        second = sum(law[y] * X[y] ** 2 for y in reads)
                        var = second - mean ** 2
                        d = offsets[-1] - offsets[0]
                        m = L - d
                        bound = (r ** 2 * ALPHA ** (2 * r) / m
                                 + Fraction(1, m ** 2))
                        assert var <= bound, (seq, L, offsets, chosen, var, bound)
                        checks["variance_bound"] += 1


# ------------------------------------------------------- dense-prefix K

def dense_K(L):
    """K = ceil(L sqrt(V^L)) with exact integer arithmetic."""
    x = L * L * (V ** L)
    num, den = x.numerator, x.denominator
    k = math.isqrt(num * den) // den
    while k * k * den < num:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= num:
        k -= 1
    return k


def check_dense_conditions(checks):
    # De Bruijn truth h = 4^(L-1), D = 4^L.
    # h^4 >= D K^2 and h^4 >= D K L hold for every L >= 2; h >= 64K holds
    # exactly for L >= 6 (and the ratio h/(64K) grows by a factor > 2).
    prev_ratio = None
    for L in range(2, 121):
        h = 4 ** (L - 1)
        D = 4 ** L
        k = dense_K(L)
        assert h ** 4 >= D * k * k, L
        assert h ** 4 >= D * k * L, L
        if L <= 5:
            assert h < 64 * k, L
        else:
            assert h >= 64 * k, L
        ratio = Fraction(h, 64 * k)
        if prev_ratio is not None:
            assert ratio > prev_ratio, L
        prev_ratio = ratio
        checks["dense_prefix_conditions"] += 1
    # The key values quoted in the audit.
    assert (4 ** 10) >= 64 * dense_K(11) == 960
    assert dense_K(11) == 15


# ------------------------------------- profile search with a derived U

def check_profile_test(checks):
    # Downward scale scan: at scale V the fixed test 11/(16V) <= z <= 5/(4V)
    # accepts a count-one mass 1/G exactly when V in [11G/16, 5G/4], and an
    # arm of count c >= 2 (mass c/G) only when V in [11G/(16c), 5G/(4c)].
    # The first passer from above is therefore in [G, 5G/4] and count-one.
    for G in range(2, 300):
        lo_good = Fraction(11 * G, 16)
        hi_good = Fraction(5 * G, 4)
        assert lo_good <= G <= hi_good
        # a 5/4-grid point lies in [G, 5G/4]
        j = 0
        while Fraction(5, 4) ** j < G:
            j += 1
        assert G <= Fraction(5, 4) ** j <= hi_good
        # no arm of count >= 1 passes above 5G/4; none of count >= 2 passes
        # at or above G
        for c in range(2, 8):
            assert Fraction(5 * G, 4 * c) <= Fraction(5 * G, 8) < G
        checks["profile_scale_scan"] += 1
    # K_r pattern count formula on small parameters.
    for L in range(2, 8):
        for r in range(1, L + 1):
            exact = sum(math.comb(L, j) * 4 ** j for j in range(1, r + 1))
            assert exact <= math.comb(L, r) * 4 ** r * r
            checks["profile_count"] += 1


# ------------------------------- near-full sparse Bernoulli family

def check_near_full(checks):
    # Family: S_i = C iff i in E, E Bernoulli(rho), rho = h^{-1/2},
    # k = floor(h/10), L = h - k (so 5h < 6L).  Exact weighted enumeration
    # of all subsets for small h counts the Bernoulli measure of the event
    # that some degree-2 (C,C) pattern of span <= 9L/10 has cyclic count one.
    for h in (10, 12, 14, 16):
        k = h // 10
        L = h - k
        assert 5 * h < 6 * L
        cap = 9 * L // 10
        # rational approximation rho = p/q ~ h^{-1/2}; exact integer weights
        q = 1000
        p = round(q / math.sqrt(h))
        total = q ** h
        good = 0
        for mask in range(1 << h):
            bits = [(mask >> i) & 1 for i in range(h)]
            ne = sum(bits)
            weight = p ** ne * (q - p) ** (h - ne)
            found = False
            for d in range(1, cap + 1):
                c = sum(1 for x in range(h) if bits[x] and bits[(x + d) % h])
                if c == 1:
                    found = True
                    break
            if found:
                good += weight
        # finite evidence: the event is overwhelmingly likely in this range
        assert 2 * good > total, (h, Fraction(good, total))
        checks["near_full_bernoulli"] += 1


# ------------------------------------------------ reciprocal rounding

def check_reciprocal(checks):
    for G in range(2, 2000):
        for sign in (1, -1):
            z = Fraction(1, G) + sign * Fraction(1, 16 * G * G)
            assert z > 0
            assert abs(1 / z - G) < Fraction(1, 2)
            checks["reciprocal_rounding"] += 1


def main():
    checks = Counter()
    check_channel(checks)
    check_debruijn(checks)
    check_singleton_spectra(checks)
    check_variance_bound(checks)
    check_dense_conditions(checks)
    check_profile_test(checks)
    check_near_full(checks)
    check_reciprocal(checks)
    print("count-one witness audit checks:",
          ", ".join(f"{name}={value}" for name, value in sorted(checks.items())))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
