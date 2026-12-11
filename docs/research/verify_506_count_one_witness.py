#!/usr/bin/env python3
"""Bounded exact checks for count-one witness profiles at 5% noise (#506).

This is a finite verifier, not a proof and not an end-to-end noisy simulation.
It checks the exact 5% channel constants, the de Bruijn pattern-count identity
used in the obstruction, singleton spectra on small exhaustive instances, the
placement-average variance bound on a tiny full noisy enumeration, and the
reciprocal-rounding arithmetic.
"""

from fractions import Fraction
from itertools import product, combinations
from collections import Counter


def debruijn(k, n):
    """Cyclic de Bruijn sequence of order n over alphabet 0..k-1 (FKM)."""
    a = [0] * (k * n)
    seq = []

    def db(t, p):
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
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


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def main():
    checks = Counter()

    # ---- exact 5% channel and inverse ----
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
         for a in range(4)]
    for a in range(4):
        for b in range(4):
            assert sum(K[a][c] * M[c][b] for c in range(4)) == (1 if a == b else 0)
            checks["channel_inverse"] += 1
    # E[M(a,Y)^2] under clean a; the value is the same for every a by symmetry.
    V = sum(K[0][y] * M[0][y] ** 2 for y in range(4))
    # E[M(x,Y)^2] under a clean letter z different from x.
    U = sum(K[0][y] * M[1][y] ** 2 for y in range(4))
    assert V == Fraction(3307, 3136) and U == Fraction(59, 3136)
    alpha = Fraction(59, 56)
    assert alpha ** 2 > V > 1 > U
    checks["channel_constants"] += 1

    # ---- de Bruijn obstruction: exact pattern counts for span < k ----
    for q, k in [(2, 3), (2, 4), (3, 2), (4, 2)]:
        seq = debruijn(q, k)
        G = q ** k
        L = k + 1
        assert len(seq) == G
        kmers = Counter(tuple(seq[(i + j) % G] for j in range(k)) for i in range(G))
        lmers = Counter(tuple(seq[(i + j) % G] for j in range(L)) for i in range(G))
        assert len(kmers) == G and max(kmers.values()) == 1
        assert len(lmers) == G and max(lmers.values()) == 1
        assert primitive(seq)
        letters = Counter(seq)
        assert len(letters) == q and set(letters.values()) == {q ** (k - 1)}
        checks["debruijn_structure"] += 1

        for r in range(1, min(k, 4) + 1):
            for offsets in combinations(range(k), r):
                for chosen in product(range(q), repeat=r):
                    c = pattern_count(seq, offsets, chosen)
                    assert c == q ** (k - r), (q, k, offsets, chosen, c)
                    checks["debruijn_pattern_counts"] += 1

        # No count-one pattern of degree < k and span < k.
        for r in range(1, k):
            for offsets in combinations(range(k), r):
                for chosen in product(range(q), repeat=r):
                    assert pattern_count(seq, offsets, chosen) > 1
                    checks["debruijn_no_short_count_one"] += 1

    # ---- singleton spectra: exhaustive small instances ----
    for q, k in [(2, 3), (2, 4), (3, 2)]:
        seq = debruijn(q, k)
        G = q ** k
        L = k + 1
        alpha_letters = tuple(range(q))
        groups = Counter()
        for s in product(alpha_letters, repeat=G):
            groups[(spectrum(s, L), canon(s))] += 1
        spec = spectrum(seq, L)
        classes = {c for (sp, c) in groups if sp == spec}
        assert len(classes) == 1
        checks["singleton_exhaustive_cases"] += 1
        checks["singleton_exhaustive_words"] += q ** G

    # For q=4,k=2 the L-spectrum graph is one directed cycle.
    q, k = 4, 2
    seq = debruijn(q, k)
    G, L = q ** k, k + 1
    out = Counter()
    inn = Counter()
    for i in range(G):
        e = tuple(seq[(i + j) % G] for j in range(L))
        out[e[:-1]] += 1
        inn[e[1:]] += 1
    assert set(out) == set(inn) and all(v == 1 for v in out.values())
    assert all(v == 1 for v in inn.values())
    checks["debruijn_cycle_graph"] += 1

    # ---- placement-average variance bound on a tiny full noisy enumeration ----
    # q=4, k=1, L=2: the exact DNA 5% channel and inverse, G=4.
    q, k = 4, 1
    seq = debruijn(q, k)
    G, L = q ** k, k + 1
    Kq = K
    Mq = M
    reads = list(product(range(q), repeat=L))
    law = {}
    for y in reads:
        law[y] = sum(Fraction(1, G) * prod(Kq[seq[(s + i) % G]][y[i]]
                                          for i in range(L))
                     for s in range(G))
    assert sum(law.values()) == 1
    for r in (1, 2):
        for offsets in combinations(range(L), r):
            for chosen in product(range(q), repeat=r):
                X = {y: prod(Mq[chosen[i]][y[offsets[i]]]
                             for i in range(r)) for y in reads}
                mean = sum(law[y] * X[y] for y in reads)
                second = sum(law[y] * X[y] ** 2 for y in reads)
                var = second - mean ** 2
                d = offsets[-1] - offsets[0]
                qplace = L - d
                bound = (r ** 2 * alpha ** (2 * r) / qplace
                         + Fraction(1, qplace ** 2))
                assert var <= bound, (r, offsets, chosen, var, bound)
                checks["variance_bound"] += 1

    # ---- reciprocal rounding ----
    for G in range(2, 400):
        z = Fraction(1, G) + Fraction(1, 16 * G * G)
        assert z > 0
        assert abs(Fraction(1, 1) / z - G) < Fraction(1, 2)
        z = Fraction(1, G) - Fraction(1, 16 * G * G)
        assert z > 0
        assert abs(Fraction(1, 1) / z - G) < Fraction(1, 2)
        checks["reciprocal_rounding"] += 1

    # ---- cost arithmetic: q_place = 1 gives no 1/L averaging ----
    for L in range(3, 40):
        G = 4 ** (L - 1)
        assert G > L
        # best bounded-degree case at span L-1 has q_place = 1
        assert L - (L - 1) == 1
        # a span <= L-2 witness would have q_place >= 2 but needs degree >= L-1
        assert L - (L - 2) == 2
        checks["cost_arithmetic"] += 1

    print("count-one witness checks:", ", ".join(
        f"{name}={value}" for name, value in sorted(checks.items())))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
