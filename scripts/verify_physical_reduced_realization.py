#!/usr/bin/env python3
"""Finite independent regression of reduced physical overlap spelling.

Enumerate small DNA circles and all nonempty subsets of their read classes,
construct their observed-anchor circuits where the overlap threshold allows it,
then independently check the actual reduction predicate, physical edge reversal,
integral signed incidence counts, circular spelling and exact likelihood.
The general one-way realization theorem is in PhysicalReducedRealization.lean.
This computation is not a proof of the general converse.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, prod

ALPHABET = "ACGT"
COMP = str.maketrans("ACGT", "TGCA")


def rc(w):
    return w.translate(COMP)[::-1]


def canonical(w):
    return min(w, rc(w))


def tag(w):
    v = canonical(w)
    return (v, int(w != v))


def word(s):
    return rc(s[0]) if s[1] else s[0]


def rev_tag(s):
    return (s[0], 1 - s[1])


def reverse_edge(e):
    a, b, k = e
    return (rev_tag(b), rev_tag(a), k)


def overlap(a, b, k):
    return (a[-k:] if k else "") == b[:k]


def incidences(e):
    a, b, _ = e
    return Counter(((a[0], 1 - a[1]), (b[0], b[1])))


@lru_cache(maxsize=100000)
def reducible(e, vertices, o_min):
    a, b, k = e
    u, v = word(a), word(b)
    L = len(u)
    for m in vertices:
        for mid in (m, rc(m)):
            for k1 in range(o_min, L):
                k2 = L + k - k1
                if o_min <= k2 < L and overlap(u, mid, k1) and overlap(mid, v, k2):
                    return True
    return False


def windows(g, L):
    return ["".join(g[(i + j) % len(g)] for j in range(L)) for i in range(len(g))]


def likelihood(c, x, G):
    n = sum(x.values())
    mult = factorial(n) // prod(factorial(v) for v in x.values())
    return Fraction(mult * prod(c[w] ** m for w, m in x.items()), G ** n)


def main():
    checks = gaps = pal = loops = wrap = 0
    for G in range(1, 6):
        for letters in product(ALPHABET, repeat=G):
            g = "".join(letters)
            for L in range(1, 5):
                reads = windows(g, L)
                counts = Counter(map(canonical, reads))
                classes = sorted(counts)
                for mask in range(1, 1 << len(classes)):
                    verts = tuple(v for i, v in enumerate(classes) if mask >> i & 1)
                    starts = [i for i, w in enumerate(reads) if canonical(w) in verts]
                    advances = [b - a for a, b in zip(starts, starts[1:] + [starts[0] + G])]
                    if max(advances) > L:
                        continue
                    edges = [(tag(reads[i]), tag(reads[j]), L - d)
                             for i, j, d in zip(starts, starts[1:] + starts[:1], advances)]
                    for o_min in range(L - max(advances) + 1):
                        for e in edges:
                            a, b, k = e
                            assert o_min <= k < L
                            assert overlap(word(a), word(b), k)
                            assert not reducible(e, verts, o_min)
                            assert not reducible(reverse_edge(e), verts, o_min)
                            assert incidences(e) == incidences(reverse_edge(e))
                            assert overlap(word(rev_tag(b)), word(rev_tag(a)), k)
                        f = Counter(min(e, reverse_edge(e)) for e in edges)
                        positive, negative = Counter(), Counter()
                        for e, m in f.items():
                            for (v, sign), multiplicity in incidences(e).items():
                                (positive if sign else negative)[v] += m * multiplicity
                        assert positive == negative
                        assert sum(m * (L - e[2]) for e, m in f.items()) == G
                        x = Counter({v: counts[v] for v in verts})
                        assert positive == x
                        linear = word(edges[0][0]) + "".join(word(b)[k:] for a, b, k in edges)
                        assert len(linear) == L + G and linear[:L] == linear[G:]
                        spelled = linear[:G]
                        assert spelled == g[starts[0]:] + g[:starts[0]]
                        actual = Counter(map(canonical, windows(spelled, L)))
                        assert all(actual[v] == positive[v] for v in verts)
                        # Use unequal sample multiplicities, including omitted graph classes.
                        sample = Counter({v: (i % 3) + 1 for i, v in enumerate(verts) if i % 2 == 0})
                        assert likelihood(actual, sample, G) == likelihood(positive, sample, G)
                        checks += 1
                        gaps += any(d > 1 for d in advances)
                        pal += any(v == rc(v) for v in verts)
                        loops += any(a[0] == b[0] for a, b, _ in edges)
                        wrap += L > G
    assert checks and gaps and pal and loops and wrap
    print(f"PASS: {checks} reduced signed circuits; {gaps} shorter-overlap, "
          f"{pal} palindrome, {loops} loop, {wrap} multi-wrap cases.")


if __name__ == "__main__":
    main()
