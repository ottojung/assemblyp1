#!/usr/bin/env python3
"""Small finite cross-check of singleton spectra versus P2.

All same-length rotation classes (including periodic candidates) enter the
spectrum counts; the bridging/P2 comparison is for primitive truths only.
This is a bounded enumeration, not a substitute for the Lean theorem.
"""
from collections import Counter
from itertools import combinations, product


def canonical(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    return all(len(w) % d or w != w[:d] * (len(w) // d)
               for d in range(1, len(w)))


def spectrum(w, length):
    return tuple(sorted(Counter((w+w)[i:i+length]
                                for i in range(len(w))).items()))


def maximal_repeat_bounds(w):
    g = len(w)
    longest_triple = 0
    pairs = []
    for length in range(1, g):
        groups = {}
        for i in range(g):
            groups.setdefault((w+w)[i:i+length], []).append(i)
        for starts in groups.values():
            for triple in combinations(starts, 3):
                if (len({w[(i-1) % g] for i in triple}) > 1
                        and len({w[(i+length) % g] for i in triple}) > 1):
                    longest_triple = length
            for a, b in combinations(starts, 2):
                if (w[(a-1) % g] != w[(b-1) % g]
                        and w[(a+length) % g] != w[(b+length) % g]):
                    pairs.append((length, a, b))
    interleaved = [min(k, l) for (k, a, b), (l, c, d)
                   in combinations(pairs, 2)
                   if len({a, b, c, d}) == 4
                   and ((0 < (c-a) % g < (b-a) % g)
                        != (0 < (d-a) % g < (b-a) % g))]
    return longest_triple, max(interleaved, default=0)


def main():
    totals = Counter()
    for q, bound in [(2, 12), (3, 7)]:
        counts = Counter()
        for g in range(2, bound+1):
            necklaces = [w for w in product(range(q), repeat=g)
                         if canonical(w) == w]
            fibres = {l: Counter(spectrum(w, l) for w in necklaces)
                      for l in range(2, min(g, 4)+1)}
            for w in necklaces:
                if not primitive(w):
                    continue
                repeat_bound = max(maximal_repeat_bounds(w))
                for l, fibre in fibres.items():
                    bridged = repeat_bound < l-1
                    singleton = fibre[spectrum(w, l)] == 1
                    counts[bridged, singleton] += 1
                    assert not bridged or singleton, (q, w, l)
        totals.update(counts)
        print(f"alphabet={q}, lengths=2..{bound}: {dict(sorted(counts.items()))}")
    print(f"total cases: {sum(totals.values())}")
    print(f"unbridgeable singleton cases: {totals[False, True]}")
    print(f"all counts (P2, singleton): {dict(sorted(totals.items()))}")
    assert totals == Counter({(False, False): 1997, (False, True): 698,
                              (True, True): 1037})


if __name__ == "__main__":
    main()
