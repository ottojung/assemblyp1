#!/usr/bin/env python3
"""Verify fixed-length oriented historical witnesses using exact arithmetic.

Implements the original matched-string coverage, every literal triple
occurrence, and maximal repeat pairs. The source interleaving convention
permits a shared middle endpoint (a < b <= c < d) on a cyclic lift.
It also checks that each candidate can be spelled from observed words
in the raw positive-overlap graph, not merely that it contains them.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations


def windows(s, k):
    return tuple("".join(s[(i+j) % len(s)] for j in range(k))
                 for i in range(len(s)))


def maximal_pairs(s):
    g = len(s)
    pairs = []
    triples = []
    for k in range(1, g):
        locations = defaultdict(list)
        for i, w in enumerate(windows(s, k)):
            locations[w].append(i)
        for w, loc in locations.items():
            for i, j in combinations(loc, 2):
                if s[i-1] != s[j-1] and s[(i+k) % g] != s[(j+k) % g]:
                    pairs.append((k, i, j))
            for i, j, h in combinations(loc, 3):
                triples.append((k, i, j, h))
    return pairs, triples


def interleaved(g, p, q):
    # Take either pair first, and either ordering of its two starts.
    for (_, i, j), (_, k, h) in ((p, q), (q, p)):
        for a, c in ((i, j), (j, i)):
            for b, d in ((k, h), (h, k)):
                bb, cc, dd = ((v-a) % g for v in (b, c, d))
                if 0 < bb <= cc < dd < g:
                    return True
    return False


def matched_starts(s, l, W):
    return {i for i, w in enumerate(windows(s, l)) if w in W}


def check_positive_overlap_spelling(s, l, W):
    # The consecutive observed matches overlap by at least one character.
    # Their cyclic start advances sum to exactly the known genome length.
    g = len(s)
    starts = sorted(matched_starts(s, l, W))
    gaps = [(b-a) for a, b in zip(starts, starts[1:] + [starts[0]+g])]
    assert sum(gaps) == g and all(1 <= gap < l for gap in gaps)
    ws = windows(s, l)
    assert {ws[i] for i in starts} == W
    spelled = ""
    for i, j, gap in zip(starts, starts[1:] + starts[:1], gaps):
        assert ws[i][gap:] == ws[j][:l-gap]
        spelled += ws[i][:gap]
    assert spelled == (s+s)[starts[0]:starts[0]+g]
    return starts


def check_historical(s, l, W):
    g = len(s)
    matches = matched_starts(s, l, W)
    assert all(any((i+delta) % g in matches for delta in range(l-1))
               for i in range(g))

    def bridge(k, i):
        return any((i-delta) % g in matches for delta in range(1, l-k))

    pairs, triples = maximal_pairs(s)
    for k, i, j, h in triples:
        assert all(bridge(k, v) for v in (i, j, h)), (s, k, i, j, h)
    for p, q in combinations(pairs, 2):
        if interleaved(g, p, q):
            assert any(bridge(k, i) or bridge(k, j)
                       for k, i, j in (p, q)), (s, p, q)
    # A pair cannot interleave with itself under the source's inequalities.
    assert all(not interleaved(g, p, p) for p in pairs)
    return pairs


def check(s, d, l, x, complete):
    g = len(s)
    assert len(d) == g and 2 <= l <= g
    a, b = Counter(windows(s, l)), Counter(windows(d, l))
    W = set(x)
    assert W <= set(a) and W < set(b)
    assert (W == set(a)) == complete
    pairs = check_historical(s, l, W)
    ratio = Fraction(1)
    surrogate = Fraction(1)
    n = sum(x.values())
    for w in set(a) | set(b):
        k = x.get(w, 0)
        if k:
            ratio *= Fraction(b[w], a[w]) ** k
            surrogate *= Fraction(b[w], a[w]) ** k
        # Include all zero-observation factors in the literal fixed-N score.
        assert a[w] < g and b[w] < g
        surrogate *= Fraction(g-b[w], g-a[w]) ** (n-k)
    assert ratio == 2
    assert surrogate > 1
    print(f"{s} -> {d}, L={l}, G={g}, complete={complete}")
    print("  observed:", dict(sorted(x.items())))
    print("  truth spectrum:", dict(sorted(a.items())))
    print("  competitor spectrum:", dict(sorted(b.items())))
    print("  long maximal pairs:", [p for p in pairs if p[0] >= l-1])
    print("  matching starts / raw overlap spelling:",
          check_positive_overlap_spelling(s, l, W),
          check_positive_overlap_spelling(d, l, W))
    print("  exact ratio:", ratio, "fixed-N surrogate ratio:", surrogate)
    return surrogate


assert check("AAACCACC", "AAAACACC", 3,
             Counter({"AAA": 3, "AAC": 1, "ACC": 1, "CCA": 1,
                      "CAC": 1, "CAA": 1}), True) == Fraction(232630513987207, 84537841287168)
assert check("AAAACCACC", "AAAAACACC", 4,
             Counter({"AAAA": 2, "AAAC": 1, "ACCA": 1, "CACC": 1,
                      "CCAA": 1, "CAAA": 1}), False) == Fraction(16, 7)
print("Historical oriented support-boundary witnesses: PASS")

# Recheck the existing historical witnesses under shared-start interleaving.
for truth, l, starts in [
        ("AAATAT", 3, [0, 0, 1, 3, 5]),
        ("ATATACAC", 3, [1, 3, 4, 5, 6, 7]),
        ("AAATT", 3, [0, 1, 2, 3, 4])]:
    ws = windows(truth, l)
    check_historical(truth, l, {ws[i] for i in starts})

# Literal historical/latent-placement incomparability.
s, l, sampled = "AAACCACC", 3, {0, 1, 2, 3, 4, 7}
ws = windows(s, l)
observed = {ws[i] for i in sampled}
assert observed == set(ws)
check_historical(s, l, observed)
triple = (3, 4, 6)
assert all(s[i] == "C" for i in triple)
assert len({s[i-1] for i in triple}) > 1
assert len({s[(i+1) % len(s)] for i in triple}) > 1
assert 5 not in sampled  # only possible bridge of copy at 6
s, l, sampled = "ACGT", 2, {0, 2}
assert not maximal_pairs(s)[0] and not maximal_pairs(s)[1]
assert {(i+j) % len(s) for i in sampled for j in range(l)} == set(range(len(s)))
assert matched_starts(s, l, {windows(s, l)[i] for i in sampled}) == sampled
assert sampled != set(range(len(s)))  # historical H1 requires all starts at L=2
print("Existing historical witnesses and full-predicate incomparability: PASS")

# The strengthened affirmative theorem does not need to assume truth
# candidacy: literal historical bridging plus a strongly connected observed
# full-overlap graph implies that the observed support is complete.
# Exhaust all proper supports of small circular truth words, modulo rotation.
from itertools import product


def strongly_connected(W):
    vertices = {w[:-1] for w in W} | {w[1:] for w in W}
    if not vertices:
        return False
    root = next(iter(vertices))
    for reverse in (False, True):
        reached = {root}
        while True:
            new = reached | {w[:-1] if reverse else w[1:] for w in W
                             if (w[1:] if reverse else w[:-1]) in reached}
            if new == reached:
                break
            reached = new
        if reached != vertices:
            return False
    return True


checked = 0
for alphabet, limit in (("AC", 10), ("ACG", 7)):
    for g in range(2, limit+1):
        for letters in product(alphabet, repeat=g):
            s = "".join(letters)
            if s != min(s[i:]+s[:i] for i in range(g)):
                continue
            pairs, triples = maximal_pairs(s)
            for l in range(2, g+1):
                if any(k >= l-1 for k, *_ in triples):
                    continue
                if any(p[0] >= l-1 and q[0] >= l-1 and
                       interleaved(g, p, q) for p, q in combinations(pairs, 2)):
                    continue
                full = sorted(set(windows(s, l)))
                for size in range(1, len(full)):
                    for subset in combinations(full, size):
                        W = set(subset)
                        if not strongly_connected(W):
                            continue
                        checked += 1
                        try:
                            check_historical(s, l, W)
                        except AssertionError:
                            continue
                        raise AssertionError(("proper feasible support", s, l, W))
print(f"Historical feasible-support implication: PASS ({checked} proper connected supports checked)")
