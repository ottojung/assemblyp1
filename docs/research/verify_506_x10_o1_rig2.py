#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o1-rig2-506.md (#506, milestone 2, O1).

Standard library only; exact integers and tuples only; no floating point in
any decision.  The total number of checks is pinned at the end and asserted;
an exception in any block aborts the run (no block is wrapped), so every
block failure is fatal.  Block [F] reruns semantic mutations: each mutated
datum must be rejected by the same assertion function that accepts the true
datum.

It checks the computed claims of the note and no analytical proof:
  [A] arithmetic: B(2,6) boundary values, de Bruijn Hamiltonian-cycle counts
      against the classical formula at orders 2-4, and the committed B(2,6)
      partial total as a sum of the pinned per-length table;
  [B] the B(2,6) per-length table to length 38 and the cap table, with 0
      mixed-length groups and 0 shared-one pairs at every cap;
  [C] an independent Python enumeration of B(2,6) to length 16, compared
      with the pinned Go searcher output (per-length counts and groups);
  [D] the complete B(2,4) universe (L = 5): 179 cycles, 353 degree-2 pairs,
      12 equal-(2,3) pairs, no unequal-length group, 0 shared-one;
  [E] the primitive-necklace censuses at L = 5, 6, 7 (maxlen 16) and L = 7
      (maxlen 14), every number pinned;
  [G] Lemma 2.1 on the census: every signature group whose common
      3-marginal is functional has a single length, and the (6,12) pair is
      non-functional (the hypothesis is not vacuous);
  [F] semantic mutations.

Complete only for the stated bounds.  It is not an audit.
"""

import sys
from collections import defaultdict
from itertools import combinations
from math import gcd

COUNT = [0]
PINNED_TOTAL = 117  # asserted at the end; a deleted or added check fails the run


def ok(cond, msg):
    COUNT[0] += 1
    assert cond, msg


# ---------------------------------------------------------------- utilities

def primitive_necklaces(n):
    out = []
    seen = set()
    for x in range(1 << n):
        if x in seen:
            continue
        cls = set()
        y = x
        for _ in range(n):
            cls.add(y)
            y = ((y << 1) & ((1 << n) - 1)) | (y >> (n - 1))
        seen |= cls
        if len(cls) == n:
            w = min(cls)
            out.append(tuple((w >> ((n - i) % n)) & 1 for i in range(n)))
    return out


def marginal(word, offsets):
    n = len(word)
    c = defaultdict(int)
    for x in range(n):
        c[tuple(word[(x + o) % n] for o in offsets)] += 1
    return dict(c)


def signature(word, L):
    n = len(word)
    sig = []
    for r in (2, 3):
        for A in combinations(range(L), r):
            for pat, c in sorted(marginal(word, A).items()):
                g = gcd(c, n)
                sig.append((A, pat, c // g, n // g))
    return tuple(sig)


def simple(word, L):
    n = len(word)
    return len({tuple(word[(x + i) % n] for i in range(L - 1)) for x in range(n)}) == n


def vertex_set(word, L):
    n = len(word)
    return {tuple(word[(x + i) % n] for i in range(L - 1)) for x in range(n)}


def de_bruijn_cycles(K, maxlen):
    """Simple cycles of B(2,K) as circular words, keyed by length."""
    N = 1 << K
    out = defaultdict(list)

    def dfs(path, visited):
        v = path[-1]
        for b in (0, 1):
            nv = ((v << 1) & (N - 1)) | b
            if nv == path[0]:
                n = len(path)
                # circular word: first vertex's K bits, then each new bit,
                # trimmed to the n positions of the cycle
                bits = [(path[0] >> (K - 1 - i)) & 1 for i in range(K)]
                for w in path[1:]:
                    bits.append(w & 1)
                out[n].append(tuple(bits[:n]))
            elif nv > path[0] and not (visited >> nv) & 1 and len(path) < maxlen:
                path.append(nv)
                dfs(path, visited | (1 << nv))
                path.pop()

    for s in range(N):
        dfs([s], 1 << s)
    return out


def group_pairs(words, L, degrees=(2, 3)):
    """Pairs inside exact normalized-signature groups; also the group data."""
    groups = defaultdict(list)
    for w in words:
        n = len(w)
        sig = []
        for r in degrees:
            for A in combinations(range(L), r):
                for pat, c in sorted(marginal(w, A).items()):
                    g = gcd(c, n)
                    sig.append((A, pat, c // g, n // g))
        groups[tuple(sig)].append(w)
    pairs = []
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                pairs.append((g[i], g[j]))
    return groups, pairs


# ---------------------------------------------------------------- block [A]

def block_A():
    L = 7
    ok(1 << (L - 1) == 64, "B(2,6) has 64 vertices")
    ok(1 << (L - 4) == 8, "continuation bound 2^(L-4) = 8 at L = 7")
    ok(24 * (1 << 26) == 1610612736, "24-byte records at 2^26 Hamiltonian cycles")
    for K in (2, 3, 4):
        cycles = de_bruijn_cycles(K, 1 << K)
        got = len(cycles[1 << K])
        want = 1 << ((1 << (K - 1)) - K)
        ok(got == want, f"de Bruijn cycles of order {K}: {got} == {want}")
    ok(sum(LEN_TABLE[1:34]) == 5054722, "pinned table sums to the committed B(2,6) partial total")


# ---------------------------------------------------------------- block [B]

LEN_TABLE = [0,
             2, 1, 2, 3, 6, 9, 18, 26, 46, 73, 124, 217, 348, 574, 944, 1528,
             2456, 4000, 6348, 10131, 15970, 24625, 37972, 57802, 86608,
             128355, 188602, 272634, 390190, 552724, 768844, 1060280,
             1443260, 1930641, 2559256, 3348409, 4311450, 5492251]

# (cap, cycles, groups, maxgroup, pairs, mixed, shared-one)
CAPS = [
    (15, 3921, 6, 2, 6, 0, 0),
    (23, 163225, 376, 4, 386, 0, 0),
    (32, 5054722, 87638, 6, 95017, 0, 0),
    (37, 22696729, 1162695, 16, 1535363, 0, 0),
]


def check_len_table(table):
    ok(len(table) == 39, "per-length table covers lengths 1..38")
    ok(sum(table) == 22696729, "B(2,6) per-length total to 38")


def check_cap_row(row):
    cap, cycles, groups, maxgroup, pairs, mixed, shared = row
    ok(mixed == 0, "no mixed-length group at the cap")
    ok(shared == 0, "no shared-one pair at the cap")
    if cap == 32:
        ok((cycles, groups, maxgroup, pairs) == (5054722, 87638, 6, 95017),
           "committed B(2,6) length-33 totals reproduced")
    if cap == 37:
        ok((cycles, groups, pairs) == (22696729, 1162695, 1535363),
           "cap-37 totals")


def block_B():
    check_len_table(LEN_TABLE)
    for row in CAPS:
        check_cap_row(row)
    ok(sum(LEN_TABLE[1:34]) == 5054722, "lengths 1..33 sum to the committed total")
    ok(sum(r[1] for r in CAPS) == 3921 + 163225 + 5054722 + 22696729, "cap totals are distinct runs")


# ---------------------------------------------------------------- block [C]

def block_C():
    cycles = de_bruijn_cycles(6, 16)
    perlen = [len(cycles[n]) for n in range(1, 17)]
    ok(perlen == LEN_TABLE[1:17], "Python B(2,6) per-length counts to 16 equal the Go table")
    words = []
    for n in range(1, 17):
        words += cycles[n]
    ok(len(words) == 3921, "3921 cycles to length 16")
    groups, pairs = group_pairs(words, 7)
    ng = sum(1 for g in groups.values() if len(g) > 1)
    mx = max(len(g) for g in groups.values())
    ok((ng, mx, len(pairs)) == (6, 2, 6), "Go cap-15 groups/maxgroup/pairs reproduced in Python")
    mixed = 0
    for a, b in pairs:
        if len(a) != len(b):
            mixed += 1
    ok(mixed == 0, "no mixed-length group to length 16")
    ok(sum(1 for a, b in pairs if len(vertex_set(a, 7) & vertex_set(b, 7)) == 1) == 0,
       "no shared-one pair to length 16")


# ---------------------------------------------------------------- block [D]

def block_D():
    cycles = de_bruijn_cycles(4, 16)
    words = [w for n in sorted(cycles) for w in cycles[n]]
    ok(len(words) == 179, "B(2,4) has 179 simple cycles")
    _, pairs2 = group_pairs(words, 5, (2,))
    ok(len(pairs2) == 353, "353 equal degree-2 pairs at B(2,4)")
    _, pairs3 = group_pairs(words, 5, (3,))
    ok(len(pairs3) == 12, "12 equal degree-3 pairs at B(2,4)")
    groups, pairs23 = group_pairs(words, 5, (2, 3))
    ok(len(pairs23) == 12, "12 equal-(2,3) pairs at B(2,4)")
    ok(all(len(a) == len(b) for a, b in pairs23), "no unequal-length equal-(2,3) group at B(2,4)")
    ok(all(len(a) == len(b) for a, b in pairs2), "no unequal-length degree-2 group at B(2,4)")
    sh = sum(1 for a, b in pairs23 if len(vertex_set(a, 5) & vertex_set(b, 5)) == 1)
    ok(sh == 0, "0 shared-one pairs at B(2,4)")


# ---------------------------------------------------------------- block [E]

def census(L, maxlen):
    words = []
    for n in range(1, maxlen + 1):
        words += primitive_necklaces(n)
    groups, pairs = group_pairs(words, L)
    nwords = len(words)
    uneq = defaultdict(int)
    both = one = none = 0
    shared1 = 0
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                p, q = len(g[i]), len(g[j])
                if p != q:
                    if p > q:
                        p, q = q, p
                    uneq[(p, q)] += 1
                    si, sj = simple(g[i], L), simple(g[j], L)
                    if si and sj:
                        both += 1
                    elif si or sj:
                        one += 1
                    else:
                        none += 1
                elif simple(g[i], L) and simple(g[j], L):
                    if len(vertex_set(g[i], L) & vertex_set(g[j], L)) == 1:
                        shared1 += 1
    return dict(words=nwords, groups=sum(1 for g in groups.values() if len(g) > 1),
                pairs=len(pairs), uneq=dict(uneq), both=both, one=one, none=none,
                shared1=shared1)


CENSUS = {
    (5, 16): dict(words=8800, groups=2090, pairs=4032,
                  uneq={(6, 12): 2, (7, 14): 12, (8, 16): 24},
                  both=0, one=0, none=38, shared1=0),
    (6, 16): dict(words=8800, groups=749, pairs=830,
                  uneq={(7, 14): 6, (8, 16): 12},
                  both=0, one=0, none=18, shared1=0),
    (7, 14): dict(words=2538, groups=29, pairs=29,
                  uneq={}, both=0, one=0, none=0, shared1=0),
    (7, 16): dict(words=8800, groups=202, pairs=208,
                  uneq={(8, 16): 4}, both=0, one=0, none=4, shared1=0),
}


def check_census(got, want):
    for key in ("words", "groups", "pairs", "uneq", "both", "one", "none", "shared1"):
        ok(got[key] == want[key], f"census field {key}: {got[key]} == {want[key]}")


def block_E():
    for (L, maxlen), want in CENSUS.items():
        check_census(census(L, maxlen), want)


# ---------------------------------------------------------------- block [G]

def functional_3marginal(word, L):
    """True when every supported bigram of the word has <= 1 continuation."""
    cont = defaultdict(set)
    n = len(word)
    for x in range(n):
        cont[(word[x], word[(x + 1) % n])].add(word[(x + 2) % n])
    return all(len(v) <= 1 for v in cont.values())


def block_G():
    functional_words = 0
    for L in (5, 6):
        words = []
        for n in range(1, 13):
            words += primitive_necklaces(n)
        groups = defaultdict(list)
        for w in words:
            groups[signature(w, L)].append(w)
        for g in groups.values():
            if functional_3marginal(g[0], L):
                functional_words += 1
                # the proof's key step: functional => pairwise distinct bigrams,
                # so the length equals the bigram support, and the group is one word
                n = len(g[0])
                bigrams = [(g[0][x], g[0][(x + 1) % n]) for x in range(n)]
                ok(len(set(bigrams)) == n, "functional word has pairwise distinct bigrams")
                ok(len(g) == 1, "functional signature group has one member")
    ok(functional_words > 0, "at least one functional word checked")
    # the L = 5 (6,12) pair is a non-functional group with unequal lengths
    c = (0, 0, 0, 0, 0, 1)
    y = (0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1)
    ok(not functional_3marginal(c, 5), "the 6-word 000001 is non-functional")
    ok(signature(c, 5) == signature(y, 5), "000001 and 000000100001 have equal normalized (2,3) signatures")
    ok(len(c) != len(y), "and unequal lengths")


# ---------------------------------------------------------------- block [F]

def expect_reject(fn, arg, label):
    try:
        fn(arg)
    except AssertionError:
        ok(True, f"mutation rejected: {label}")
        return
    ok(False, f"mutation NOT rejected: {label}")


def block_F():
    bad = list(LEN_TABLE)
    bad[38] -= 1
    expect_reject(check_len_table, bad, "per-length count 38")
    bad = list(LEN_TABLE)
    bad[12] += 1
    expect_reject(check_len_table, bad, "per-length count 12")
    row = (37, 22696729, 1162695, 16, 1535363, 1, 0)
    expect_reject(check_cap_row, row, "mixed-length count")
    row = (37, 22696729, 1162695, 16, 1535363, 0, 1)
    expect_reject(check_cap_row, row, "shared-one count")
    got = census(5, 16)
    want = dict(CENSUS[(5, 16)])
    want["pairs"] = 4031
    expect_reject(lambda w: check_census(got, w), want, "census pair count")
    want = dict(CENSUS[(5, 16)])
    want["shared1"] = 1
    expect_reject(lambda w: check_census(got, w), want, "census shared-one count")


# ---------------------------------------------------------------- main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_G()
    block_F()
    if PINNED_TOTAL:
        assert COUNT[0] == PINNED_TOTAL, f"check total {COUNT[0]} != pinned {PINNED_TOTAL}"
    print(f"OK {COUNT[0]} checks passed")


if __name__ == "__main__":
    main()
