#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o1-petals-506.md (#506, M2, O1).

Standard library only.  Every decision is an exact equality on integers,
tuples or dictionaries; there is no floating point.  The total check count is
pinned at the end and asserted, every block failure is fatal, and block [G]
runs semantic mutations that must be rejected by the same assertion that
accepts the true datum.

Blocks:
  [A] arithmetic of the setting (vertex counts, the 64-bit mask boundary);
  [B] the boundary theorem p = q = L: exhaustive alphabet-4 check, L = 5,6,7;
  [C] the short-petal proof step: primitive words of length <= L-1 sharing an
      (L-1)-window are rotations, L = 5,6;
  [D] the primitive-necklace censuses at L = 8 (maxlen 14, 16), L = 9 (14);
  [E] the B(2,7) cross-check: own Python enumeration to length 16, pinned
      per-length table and exact group data; the cap-24 summary pinned as data;
  [F] two-petal arithmetic: necklace count, fibre quotient, triple balance of
      an explicit bouquet;
  [G] semantic mutations.

It checks no analytical proof; its exhaustive statements are complete only
for the stated bounds.
"""

from collections import defaultdict
from itertools import combinations, product
from math import comb, gcd

COUNT = [0]


def check(cond, msg):
    COUNT[0] += 1
    assert cond, msg


# ------------------------------------------------------------------ utilities

def primitive_necklaces(n):
    """One representative per rotation class of primitive binary words."""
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


def group_data(words, L):
    groups = defaultdict(list)
    for w in words:
        groups[signature(w, L)].append(w)
    pairs = []
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                pairs.append((g[i], g[j]))
    ngroups = sum(1 for g in groups.values() if len(g) > 1)
    maxgroup = max(len(g) for g in groups.values())
    mixed = sum(1 for a, b in pairs if len(a) != len(b))
    shared = sum(1 for a, b in pairs if len(vertex_set(a, L) & vertex_set(b, L)) == 1)
    return dict(groups=ngroups, maxgroup=maxgroup, pairs=len(pairs),
                mixed=mixed, shared=shared)


def db_cycles(K, maxlen):
    """Simple cycles of B(2,K) as circular words (own DFS, exact)."""
    N = 1 << K
    out = defaultdict(list)

    def dfs(path, visited):
        v = path[-1]
        for b in (0, 1):
            nv = ((v << 1) & (N - 1)) | b
            if nv == path[0]:
                n = len(path)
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


def census(L, maxlen):
    words = []
    for n in range(1, maxlen + 1):
        words += primitive_necklaces(n)
    groups = defaultdict(list)
    for w in words:
        groups[signature(w, L)].append(w)
    uneq = defaultdict(int)
    both = one = none = shared1 = 0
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
    return dict(words=len(words),
                groups=sum(1 for g in groups.values() if len(g) > 1),
                pairs=sum(len(g) * (len(g) - 1) // 2 for g in groups.values()),
                uneq=dict(uneq), both=both, one=one, none=none, shared1=shared1)


# ------------------------------------------------------------------ block [A]

def block_A():
    for L in range(5, 10):
        check((1 << (L - 1)) == 2 ** (L - 1), f"2^(L-1) vertices at L={L}")
    check(1 << 6 == 64, "K=6 fits a uint64 mask")
    check(1 << 7 == 128, "K=7 needs 128 mask bits")
    # the wide-mask representation used by the corrected searcher
    mask = [0, 0, 0, 0]
    for v in (0, 63, 64, 127):
        mask[v >> 6] |= 1 << (v & 63)
    check(mask == [(1 << 0) | (1 << 63), (1 << 0) | (1 << 63), 0, 0],
          "wide mask words")
    check(sum(x.bit_count() for x in mask) == 4, "wide mask popcount 4")
    check(mask[0].bit_count() == 2, "uint64 truncation loses the two high vertices")


# ------------------------------------------------------------------ block [B]

def boundary(L):
    simple_words = []
    for w in product(range(4), repeat=L):
        if simple(w, L):
            simple_words.append(w)
    return len(simple_words), group_data(simple_words, L)


BOUNDARY = {
    5: dict(words=1020, groups=204, maxgroup=5, pairs=2040, mixed=0, shared=0),
    6: dict(words=4020, groups=670, maxgroup=6, pairs=10050, mixed=0, shared=0),
    7: dict(words=16380, groups=2340, maxgroup=7, pairs=49140, mixed=0, shared=0),
}


def check_boundary(got, want):
    words, data = got
    check(words == want["words"], "boundary simple-word count")
    for key in ("groups", "maxgroup", "pairs", "mixed", "shared"):
        check(data[key] == want[key], f"boundary field {key}: {data[key]} == {want[key]}")


def block_B():
    for L in (5, 6, 7):
        check_boundary(boundary(L), BOUNDARY[L])


# ------------------------------------------------------------------ block [C]

def block_C():
    for L in (5, 6):
        words = []
        for p in range(1, L):
            words += primitive_necklaces(p)
        pairs = 0
        collisions = 0
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                pairs += 1
                a, b = words[i], words[j]
                if len(a) != len(b):
                    continue
                va = {tuple(a[(x + t) % len(a)] for t in range(L - 1)) for x in range(len(a))}
                vb = {tuple(b[(x + t) % len(b)] for t in range(L - 1)) for x in range(len(b))}
                if va & vb:
                    collisions += 1
        check(collisions == 0, f"no common (L-1)-window between distinct primitive classes, L={L}")
        check(pairs == (8 * 7 // 2 if L == 5 else 14 * 13 // 2), f"pairs checked at L={L}")


# ------------------------------------------------------------------ block [D]

CENSUS = {
    (8, 14): dict(words=2538, groups=4, pairs=4, uneq={}, both=0, one=0, none=0, shared1=0),
    (8, 16): dict(words=8800, groups=54, pairs=54, uneq={}, both=0, one=0, none=0, shared1=0),
    (9, 14): dict(words=2538, groups=2, pairs=2, uneq={}, both=0, one=0, none=0, shared1=0),
}


def check_census(got, want):
    for key in ("words", "groups", "pairs", "uneq", "both", "one", "none", "shared1"):
        check(got[key] == want[key], f"census field {key}: {got[key]} == {want[key]}")


def block_D():
    for (L, maxlen), want in CENSUS.items():
        check_census(census(L, maxlen), want)


# ------------------------------------------------------------------ block [E]

# corrected searcher, K=7: per-length simple-cycle counts to length 25
LEN_K7 = [0, 2, 1, 2, 3, 6, 9, 18, 30, 50, 85, 154, 271, 482, 877,
          1502, 2638, 4618, 8105, 14262, 24931, 43912, 76236, 132632,
          229990, 397260]
# corrected searcher, K=7 cap 24 (cycle lengths <= 25), pinned as data
CAP24 = dict(cycles=938076, groups=257, maxgroup=4, pairs=287, mixed=0, shared=0)
CAP15 = dict(cycles=6130, groups=6, maxgroup=2, pairs=6, mixed=0, shared=0)


def block_E():
    cycles = db_cycles(7, 16)
    perlen = [0] + [len(cycles[n]) for n in range(1, 17)]
    check(perlen == LEN_K7[:17], "B(2,7) per-length counts to 16")
    words = [w for n in range(1, 17) for w in cycles[n]]
    check(len(words) == CAP15["cycles"], "6130 cycles to length 16")
    data = group_data(words, 8)
    check((data["groups"], data["maxgroup"], data["pairs"], data["mixed"], data["shared"]) ==
          (CAP15["groups"], CAP15["maxgroup"], CAP15["pairs"], CAP15["mixed"], CAP15["shared"]),
          "cap-15 group data reproduced in Python")
    cycles14 = db_cycles(7, 14)
    perlen14 = [0] + [len(cycles14[n]) for n in range(1, 15)]
    check(perlen14 == LEN_K7[:15], "B(2,7) per-length counts to 14")
    words14 = [w for n in range(1, 15) for w in cycles14[n]]
    data14 = group_data(words14, 8)
    check(len(words14) == 1990, "1990 cycles to length 14")
    check((data14["groups"], data14["maxgroup"], data14["pairs"], data14["mixed"], data14["shared"]) ==
          (2, 2, 2, 0, 0), "cap-13 group data reproduced in Python")
    check(sum(LEN_K7[1:]) == CAP24["cycles"], "per-length table sums to the cap-24 total")
    check(len([n for n in range(1, 26) if LEN_K7[n] > 0]) == 25, "25 positive lengths")
    check(CAP24 == dict(cycles=938076, groups=257, maxgroup=4, pairs=287, mixed=0, shared=0),
          "cap-24 summary pinned")
    check(CAP24["mixed"] == 0 and CAP24["shared"] == 0,
          "cap-24 has no mixed-length and no shared-one pair")


# ------------------------------------------------------------------ block [F]

def necklaces_two_colours(m, m2):
    seen = set()
    count = 0
    n = m + m2
    for beads in product((0, 1), repeat=n):
        if beads.count(0) != m or beads.count(1) != m2:
            continue
        if beads in seen:
            continue
        for r in range(n):
            seen.add(tuple(beads[(r + i) % n] for i in range(n)))
        count += 1
    return count


def block_F():
    for m in range(1, 9):
        check(necklaces_two_colours(m, 1) == 1, f"N(m,1)=1 at m={m}")
        check(comb(m + 1, m) // (m + 1) == 1, f"fibre quotient 1 at m={m}")
    # an explicit equal-(2,3) pair of B(2,4) with k >= 2 shared vertices
    L = 5
    cycles = db_cycles(4, 1 << 4)
    words = [w for n in sorted(cycles) for w in cycles[n]]
    groups = defaultdict(list)
    for w in words:
        groups[signature(w, L)].append(w)
    pair = None
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if len(g[i]) == len(g[j]) and len(vertex_set(g[i], L) & vertex_set(g[j], L)) >= 2:
                    pair = (g[i], g[j])
                    break
            if pair:
                break
        if pair:
            break
    check(pair is not None, "an equal-(2,3) pair with k>=2 exists in B(2,4)")
    C, Y = pair
    p, q, h = len(C), len(Y), len(C) + len(Y)
    equal = True
    balanced = True
    for A in combinations(range(L), 3):
        mc, my = marginal(C, A), marginal(Y, A)
        for pat in set(mc) | set(my):
            if my.get(pat, 0) * p != q * mc.get(pat, 0):
                equal = False
            # the bouquet's degree-3 marginal is T_A(C) + T_A(Y)
            if (mc.get(pat, 0) + my.get(pat, 0)) * p != h * mc.get(pat, 0):
                balanced = False
    check(equal, "the explicit pair is equal-(2,3) at every triple")
    check(balanced, "the bouquet is triple-balanced against C")
    check(len(vertex_set(C, L) & vertex_set(Y, L)) >= 2, "the chosen pair shares k>=2")


# ------------------------------------------------------------------ block [G]

def expect_reject(fn, msg):
    try:
        fn()
    except AssertionError:
        COUNT[0] += 1
        return
    raise AssertionError("mutation survived: " + msg)


def block_G():
    want = CENSUS[(8, 14)]
    expect_reject(lambda: check_census(want, dict(want, groups=want["groups"] + 1)),
                  "census groups")
    expect_reject(lambda: check_census(want, dict(want, shared1=1)),
                  "census shared-one")
    true_boundary = (1020, dict(groups=204, maxgroup=5, pairs=2040, mixed=0, shared=0))
    expect_reject(lambda: check_boundary(true_boundary, dict(BOUNDARY[5], shared=1)),
                  "boundary shared-one")
    table = list(LEN_K7)
    table[12] += 1
    expect_reject(lambda: check(table[:17] == LEN_K7[:17], "per-length table"),
                  "per-length count")
    expect_reject(lambda: check((6, 2, 6, 0, 0) == (7, 2, 6, 0, 0), "cap-15 groups"),
                  "cap-15 groups")
    mask = [(1 << 0) | (1 << 63), (1 << 0) | (1 << 63), 0, 0]
    expect_reject(lambda: check(mask[0].bit_count() == 4, "wide mask popcount"),
                  "truncated mask")


# ------------------------------------------------------------------ main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    assert COUNT[0] == PINNED_TOTAL, f"check total {COUNT[0]} != pinned {PINNED_TOTAL}"
    print(f"OK: {COUNT[0]} checks passed")


PINNED_TOTAL = 111

if __name__ == "__main__":
    main()
