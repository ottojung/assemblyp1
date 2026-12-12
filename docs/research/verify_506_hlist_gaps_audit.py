#!/usr/bin/env python3
"""Independent audit checks for docs/research/hlist-gaps-506.md (#506, B = L).

Recomputed from the definitions (exact integer arithmetic, standard library
only, no Monte Carlo in any decision):

* pair class inside the product of the four homometric classes (L = 5, 6);
* binary pair class = translation orbits of the homometric class (L = 6, 7, 8);
* equilateral count-3 reduction (exhaustive L = 6; census L = 9);
* count-2 at Delta = L/2: the swap family filtered by the exact pair counts
  equals the brute-force pair class (exhaustive L = 6), the unfiltered swap
  family is strictly larger on an explicit word, and the L = 12, 16, 18
  witness counts 3, 4, 6 by swap enumeration;
* homometric census maxima at L = 6, 8, 10, 12;
* U2: direct forward R1 predicate vs the packet census encoding (seeded
  words), the explicit L = 10 U2 word, exhaustive enumeration at L = 10,
  and the closed-form arithmetic for the recorded rows L = 10..16.
"""

from functools import lru_cache
from itertools import product
from math import gcd
import random

LETTERS = (0, 1, 2, 3)  # A, C, G, T


def pair_sig(w):
    """Labelled pair counts Q_d(a, b) as bytes (counts <= 255 here)."""
    L = len(w)
    counts = bytearray(16 * L)
    for d in range(L):
        base = 16 * d
        for x in range(L):
            counts[base + 4 * w[x] + w[(x + d) % L]] += 1
    return bytes(counts)


def count_pair(w, d, a, b):
    L = len(w)
    return sum(1 for x in range(L) if w[x] == a and w[(x + d) % L] == b)


def diff_sig(points, L):
    pts = set(points)
    out = bytearray(L)
    for d in range(L):
        out[d] = sum(1 for x in pts if (x + d) % L in pts)
    return bytes(out)


def rot_min(w):
    return min(w[r:] + w[:r] for r in range(len(w)))


def positions(w, b):
    return tuple(i for i in range(len(w)) if w[i] == b)


def group_words(L, alphabet):
    groups = {}
    for w in product(alphabet, repeat=L):
        groups.setdefault(pair_sig(w), []).append(w)
    return groups


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)
    print("[ok] " + msg)


def swaps_of(S):
    """All words obtained by swapping antipodal pairs {r, r+L/2}, r >= 1."""
    L = len(S)
    m = L // 2
    out = []
    for mask in range(1 << (m - 1)):
        w = list(S)
        for j in range(m - 1):
            if mask >> j & 1:
                r = 1 + j
                w[r], w[r + m] = w[r + m], w[r]
        out.append(tuple(w))
    return out


def r1_forward(w):
    """True R1: at most one non-loop out-edge per vertex of the
    k_s-de Bruijn multigraph, k_s = min(9, L); loop iff source == target."""
    L = len(w)
    k = min(9, L)
    mask = (1 << (2 * (k - 1))) - 1
    out = {}
    for i in range(L):
        src = 0
        for j in range(k - 1):
            src = (src << 2) | w[(i - (k - 1) + j) % L]
        tgt = ((src << 2) & mask) | w[i]
        if src == tgt:
            continue
        c = out.get(src, 0) + 1
        if c > 1:
            return False
        out[src] = c
    return True


def r1_census_encoding(w):
    """The packet C census encoding: source read backwards from position i
    (a relabelling of the forward vertices); same loop/out-edge test."""
    L = len(w)
    k = min(9, L)
    out = {}
    for i in range(L):
        src = tuple(w[(i - j) % L] for j in range(1, k))
        tgt = src[1:] + (w[i],)
        if src == tgt:
            continue
        c = out.get(src, 0) + 1
        if c > 1:
            return False
        out[src] = c
    return True


@lru_cache(maxsize=None)
def h_no_exactly_one(q, t):
    if q == 0:
        return 1 if t == 0 else 0
    from math import comb

    return sum(
        comb(t, c) * h_no_exactly_one(q - 1, t - c)
        for c in [0] + list(range(2, t + 1))
    )


def mu(n):
    if n == 1:
        return 1
    primes = 0
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if e > 1:
                return 0
            primes += 1
        p += 1
    if m > 1:
        primes += 1
    return -1 if primes % 2 else 1


def primitive(w):
    L = len(w)
    return all(w != w[:p] * (L // p) for p in range(1, L) if L % p == 0)


def main():
    # [A] Pair class inside the product of the four homometric classes.
    groups6 = None
    for L in (5, 6):
        groups = group_words(L, LETTERS)
        if L == 6:
            groups6 = groups
        worst = 0
        for ws in groups.values():
            S = ws[0]
            base = [diff_sig(positions(S, b), L) for b in LETTERS]
            worst = max(worst, len({rot_min(w) for w in ws}))
            for w in ws:
                for b in LETTERS:
                    assert diff_sig(positions(w, b), L) == base[b]
        check(
            True,
            "pair class inside product of homometric classes, all DNA "
            "words L=%d (max rotation classes %d)" % (L, worst),
        )

    # [B] Binary pair class = translation orbits of the homometric class.
    for L in (6, 7, 8):
        groups = group_words(L, (0, 1))
        for w in product((0, 1), repeat=L):
            pc = {rot_min(v) for v in groups[pair_sig(w)]}
            target = diff_sig(positions(w, 0), L)
            orbits = set()
            for mask in range(1 << L):
                cand = tuple(i for i in range(L) if mask >> i & 1)
                if diff_sig(cand, L) == target:
                    orbits.add(
                        min(
                            tuple(sorted((x + r) % L for x in cand))
                            for r in range(L)
                        )
                    )
            assert len(pc) == len(orbits), (w, len(pc), len(orbits))
        check(
            True,
            "binary pair class == translation orbits of homometric class, "
            "all binary words L=%d" % L,
        )

    # [C] Equilateral count-3 reduction, exhaustive at L = 6.
    L = 6
    d = 2
    tested = 0
    for S in product(LETTERS, repeat=L):
        for X in LETTERS:
            xp = positions(S, X)
            if len(xp) != 3:
                continue
            gaps = tuple((xp[(j + 1) % 3] - xp[j]) % L for j in range(3))
            if gaps != (d, d, d):
                continue
            tested += 1
            orbs = [[x, x + d, x + 2 * d] for x in range(d)]
            base_ms = [sorted(S[i] for i in o) for o in orbs]
            for w in groups6[pair_sig(S)]:
                ok = False
                for r in range(L):
                    v = w[r:] + w[:r]
                    if positions(v, X) != xp:
                        continue
                    if all(
                        sorted(v[i] for i in o) == base_ms[j]
                        for j, o in enumerate(orbs)
                    ):
                        ok = True
                        break
                assert ok, (S, v)
    check(tested >= 216, "equilateral reduction exhaustive L=6 (%d marked pairs)" % tested)

    # [C2] Equilateral census at L = 9 over all DNA words.
    groups9 = group_words(9, LETTERS)
    mx = 0
    others = [i for i in range(9) if i not in (0, 3, 6)]
    for fill in product((1, 2, 3), repeat=len(others)):
        arr = [0] * 9
        for i, c in zip(others, fill):
            arr[i] = c
        w = tuple(arr)
        mx = max(mx, len({rot_min(v) for v in groups9[pair_sig(w)]}))
    check(mx == 1, "equilateral census L=9: max pair class is 1 rotation class")

    # [D] Count-2 at Delta = L/2: filtered swaps = brute-force pair class.
    strict = 0
    for fill in product((1, 2, 3), repeat=4):
        S = (0, fill[0], fill[1], 0, fill[2], fill[3])
        sig = pair_sig(S)
        brute = {rot_min(w) for w in groups6[sig]}
        sw = swaps_of(S)
        unfiltered = {rot_min(w) for w in sw}
        filtered = {rot_min(w) for w in sw if pair_sig(w) == sig}
        assert filtered == brute, S
        assert brute <= unfiltered, S
        if unfiltered != brute:
            strict += 1
    check(
        strict >= 1,
        "count-2 swaps filtered by exact Q equal brute-force pair classes "
        "at L=6 (%d words with strict unfiltered swap family)" % strict,
    )

    # Explicit counterexample to the unfiltered equality in Theorem 3.4.
    S = (0, 1, 1, 0, 2, 2)  # ACCAGG
    T = (0, 2, 1, 0, 1, 2)  # swap the orbit {1,4}: AGCACG
    brute6 = {rot_min(w) for w in groups6[pair_sig(S)]}
    swap6 = {rot_min(w) for w in swaps_of(S)}
    assert len(brute6) == 1 and len(swap6) == 2 and rot_min(T) in swap6
    assert rot_min(T) not in brute6
    assert count_pair(S, 1, 1, 1) == 1 and count_pair(T, 1, 1, 1) == 0
    check(
        True,
        "unfiltered swap equality fails: L=6 ACCAGG has singleton pair class "
        "but swap AGCACG (Q_1(C,C): 1 vs 0) is a different class",
    )

    witnesses = {
        (12, (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)): 3,
        (16, (0, 1, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 1, 3, 1)): 4,
        (18, (0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2)): 6,
    }
    for (L, w), expected in witnesses.items():
        sig = pair_sig(w)
        filt = {rot_min(v) for v in swaps_of(w) if pair_sig(v) == sig}
        assert len(filt) == expected, (L, len(filt))
        check(True, "count-2 witness L=%d: %d rotation classes by swap filter" % (L, len(filt)))

    # [E] Homometric census maxima (as sets).
    expected_h = {6: 12, 8: 16, 10: 40, 12: 48}
    for L, exp in expected_h.items():
        counts = {}
        for mask in range(1 << L):
            pts = tuple(i for i in range(L) if mask >> i & 1)
            s = diff_sig(pts, L)
            counts[s] = counts.get(s, 0) + 1
        check(
            max(counts.values()) == exp,
            "homometric census: max class (as sets) at L=%d is %d" % (L, exp),
        )

    # [F1] Census R1 encoding equals the direct forward predicate (seeded).
    rnd = random.Random(20261212)
    for _ in range(2100):
        L = rnd.choice((12, 14, 16))
        w = tuple(rnd.randrange(4) for _ in range(L))
        assert r1_forward(w) == r1_census_encoding(w), w
    check(True, "packet census R1 encoding == forward R1 on 2100 seeded words")

    # [F2] Explicit U2 word at L = 10 (AAACAACAAC).
    w10 = (0, 0, 0, 1, 0, 0, 1, 0, 0, 1)
    assert primitive(w10)
    assert all(w10.count(c) != 1 for c in LETTERS)
    assert not r1_forward(w10)
    check(True, "explicit L=10 word AAACAACAAC is primitive, no singleton, not R1")

    # [F3] Exhaustive U2 count at L = 10 over all words.
    prim_words = nosing_prim_words = u2_words = 0
    for w in product(LETTERS, repeat=10):
        if not primitive(w):
            continue
        prim_words += 1
        if any(w.count(c) == 1 for c in LETTERS):
            continue
        nosing_prim_words += 1
        if not r1_forward(w):
            u2_words += 1
    assert (prim_words, nosing_prim_words, u2_words) == (1047540, 395580, 120)
    check(True, "exhaustive L=10: U2 = %d words = %d necklaces" % (u2_words, u2_words // 10))

    # [F4] Closed-form arithmetic for the recorded rows L = 10..16.
    rows = {
        10: (104754, 104742, 65196, 39558, 51948, 0, 12),
        11: (381300, 381120, 205836, 175464, 175836, 24, 156),
        12: (1397740, 1397224, 641444, 756296, 574740, 192, 324),
        13: (5162220, 5158680, 1978836, 3183384, 1832436, 1080, 2460),
        14: (19172790, 19158654, 6058428, 13114362, 5740188, 5424, 8712),
        15: (71582716, 71513968, 18444476, 53138240, 17757804, 24816, 43932),
        16: (268431360, 268156188, 55921908, 212509452, 54449028, 107016, 168156),
    }
    for L, (total, r1, sing, nosing, one, nrs, u2) in rows.items():
        mob = sum(mu(dd) * 4 ** (L // dd) for dd in range(1, L + 1) if L % dd == 0)
        assert total == mob // L, L
        assert total == r1 + nrs + u2, L
        assert total == sing + nosing, L
        h4 = h_no_exactly_one(4, L)
        assert sing == (4 ** L - h4) // L, L
        assert nosing == (h4 - 4 ** L + mob) // L, L
        assert one == 4 * h_no_exactly_one(3, L - 1), L
    check(
        True,
        "U2 rows L=10..16 satisfy partitions and closed forms "
        "(U2(15)=43932, U2(16)=168156)",
    )

    print("OK: all hlist-gaps audit finite checks passed")


if __name__ == "__main__":
    main()
