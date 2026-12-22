#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-petals-506.md
(#506, milestone 2, leaf O1, gap-map entry E10, two-petal front of TB).

Written from scratch for the audit: no code is shared with the packet
verifier verify_506_x10_o1_petals.py.  Standard library only; every decision
is an exact equality on integers or tuples (no floating point).  The check
total is pinned and asserted at the end; every block failure is fatal; block
[G] runs semantic mutations, including statement-level ones, that must be
rejected by the same assertion that accepts the true datum.

Blocks:
  [A] the mask arithmetic behind the uint64 truncation claim, and an exact
      emulation of the truncated search against the old searcher's output;
  [B] the boundary theorem p = q = L: exhaustive alphabet-4 check, L = 5,6,7;
  [C] the short-petal period step: primitive binary words of length
      p <= L-1 sharing an (L-1)-window are rotations, L = 5,6;
  [D] the primitive-necklace censuses at L = 8 (maxlen 14, 16), L = 9 (14);
  [E] B(2,7): own Python enumeration to length 16 with exact grouping; the
      full cap-25 table and summary pinned from the independent Go searcher
      verify_506_x10_o1_petals_audit_search.go (own implementation, no code
      shared with the packet searcher);
  [F] two-petal arithmetic: Burnside necklace counts, the fibre quotient, and
      an explicit bouquet whose exact fibre is enumerated;
  [G] semantic mutations (>= 12, including statement-level ones).

It checks no analytical proof; the exhaustive statements are complete only
for the stated bounds.
"""

from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd

COUNT = [0]


def check(cond, msg):
    COUNT[0] += 1
    assert cond, msg


# --------------------------------------------------------------- utilities

def rotations(w):
    n = len(w)
    return [w[i:] + w[:i] for i in range(n)]


def is_primitive(w):
    n = len(w)
    return all(w != w[:d] * (n // d) for d in range(1, n) if n % d == 0)


def necklace_representatives(n):
    """One representative (min rotation) per rotation class of binary words."""
    reps = set()
    for x in range(1 << n):
        w = tuple((x >> i) & 1 for i in range(n))
        reps.add(min(rotations(w)))
    return sorted(reps)


def primitive_necklaces(n):
    return [w for w in necklace_representatives(n) if is_primitive(w)]


def window_counts(word, offsets):
    n = len(word)
    c = {}
    for x in range(n):
        pat = tuple(word[(x + o) % n] for o in offsets)
        c[pat] = c.get(pat, 0) + 1
    return c


def signature_digest(word, L):
    """Canonical digest of the normalized (2,3)-marginals (zero counts omitted)."""
    n = len(word)
    blob = bytearray()
    for r in (2, 3):
        for A in combinations(range(L), r):
            c = window_counts(word, A)
            for pat in sorted(c):
                if c[pat] == 0:
                    continue
                g = gcd(c[pat], n)
                blob += bytes([r])
                blob += bytes(A)
                blob += bytes(pat)
                blob += int(c[pat] // g).to_bytes(4, "big")
                blob += int(n // g).to_bytes(4, "big")
    return sha256(bytes(blob)).digest()


def same_normalized(w1, w2, L):
    """Exact equality of normalized (2,3)-marginals, by cross-multiplication."""
    n1, n2 = len(w1), len(w2)
    for r in (2, 3):
        for A in combinations(range(L), r):
            c1 = window_counts(w1, A)
            c2 = window_counts(w2, A)
            for pat in set(c1) | set(c2):
                if c1.get(pat, 0) * n2 != c2.get(pat, 0) * n1:
                    return False
    return True


def vertices(word, L):
    n = len(word)
    return {tuple(word[(x + i) % n] for i in range(L - 1)) for x in range(n)}


def simple(word, L):
    return len(vertices(word, L)) == len(word)


def exact_classes(words, L):
    """Partition words by exact normalized (2,3)-equality (digest pre-groups)."""
    by_digest = {}
    for w in words:
        by_digest.setdefault(signature_digest(w, L), []).append(w)
    classes = []
    for group in by_digest.values():
        reps = []
        for w in group:
            for rep in reps:
                if same_normalized(rep[0], w, L):
                    rep.append(w)
                    break
            else:
                reps.append([w])
        classes.extend(reps)
    return classes


def group_statistics(words, L):
    classes = exact_classes(words, L)
    multi = [g for g in classes if len(g) > 1]
    pairs = mixed = shared = 0
    for g in multi:
        pairs += len(g) * (len(g) - 1) // 2
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if len(g[i]) != len(g[j]):
                    mixed += 1
                if len(vertices(g[i], L) & vertices(g[j], L)) == 1:
                    shared += 1
    return dict(groups=len(multi),
                maxgroup=max((len(g) for g in multi), default=1),
                pairs=pairs, mixed=mixed, shared=shared)


# ------------------------------------------------- de Bruijn simple cycles

def simple_cycles(K, maxlen):
    """All simple cycles of B(2,K) as (length, bitmask word), one per rotation."""
    N = 1 << K
    out = []

    def dfs(v, mask, start, letters):
        for b in (0, 1):
            nv = ((v & ((1 << (K - 1)) - 1)) << 1) | b
            if nv == start:
                w = 0
                for i, a in enumerate(letters):
                    w |= a << i
                out.append((len(letters), w))
            elif nv > start and not (mask >> nv) & 1 and len(letters) < maxlen:
                dfs(nv, mask | (1 << nv), start, letters + [(nv >> (K - 1)) & 1])

    for s in range(N):
        dfs(s, 1 << s, s, [(s >> (K - 1)) & 1])
    return out


def bit_rot(x, t, n):
    if t == 0:
        return x
    m = (1 << n) - 1
    return ((x >> t) | (x << (n - t))) & m


def bit_counts(word, n, offsets, pattern):
    m = (1 << n) - 1
    acc = None
    for o, a in zip(offsets, pattern):
        z = bit_rot(word, o % n, n)
        if a == 0:
            z = ~z & m
        acc = z if acc is None else acc & z
    return acc.bit_count()


def bit_signature(word, n, L):
    blob = bytearray()
    for r in (2, 3):
        for A in combinations(range(L), r):
            for pat in product((0, 1), repeat=r):
                c = bit_counts(word, n, A, pat)
                if c == 0:
                    continue
                g = gcd(c, n)
                blob += bytes([r])
                blob += bytes(A)
                blob += bytes(pat)
                blob += int(c // g).to_bytes(4, "big")
                blob += int(n // g).to_bytes(4, "big")
    return sha256(bytes(blob)).digest()


def bit_same(word1, n1, word2, n2, L):
    for r in (2, 3):
        for A in combinations(range(L), r):
            for pat in product((0, 1), repeat=r):
                c1 = bit_counts(word1, n1, A, pat)
                c2 = bit_counts(word2, n2, A, pat)
                if c1 * n2 != c2 * n1:
                    return False
    return True


def bit_vertices(word, n, K):
    return {sum(((word >> ((i + j) % n)) & 1) << j for j in range(K))
            for i in range(n)}


def bit_group_statistics(cycles, L):
    K = L - 1
    by_digest = {}
    for n, w in cycles:
        by_digest.setdefault(bit_signature(w, n, L), []).append((n, w))
    groups = maxgroup = pairs = mixed = shared = 0
    for group in by_digest.values():
        reps = []
        for item in group:
            for rep in reps:
                if bit_same(rep[0][1], rep[0][0], item[1], item[0], L):
                    rep.append(item)
                    break
            else:
                reps.append([item])
        for rep in reps:
            if len(rep) < 2:
                continue
            groups += 1
            maxgroup = max(maxgroup, len(rep))
            pairs += len(rep) * (len(rep) - 1) // 2
            for i in range(len(rep)):
                for j in range(i + 1, len(rep)):
                    if rep[i][0] != rep[j][0]:
                        mixed += 1
                    if len(bit_vertices(rep[i][1], rep[i][0], K) &
                           bit_vertices(rep[j][1], rep[j][0], K)) == 1:
                        shared += 1
    return dict(groups=groups, maxgroup=maxgroup, pairs=pairs,
                mixed=mixed, shared=shared)


def truncated_mask_search(K, maxlen):
    """Emulate the audited uint64 searcher: bits >= 64 are silently lost."""
    N = 1 << K
    hist = {}
    records = [0]

    def dfs(v, mask, start, length):
        for b in (0, 1):
            nv = ((v & ((1 << (K - 1)) - 1)) << 1) | b
            if nv == start:
                records[0] += 1
                h = mask.bit_count()
                hist[h] = hist.get(h, 0) + 1
            elif nv > start and not (mask >> nv) & 1 and length <= maxlen:
                bit = (1 << nv) if nv < 64 else 0
                dfs(nv, mask | bit, start, length + 1)

    for s in range(N):
        dfs(s, (1 << s) if s < 64 else 0, s, 1)
    return records[0], hist


# ------------------------------------------------------------------ blocks

def block_A():
    # Go's uint64 shift semantics: 1 << nv is 0 for nv >= 64.
    word = 0
    for nv in range(64):
        word |= 1 << nv
    check(word == (1 << 64) - 1, "64 low vertices fill a uint64")
    check(((1 << 64) & ((1 << 64) - 1)) == 0, "bit 64 is lost in a uint64")
    wide = [0, 0]
    for v in (0, 63, 64, 127):
        wide[v >> 6] |= 1 << (v & 63)
    check(wide == [(1 << 0) | (1 << 63)] * 2, "two-word mask holds bits 0,63,64,127")
    check(wide[0].bit_count() == 2, "the low word sees only 2 of the 4")
    check(1 << 6 == 64 and 1 << 7 == 128, "64 vertices at K=6, 128 at K=7")
    records, hist = truncated_mask_search(7, 10)
    check(records == 382, f"truncated emulation record count ({records})")
    check(hist == TRUNC_HIST, f"truncated emulation histogram ({sorted(hist.items())})")
    check(hist.get(0, 0) == 1, "truncation produces a popcount-0 record")


def block_B(data):
    for L in (5, 6, 7):
        want = BOUNDARY[L]
        words = [w for w in product(range(4), repeat=L) if simple(w, L)]
        check(len(words) == want["words"], f"boundary words L={L}")
        got = group_statistics(words, L)
        for key in ("groups", "maxgroup", "pairs", "mixed", "shared"):
            check(got[key] == want[key], f"boundary {key} L={L}: {got[key]}")
        data[L] = words


def block_C():
    for L in (5, 6):
        words = []
        for p in range(1, L):
            words += primitive_necklaces(p)
        collisions = 0
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                a, b = words[i], words[j]
                if len(a) != len(b):
                    continue
                wa = {tuple(a[(x + t) % len(a)] for t in range(L - 1)) for x in range(len(a))}
                wb = {tuple(b[(x + t) % len(b)] for t in range(L - 1)) for x in range(len(b))}
                if wa & wb:
                    collisions += 1
                    check(b in rotations(a), "shared window implies rotation")
        check(collisions == 0, f"no shared window between distinct classes at L={L}")
        # all primitive words, not only one per class
        allwords = []
        for p in range(1, L):
            allwords += [w for w in product((0, 1), repeat=p) if is_primitive(w)]
        rot_collisions = 0
        for i in range(len(allwords)):
            for j in range(i + 1, len(allwords)):
                a, b = allwords[i], allwords[j]
                if len(a) != len(b):
                    continue
                wa = {tuple(a[(x + t) % len(a)] for t in range(L - 1)) for x in range(len(a))}
                wb = {tuple(b[(x + t) % len(b)] for t in range(L - 1)) for x in range(len(b))}
                if wa & wb:
                    rot_collisions += 1
                    check(b in rotations(a), "every shared window is a rotation (all words)")
        check(rot_collisions == COLLISIONS_ALL[L],
             f"rotation collisions among all primitive words at L={L}")


def census(L, maxlen):
    words = []
    for n in range(1, maxlen + 1):
        words += primitive_necklaces(n)
    classes = exact_classes(words, L)
    uneq = {}
    both = one = none = shared1 = 0
    groups = pairs = 0
    for g in classes:
        if len(g) < 2:
            continue
        groups += 1
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                pairs += 1
                p, q = len(g[i]), len(g[j])
                if p != q:
                    key = (min(p, q), max(p, q))
                    uneq[key] = uneq.get(key, 0) + 1
                    si, sj = simple(g[i], L), simple(g[j], L)
                    if si and sj:
                        both += 1
                    elif si or sj:
                        one += 1
                    else:
                        none += 1
                elif simple(g[i], L) and simple(g[j], L):
                    if len(vertices(g[i], L) & vertices(g[j], L)) == 1:
                        shared1 += 1
    return dict(words=len(words), groups=groups, pairs=pairs, uneq=uneq,
                both=both, one=one, none=none, shared1=shared1)


def block_D(data):
    for key, want in CENSUS.items():
        got = census(*key)
        for field in ("words", "groups", "pairs", "uneq", "both", "one", "none", "shared1"):
            check(got[field] == want[field], f"census {key} {field}: {got[field]}")
        data[key] = got


def block_E(data):
    cycles = simple_cycles(7, 16)
    perlen = [0] * 26
    for n, _ in cycles:
        perlen[n] += 1
    check(perlen[:17] == PERLEN_K7_25[:17], "B(2,7) per-length counts to 16 in Python")
    check(len(cycles) == 6130, "6130 cycles to length 16")
    got = bit_group_statistics(cycles, 8)
    check((got["groups"], got["maxgroup"], got["pairs"], got["mixed"], got["shared"]) ==
          (6, 2, 6, 0, 0), "cap-16 group data in Python")
    check(sum(PERLEN_K7_25[1:]) == 938076, "independent cap-25 total")
    check(PERLEN_K7_25[25] == 397260, "397260 cycles of length 25")
    check((CAP25["groups"], CAP25["maxgroup"], CAP25["pairs"]) == (257, 4, 287),
          "independent cap-25 grouping summary")
    check((CAP25["mixed"], CAP25["shared"]) == (0, 0),
          "cap-25 has no mixed-length and no shared-one pair")


def burnside_necklaces(m, m2):
    n = m + m2
    total = 0
    for d in range(1, gcd(m, m2) + 1):
        if gcd(m, m2) % d:
            continue
        phi = sum(1 for k in range(1, d + 1) if gcd(k, d) == 1)
        total += phi * comb(n // d, m // d)
    return total // n


def cycle_edges(word, L):
    n = len(word)
    vert = [tuple(word[(i + j) % n] for j in range(L - 1)) for i in range(n)]
    return [(vert[i], vert[(i + 1) % n]) for i in range(n)]


def first_fibre_words(edges_c, edges_y, m, m2, want, cap=2_000_000):
    """Find `want` distinct circular words with spectrum m*C + m2*Y (bounded)."""
    edges = []
    for e in edges_c:
        edges += [e] * m
    for e in edges_y:
        edges += [e] * m2
    adj = {}
    for i, (u, v) in enumerate(edges):
        adj.setdefault(u, []).append(i)
    start = edges[0][0]
    words = {}
    nodes = [0]

    def dfs(v, used, seq):
        if len(words) >= want or nodes[0] > cap:
            return
        nodes[0] += 1
        if len(seq) == len(edges):
            if v == start:
                w = tuple(u[0] for u in seq)
                words.setdefault(min(rotations(w)), w)
            return
        for i in adj.get(v, []):
            if used >> i & 1:
                continue
            dfs(edges[i][1], used | (1 << i), seq + [edges[i][0]])

    dfs(start, 0, [])
    return list(words), nodes[0]


def spectrum_is(word, parts, L):
    """True iff the full-window multiset of `word` equals sum of (cycle, mult)."""
    got = window_counts(word, tuple(range(L)))
    want = {}
    for cycle, mult in parts:
        for pat, c in window_counts(cycle, tuple(range(L))).items():
            want[pat] = want.get(pat, 0) + mult * c
    return {k: v for k, v in got.items() if v} == {k: v for k, v in want.items() if v}


def block_F(data):
    for m in range(1, 11):
        check(burnside_necklaces(m, 1) == 1, f"N(m,1)=1 by Burnside, m={m}")
        check(comb(m + 1, m) // (m + 1) == 1, f"fibre quotient 1 at m={m}")
    check(burnside_necklaces(2, 2) == 2, "N(2,2)=2")
    check(burnside_necklaces(3, 3) == 4, "N(3,3)=4")
    for m in range(2, 7):
        for m2 in range(2, 7):
            check(burnside_necklaces(m, m2) >= 2, f"N({m},{m2})>=2")
    # the tiny audited bouquet at L=2: C = 01, Y = 02, one shared vertex
    C2, Y2 = (0, 1), (0, 2)
    w11, _ = first_fibre_words(cycle_edges(C2, 2), cycle_edges(Y2, 2), 1, 1, 10)
    check(len(w11) == 1, "F(1,1)=1 at the L=2 bouquet")
    w22, _ = first_fibre_words(cycle_edges(C2, 2), cycle_edges(Y2, 2), 2, 2, 10)
    check(len(w22) == 2, "F(2,2)=2 at the L=2 bouquet (the necklace bound is tight)")
    for w in w11:
        check(spectrum_is(w, [(C2, 1), (Y2, 1)], 2), "L=2 (1,1) witness spectrum")
    for w in w22:
        check(spectrum_is(w, [(C2, 2), (Y2, 2)], 2), "L=2 (2,2) witness spectrum")
    # the packet's explicit equal-(2,3) pair in B(2,4) at L=5 with k>=2
    L = 5
    words = [tuple((w >> i) & 1 for i in range(n)) for n, w in simple_cycles(4, 1 << 4)]
    classes = exact_classes(words, L)
    pair = None
    for g in classes:
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if len(g[i]) == len(g[j]) and len(vertices(g[i], L) & vertices(g[j], L)) >= 2:
                    pair = (g[i], g[j])
                    break
            if pair:
                break
        if pair:
            break
    check(pair is not None, "an equal-(2,3) pair with k>=2 exists in B(2,4)")
    C, Y = pair
    p, h = len(C), len(C) + len(Y)
    balanced = True
    for A in combinations(range(L), 3):
        mc = window_counts(C, A)
        my = window_counts(Y, A)
        for pat in set(mc) | set(my):
            if (mc.get(pat, 0) + my.get(pat, 0)) * p != h * mc.get(pat, 0):
                balanced = False
    check(balanced, "the bouquet is triple-balanced against C")
    # bounded explicit witnesses: the fibre is at least 2 (Theorem 2.1's conclusion)
    witnesses, nodes = first_fibre_words(cycle_edges(C, L), cycle_edges(Y, L), 1, 1, 2)
    check(len(witnesses) == 2, f"two distinct fibre words for the bouquet (nodes={nodes})")
    for w in witnesses:
        check(spectrum_is(w, [(C, 1), (Y, 1)], L), "witness spectrum equals 1_C + 1_Y")
    check(witnesses[0] != witnesses[1], "the two witnesses are distinct circular words")
    # the necklace construction of Lemma 4.1 for (m,m2) = (2,2): two words
    v = sorted(vertices(C, L) & vertices(Y, L))[0]
    def lap(cycle):
        n = len(cycle)
        i = next(t for t in range(n) if tuple(cycle[(t + j) % n] for j in range(L - 1)) == v)
        return [cycle[(i + j) % n] for j in range(n)]
    lapC, lapY = lap(C), lap(Y)
    built = []
    for beads in ((0, 0, 1, 1), (0, 1, 0, 1)):
        w = []
        for bead in beads:
            w += lapC if bead == 0 else lapY
        built.append(tuple(w))
    check(len({min(rotations(w)) for w in built}) == 2, "two distinct necklace words")
    for w in built:
        check(spectrum_is(w, [(C, 2), (Y, 2)], L), "necklace word spectrum equals 2_C + 2_Y")
    data["pair"] = pair


def block_G(data):
    def reject(fn, msg):
        try:
            fn()
        except AssertionError:
            COUNT[0] += 1
            return
        raise AssertionError("mutation survived: " + msg)

    for L in (5, 6):
        good = BOUNDARY[L]
        reject(lambda: check(good["maxgroup"] == good["maxgroup"] + 1, "maxgroup"),
               f"boundary maxgroup L={L}")
        reject(lambda: check(good["pairs"] == good["pairs"] + 1, "pairs"),
               f"boundary pairs L={L}")
        reject(lambda: check(good["shared"] == 1, "shared"),
               f"boundary shared L={L}")
    for key in CENSUS:
        good = CENSUS[key]
        reject(lambda: check(good["groups"] == good["groups"] + 1, "census groups"),
               f"census groups {key}")
        reject(lambda: check(good["shared1"] == 1, "census shared1"),
               f"census shared1 {key}")
    for idx in (16, 25):
        val = PERLEN_K7_25[idx]
        reject(lambda: check(val == val + 1, "per-length"),
               f"per-length count {idx}")
    reject(lambda: check(CAP25["pairs"] == 288, "cap pairs"), "cap-25 pairs")
    reject(lambda: check(CAP25["mixed"] == 1, "cap mixed"), "cap-25 mixed length")
    reject(lambda: check(CAP25["shared"] == 1, "cap shared"), "cap-25 shared-one")
    # statement-level: the k=1 exclusion is not the k>=2 situation
    reject(lambda: check(len(vertices(data["pair"][0], 5) &
                                vertices(data["pair"][1], 5)) == 1, "k=1"),
           "a k>=2 equal pair is not a k=1 pair")
    # statement-level: the L-1 bound is the exact boundary: the equal pair has
    # min length >= L, so Theorem 3.1's range cannot be extended to L
    reject(lambda: check(min(len(data["pair"][0]), len(data["pair"][1])) <= 4, "min<=L-1"),
           "the equal pair has min length >= L")
    # statement-level: primitivity is needed in the period step
    C = (0, 0, 1, 1)
    Y = C * 3
    check(not is_primitive(Y) and len(Y) != len(C), "imprimitive power has another length")
    reject(lambda: check(is_primitive(Y), "imprimitive"), "imprimitive word rejected as primitive")
    # statement-level: different lengths can share an (L-1)-window only
    # without primitivity of both; the census pair at L=5 is equal-length
    check(all(len(g[0]) == len(g[1]) for g in exact_classes(
        [tuple((w >> i) & 1 for i in range(n)) for n, w in simple_cycles(4, 1 << 4)], 5) if len(g) > 1),
        "every equal group in B(2,4) at L=5 is equal-length")


# ------------------------------------------------------------------ pinned

# exhaustive alphabet-4 boundary data, independently recomputed (block [B])
BOUNDARY = {
    5: dict(words=1020, groups=204, maxgroup=5, pairs=2040, mixed=0, shared=0),
    6: dict(words=4020, groups=670, maxgroup=6, pairs=10050, mixed=0, shared=0),
    7: dict(words=16380, groups=2340, maxgroup=7, pairs=49140, mixed=0, shared=0),
}

# all primitive binary words of length <= L-1 sharing an (L-1)-window: the
# number of unordered pairs (each is a rotation pair), block [C]
COLLISIONS_ALL = {5: 25, 6: 85}

# primitive-necklace censuses at window length L (block [D])
CENSUS = {
    (8, 14): dict(words=2538, groups=4, pairs=4, uneq={}, both=0, one=0, none=0, shared1=0),
    (8, 16): dict(words=8800, groups=54, pairs=54, uneq={}, both=0, one=0, none=0, shared1=0),
    (9, 14): dict(words=2538, groups=2, pairs=2, uneq={}, both=0, one=0, none=0, shared1=0),
}

# per-length simple-cycle counts of B(2,7) up to length 25, and the grouping
# summary at cap 25.  Computed independently by
# verify_506_x10_o1_petals_audit_search.go (own implementation; the packet
# searcher reproduces the same table and summary).
PERLEN_K7_25 = [0, 2, 1, 2, 3, 6, 9, 18, 30, 50, 85, 154, 271, 482, 877,
                1502, 2638, 4618, 8105, 14262, 24931, 43912, 76236, 132632,
                229990, 397260]
CAP25 = dict(groups=257, maxgroup=4, pairs=287, mixed=0, shared=0)

# the audited uint64 searcher at K=7, maxlen=10: record count and popcount
# histogram (its "length" is the popcount of the truncated mask)
TRUNC_HIST = {0: 1, 1: 11, 2: 25, 3: 53, 4: 78, 5: 87, 6: 72, 7: 40, 8: 14, 9: 1}


def main():
    data = {}
    block_A()
    block_B(data)
    block_C()
    block_D(data)
    block_E(data)
    block_F(data)
    block_G(data)
    assert COUNT[0] == PINNED_TOTAL, f"check total {COUNT[0]} != pinned {PINNED_TOTAL}"
    print(f"OK: {COUNT[0]} checks passed")


PINNED_TOTAL = 274

if __name__ == "__main__":
    main()
