#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-share-506.md (#506, O1).

Written from the definitions for this audit; it shares no code with the
packet's verifier verify_506_x10_o1_share.py.  Standard library only;
exact integers and Fractions; no floating point in any decision.

Independent methods
-------------------
* Binary cycles are generated as aperiodic necklaces (Fredericksen-Kessler-
  Maiorana recursion), filtered by distinct cyclic (L-1)-mers.  Normalized
  degree-r marginals for binary words are compared through population
  counts of ANDs of integer rotations, reduced entry by entry.
* The complete binary L = 6 universe is generated directly as the simple
  cycles of B(2,5) by a minimum-vertex DFS (30176 cycles).  Its fibre
  quotients use a contracted arborescence determinant: contracting the
  non-shared segments of the two cycles leaves two directed cycles on the
  k shared vertices, whose Laplacian minor is computed by Bareiss
  elimination; the quotient is t_w / 2^{shared edges} at (1,1) (the
  prod (out-1)! factor is 1 there).  The contraction is validated against
  the uncontracted determinant on the extremal pairs.
* Spectrum fibres are counted by capped edge-type Euler DFS.
* Truth searches use distinct edge-type spectrum cycles (no parallel-arc
  multiplicities), so their "cycles tested" counts are the distinct-cycle
  counts, not the packet verifier's multiplicity-weighted counts.

Checks:
  [A] constants/cutoffs (L* = 91154, L = 400 thresholds) and binary
      necklace counts by brute-force rotation classes;
  [B] fibre examples (L = 2 bouquet, L = 4 pair, L = 6 mechanism), plus a
      vertex-disjoint pair with fibre 0 (the Lemma 4.1 gap witness);
  [C] the two-petal numerator formula with the m2 factor;
  [D] the p = 401 pair (degree-2 equality, degree-3 witness);
  [E] pair tables (5,2,18), (6,2,18), (7,2,16), (7,2,24), (8,2,22);
  [F] the L = 6 shared-one degree-2 pair 0001011 / 0001101;
  [G] truth searches (4,2,16), (5,2,16), (7,2,20);
  [H] the complete B(2,5) universe: 29384 pairs, none sharing one vertex,
      336 degree-4-equal pairs (all edge-sharing, none degree-5-equal),
      quotient minima 4 (all pairs) and 2048 (degree-4-equal pairs),
      2 shared-one degree-2 pairs;
  [I] shared-one degree-2 scans (6,2,18), (7,2,16), (8,2,18), (9,2,18),
      (10,2,20);
  [J] the DNA shared-one scan (4,4,12).
"""
import collections
import itertools
import sys
from fractions import Fraction
from math import gcd

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        print("[FAIL]", name)


def popcnt(x):
    return x.bit_count() if hasattr(int, "bit_count") else bin(x).count("1")


# ------------------------------------------------------------ binary words
def rotl_int(x, t, n):
    """Rotate bit i to bit i-t (so bit i of result is word[i+t])."""
    if n == 0:
        return 0
    t %= n
    if t == 0:
        return x
    mask = (1 << n) - 1
    return ((x >> t) | (x << (n - t))) & mask


def word_to_int(w):
    x = 0
    for i, b in enumerate(w):
        if b:
            x |= 1 << i
    return x


def int_to_word(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def primitive_necklaces_int(n):
    """Aperiodic binary necklaces of length n as ints (bit i = letter i)."""
    a = [0] * (n + 1)

    def gen(t, p):
        if t > n:
            if p == n:
                x = 0
                for i in range(1, n + 1):
                    if a[i]:
                        x |= 1 << (i - 1)
                yield x
            return
        a[t] = a[t - p]
        yield from gen(t + 1, p)
        if a[t - p] < 1:
            a[t] = 1
            yield from gen(t + 1, t)

    yield from gen(1, 1)


def rotations_of(x, n, L):
    return [rotl_int(x, t, n) for t in range(L)]


def pattern_counts(rots, offs, n):
    """Counts of all 2^|offs| patterns for binary rotations rots."""
    mask = (1 << n) - 1
    out = []
    for pat in range(1 << len(offs)):
        z = mask
        for j, o in enumerate(offs):
            if (pat >> j) & 1:
                z &= rots[o]
            else:
                z &= (~rots[o]) & mask
        out.append(popcnt(z))
    return out


def norm_sig_bits(x, n, r, L):
    """Normalized degree-r signature (bytes) for a binary word int."""
    rots = rotations_of(x, n, L)
    vals = bytearray()
    for rest in itertools.combinations(range(1, L), r - 1):
        full = (0,) + rest
        for c in pattern_counts(rots, full, n):
            g = gcd(c, n)
            vals.append(c // g)
            vals.append(n // g)
    return bytes(vals)


def balanced_bits(x, n, y, p, L, maxdeg=3):
    """True iff binary words x (len n) and y (len p) agree at degrees <= maxdeg."""
    rx = rotations_of(x, n, L)
    ry = rotations_of(y, p, L)
    for r in range(1, maxdeg + 1):
        for rest in itertools.combinations(range(1, L), r - 1):
            full = (0,) + rest
            cx = pattern_counts(rx, full, n)
            cy = pattern_counts(ry, full, p)
            for a, b in zip(cx, cy):
                if a * p != b * n:
                    return False
    return True


def vertex_mask_bits(x, n, L):
    """Bitmask over (L-1)-mer codes (bit j of code = letter j) present in x."""
    m = L - 1
    if m == 0:
        return 1
    # repeated bits
    y = x
    shift = n
    while shift < n + m:
        y |= x << shift
        shift += n
    vmask = (1 << m) - 1
    seen = 0
    for i in range(n):
        seen |= 1 << ((y >> i) & vmask)
    return seen


def distinct_mers_bits(x, n, m):
    """True iff the n cyclic m-mers of x are pairwise distinct."""
    if m == 0:
        return n == 1
    y = x
    shift = n
    while shift < n + m:
        y |= x << shift
        shift += n
    vmask = (1 << m) - 1
    seen = 0
    for i in range(n):
        bit = 1 << ((y >> i) & vmask)
        if seen & bit:
            return False
        seen |= bit
    return True


def binary_simple_cycles(L, nmax, nmin=1):
    """Primitive necklaces length nmin..nmax with distinct (L-1)-mers."""
    out = []
    for n in range(nmin, nmax + 1):
        for x in primitive_necklaces_int(n):
            if distinct_mers_bits(x, n, L - 1):
                out.append((x, n, vertex_mask_bits(x, n, L)))
    return out


# ------------------------------------------------------- tuple words/fibres
def cyclic_windows(word, L):
    n = len(word)
    return [tuple(word[(i + j) % n] for j in range(L)) for i in range(n)]


def win_counter(word, L):
    return collections.Counter(cyclic_windows(word, L))


def vertex_set_t(word, L):
    return {w[:-1] for w in cyclic_windows(word, L)}


def edge_set_t(word, L):
    return set(cyclic_windows(word, L))


def fibre_words_from_counter(cnt, cap=None):
    """Rotation classes of words with given L-window multiset (capped DFS)."""
    adj = collections.defaultdict(dict)
    for e, c in cnt.items():
        if c > 0:
            u, v = e[:-1], e[1:]
            adj[u][v] = adj[u].get(v, 0) + c
            adj.setdefault(v, {})
    total = sum(cnt.values())
    if total == 0:
        return set()
    start = min(adj)
    words = set()
    path = []

    def dfs(v):
        if cap is not None and len(words) >= cap:
            return
        if len(path) == total:
            if v == start:
                w = tuple(e[0] for e in path)
                words.add(min(w[i:] + w[:i] for i in range(len(w))))
            return
        for u, c in list(adj[v].items()):
            if c > 0:
                adj[v][u] -= 1
                path.append(v + (u[-1],))
                dfs(u)
                path.pop()
                adj[v][u] += 1
                if cap is not None and len(words) >= cap:
                    return

    dfs(start)
    return words


def scaled_counter(word, L, mult):
    return collections.Counter({k: mult * v for k, v in win_counter(word, L).items()})


def marg_t(word, offs):
    n = len(word)
    return collections.Counter(tuple(word[(x + o) % n] for o in offs) for x in range(n))


# ------------------------------------------------------------------- [A]
def sec_A():
    alpha = Fraction(59, 56)
    V3 = 9 * alpha ** 6 + Fraction(1, 4)
    V4 = 16 * alpha ** 8 + Fraction(1, 4)
    Cprime = 1252698796
    den = 560 * V4
    Lstar = (Cprime * den.denominator) // den.numerator
    check(Lstar == 91154, "[A1] L* = 91154")
    check(den * Lstar <= Cprime < den * (Lstar + 1), "[A2] L* is the exact floor")
    check(560 * V4 * 400 < Cprime, "[A3] quadruple threshold < 1 at L = 400")
    check(560 * V3 * 400 < Cprime, "[A4] triple threshold < 1 at L = 400")
    # necklace counts by brute force over rotation classes of binary strings
    for m in range(1, 7):
        for m2 in range(1, 7):
            n = m + m2
            classes = set()
            for ones in itertools.combinations(range(n), m):
                w = [0] * n
                for i in ones:
                    w[i] = 1
                t = tuple(w)
                classes.add(min(t[i:] + t[:i] for i in range(n)))
            N = len(classes)
            if min(m, m2) == 1:
                check(N == 1, f"[A5] N({m},{m2}) = 1 (got {N})")
            else:
                check(N >= 2, f"[A6] N({m},{m2}) >= 2 (got {N})")
    # aperiodic necklace sanity for the generator used below
    expect = {1: 2, 2: 1, 3: 2, 4: 3, 5: 6, 6: 9, 7: 18, 8: 30, 9: 56, 10: 99}
    for n, e in expect.items():
        check(len(list(primitive_necklaces_int(n))) == e, f"[A7] aperiodic necklaces n={n}: {e}")


# ------------------------------------------------------------------- [B]
def sec_B():
    L = 2
    C, Y = (0, 1), (0, 2)
    check(len(vertex_set_t(C, L) & vertex_set_t(Y, L)) == 1, "[B1] bouquet shares one vertex")
    check(not (edge_set_t(C, L) & edge_set_t(Y, L)), "[B2] bouquet edge-disjoint")
    cnt = win_counter(C, L) + win_counter(Y, L)
    check(fibre_words_from_counter(cnt) == {(0, 1, 0, 2)}, "[B3] bouquet (1,1) fibre {(0,1,0,2)}")
    cnt22 = scaled_counter(C, L, 2) + scaled_counter(Y, L, 2)
    check(len(fibre_words_from_counter(cnt22)) == 2, "[B4] bouquet (2,2) fibre 2")
    # vertex-disjoint pair: fibre empty (Lemma 4.1 needs a shared vertex)
    D = (2, 3)
    check(len(vertex_set_t(C, L) & vertex_set_t(D, L)) == 0, "[B5] disjoint pair shares no vertex")
    check(not (edge_set_t(C, L) & edge_set_t(D, L)), "[B6] disjoint pair edge-disjoint")
    cntd = win_counter(C, L) + win_counter(D, L)
    check(len(fibre_words_from_counter(cntd)) == 0, "[B7] disjoint pair (1,1) fibre 0 < N(1,1)")
    cntd22 = scaled_counter(C, L, 2) + scaled_counter(D, L, 2)
    check(len(fibre_words_from_counter(cntd22)) == 0, "[B8] disjoint pair (2,2) fibre 0 < N(2,2)")
    # L = 4 edge-disjoint pair sharing two vertices
    L = 4
    A, B = (0, 0, 1), (0, 0, 0, 1, 1)
    check(len(vertex_set_t(A, L) & vertex_set_t(B, L)) == 2, "[B9] L4 pair shares two vertices")
    check(not (edge_set_t(A, L) & edge_set_t(B, L)), "[B10] L4 pair edge-disjoint")
    for (m, m2, e) in [(1, 1, 2), (2, 1, 3), (1, 2, 3), (2, 2, 10)]:
        cnt = scaled_counter(A, L, m) + scaled_counter(B, L, m2)
        got = len(fibre_words_from_counter(cnt, cap=1000))
        check(got == e, f"[B11] L4 pair ({m},{m2}) fibre {e} (got {got})")
    # L = 6 mechanism: edge-disjoint, four shared vertices
    L = 6
    Cm, Wm = tuple("AAACAACCCACC"), tuple("AAACCACCCAAC")
    check(len(vertex_set_t(Cm, L) & vertex_set_t(Wm, L)) == 4, "[B12] mechanism shares four vertices")
    check(not (edge_set_t(Cm, L) & edge_set_t(Wm, L)), "[B13] mechanism edge-disjoint")
    for (m, m2, e) in [(1, 1, 4), (2, 1, 15), (1, 2, 15), (2, 2, 164)]:
        cnt = scaled_counter(Cm, L, m) + scaled_counter(Wm, L, m2)
        got = len(fibre_words_from_counter(cnt, cap=1000))
        check(got == e, f"[B14] mechanism ({m},{m2}) fibre {e} (got {got})")


# ------------------------------------------------------------------- [C]
def sec_C():
    L = 2
    C, Y = (0, 1), (0, 2)
    p = r = 2
    for (m, m2) in [(1, 2), (2, 1), (2, 3), (3, 2)]:
        h = m * p + m2 * r
        cnt = scaled_counter(C, L, m) + scaled_counter(Y, L, m2)
        ok = True
        for key in set(marg_t(C, (0, 1))) | set(marg_t(Y, (0, 1))):
            lhs = abs(p * cnt[key] - marg_t(C, (0, 1)).get(key, 0) * h)
            rhs = p * m2 * abs(marg_t(Y, (0, 1)).get(key, 0)
                               - Fraction(r, p) * marg_t(C, (0, 1)).get(key, 0))
            if lhs != rhs:
                ok = False
        check(ok, f"[C1] numerator formula at (m,m2)=({m},{m2})")
    # the formula without the m2 factor fails at (1,2), key (0,2)
    m, m2 = 1, 2
    h = m * p + m2 * r
    cnt = scaled_counter(C, L, m) + scaled_counter(Y, L, m2)
    key = (0, 2)
    lhs = abs(p * cnt[key] - marg_t(C, (0, 1)).get(key, 0) * h)
    rhs_nom2 = p * abs(marg_t(Y, (0, 1)).get(key, 0)
                       - Fraction(r, p) * marg_t(C, (0, 1)).get(key, 0))
    check(lhs != rhs_nom2, "[C2] m2 factor is necessary")


# ------------------------------------------------------------------- [D]
def sec_D():
    L = 400
    C = tuple("A" * 397 + "CACC")
    Y = tuple("A" * 397 + "CCAC")
    check(len(C) == 401 and len(Y) == 401, "[D1] p = 401 lengths")
    eq2 = all(marg_t(C, (0, t)) == marg_t(Y, (0, t)) for t in range(1, L))
    check(eq2, "[D2] p=401 pair: degree-2 marginals equal at every lag")
    mc = marg_t(C, (0, 1, 3)).get(("A", "C", "A"), 0)
    my = marg_t(Y, (0, 1, 3)).get(("A", "C", "A"), 0)
    check(mc == 1 and my == 2, f"[D3] p=401 degree-3 witness offsets (0,1,3) ACA: {mc} vs {my}")
    # small unbalanced witness: a triple of B absent from A
    L4 = 4
    A, B = (0, 0, 1), (0, 0, 0, 1, 1)
    bad = None
    for s, t in itertools.combinations(range(1, L4), 2):
        ma, mb = marg_t(A, (0, s, t)), marg_t(B, (0, s, t))
        for key in mb:
            if ma.get(key, 0) == 0:
                bad = (s, t, key)
    check(bad is not None, "[D4] unbalanced L4 pair has a B-triple absent from A")
    check(not balanced_bits(word_to_int(A), 3, word_to_int(B), 5, L4, 3),
          "[D5] L4 pair is not triple-balanced")


# ------------------------------------------------------------- pair tables
def pair_table(L, nmax):
    cycles = binary_simple_cycles(L, nmax)
    groups = collections.defaultdict(list)
    for idx, (x, n, vm) in enumerate(cycles):
        groups[norm_sig_bits(x, n, 2, L)].append(idx)
    pairs = []
    hist = collections.Counter()
    for grp in groups.values():
        if len(grp) < 2:
            continue
        by3 = collections.defaultdict(list)
        for idx in grp:
            x, n, vm = cycles[idx]
            by3[norm_sig_bits(x, n, 3, L)].append(idx)
        for g3 in by3.values():
            if len(g3) < 2:
                continue
            for i, j in itertools.combinations(g3, 2):
                xi, ni, vmi = cycles[i]
                xj, nj, vmj = cycles[j]
                if gcd(ni, nj) == 1:
                    continue
                pairs.append((i, j))
                hist[popcnt(vmi & vmj)] += 1
    deg4eq = 0
    s4 = {}
    for i, j in pairs:
        for idx in (i, j):
            if idx not in s4:
                x, n, vm = cycles[idx]
                s4[idx] = norm_sig_bits(x, n, 4, L)
        if s4[i] == s4[j]:
            deg4eq += 1
    return pairs, dict(sorted(hist.items())), deg4eq


def sec_E():
    rows = [
        (5, 18, 12, {12: 1, 13: 2, 14: 3, 15: 4, 16: 2}, 0),
        (6, 18, 21, {4: 1, 6: 1, 7: 2, 8: 2, 10: 1, 16: 2, 17: 4, 18: 8}, 0),
        (7, 16, 6, {0: 1, 2: 1, 4: 2, 8: 2}, 0),
        (7, 24, 386, None, 0),
        (8, 22, 75, None, 0),
    ]
    for L, nmax, exp_pairs, exp_hist, exp_d4 in rows:
        pairs, hist, deg4eq = pair_table(L, nmax)
        check(len(pairs) == exp_pairs, f"[E] ({L},2,{nmax}) {exp_pairs} pairs (got {len(pairs)})")
        check(1 not in hist, f"[E] ({L},2,{nmax}) none shares exactly one vertex {hist}")
        check(deg4eq == exp_d4, f"[E] ({L},2,{nmax}) degree-4-equal {exp_d4} (got {deg4eq})")
        if exp_hist is not None:
            check(hist == exp_hist, f"[E] ({L},2,{nmax}) histogram {exp_hist} (got {hist})")


# ------------------------------------------------------------------- [F]
def sec_F():
    L = 6
    C, Y = (0, 0, 0, 1, 0, 1, 1), (0, 0, 0, 1, 1, 0, 1)
    check(len(vertex_set_t(C, L) & vertex_set_t(Y, L)) == 1, "[F1] exactly one shared vertex")
    check(gcd(len(C), len(Y)) == 7, "[F2] gcd 7")
    xi, yi = word_to_int(C), word_to_int(Y)
    check(balanced_bits(xi, 7, yi, 7, L, 2), "[F3] equal degree-2 marginals")
    check(not balanced_bits(xi, 7, yi, 7, L, 3), "[F4] unequal degree-3 marginals")


# ------------------------------------------------------------ truth search
def fibre_singleton_bits(x, n, L, cap=2):
    """Number (capped) of binary words in the own-length-L fibre of x."""
    adj = collections.defaultdict(dict)
    y = x
    shift = n
    while shift < n + L:
        y |= x << shift
        shift += n
    vmask = (1 << (L - 1)) - 1
    for i in range(n):
        e = (y >> i) & ((1 << L) - 1)
        u = e & vmask
        v = (e >> 1) & vmask
        adj[u][v] = adj[u].get(v, 0) + 1
    start = min(adj)
    found = set()
    path = [0] * n

    def dfs(u, depth):
        if len(found) >= cap:
            return
        if depth == n:
            if u == start:
                t = tuple(path)
                found.add(min(t[i:] + t[:i] for i in range(n)))
            return
        du = adj.get(u)
        if not du:
            return
        for v, c in list(du.items()):
            if c > 0:
                du[v] = c - 1
                path[depth] = u & 1
                dfs(v, depth + 1)
                du[v] = c
                if len(found) >= cap:
                    return

    dfs(start, 0)
    return len(found)


def distinct_spectrum_cycles(x, n, L):
    """Words of simple cycles (distinct edge types) length in [L, n) of x."""
    y = x
    shift = n
    while shift < n + L:
        y |= x << shift
        shift += n
    vmask = (1 << (L - 1)) - 1
    edges = set()
    for i in range(n):
        e = (y >> i) & ((1 << L) - 1)
        edges.add((e & vmask, (e >> 1) & vmask))
    adj = collections.defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
    for u in adj:
        adj[u].sort()
    out = []
    for v0 in sorted(adj):
        stack = [(v0,)]
        while stack:
            path = stack.pop()
            last = path[-1]
            for nv in adj.get(last, ()):
                if nv == v0:
                    if L <= len(path) < n:
                        out.append(tuple(v & 1 for v in path))
                elif nv > v0 and nv not in path:
                    stack.append(path + (nv,))
    return out


def truth_search(L, nmax):
    kept = tested = hits = 0
    for n in range(L, nmax + 1):
        for x in primitive_necklaces_int(n):
            if fibre_singleton_bits(x, n, L, cap=2) != 1:
                continue
            kept += 1
            for cw in distinct_spectrum_cycles(x, n, L):
                tested += 1
                cy = word_to_int(cw)
                if balanced_bits(x, n, cy, len(cw), L, 3):
                    hits += 1
    return kept, tested, hits


def sec_G():
    for L, nmax, ek, et in [(4, 16, 1040, 1232), (5, 16, 3955, 5126), (7, 20, 95970, 92209)]:
        kept, tested, hits = truth_search(L, nmax)
        check(kept == ek, f"[G] ({L},2,{nmax}) singleton-fibre words {ek} (got {kept})")
        check(tested == et, f"[G] ({L},2,{nmax}) distinct cycles tested {et} (got {tested})")
        check(hits == 0, f"[G] ({L},2,{nmax}) triple-balanced {hits} (got {hits})")


# ------------------------------------------------------- Bareiss determinant
def det_bareiss(mat):
    n = len(mat)
    if n == 0:
        return 1
    a = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def contracted_tw(pat):
    """t_w of the union of cycles (identity order, pat order) on k vertices."""
    k = len(pat)
    if k <= 1:
        return 1
    Q = [[0] * k for _ in range(k)]
    for a in range(k):
        Q[a][a] += 1
        Q[a][(a + 1) % k] -= 1
    for a in range(k):
        u = pat[a]
        v = pat[(a + 1) % k]
        Q[u][u] += 1
        Q[u][v] -= 1
    minor = [[Q[a][b] for b in range(k - 1)] for a in range(k - 1)]
    return abs(det_bareiss(minor))


def original_tw_and_quotient(seq1, seq2):
    """(t_w, quotient) from the full union multigraph Laplacian."""
    verts = sorted(set(seq1) | set(seq2))
    idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)
    Q = [[0] * nv for _ in range(nv)]
    outdeg = [0] * nv
    edge_counts = collections.Counter()
    for seq in (seq1, seq2):
        nn = len(seq)
        for a in range(nn):
            u, v = seq[a], seq[(a + 1) % nn]
            iu, iv = idx[u], idx[v]
            Q[iu][iu] += 1
            Q[iu][iv] -= 1
            outdeg[iu] += 1
            edge_counts[(u, v)] += 1
    tw = abs(det_bareiss([[Q[a][b] for b in range(1, nv)] for a in range(1, nv)]))
    num = tw
    for d in outdeg:
        f = 1
        for k in range(2, d):
            f *= k
        num *= f
    den = 1
    for c in edge_counts.values():
        f = 1
        for k in range(2, c + 1):
            f *= k
        den *= f
    return tw, num // den


# ------------------------------------------------------------- B(2,5) [H/I]
def b25_cycles():
    """All simple cycles of B(2,5) as (word int, vertex seq, vertex mask, edge set)."""
    L = 6
    m = 5
    NV = 32
    MASK = 31
    out = []

    def dfs(s, v, path, visited):
        for b in (0, 1):
            u = ((v << 1) & MASK) | b
            if u == s:
                seq = tuple(path)
                w = tuple((x >> (m - 1)) & 1 for x in seq)
                x = word_to_int(w)
                n = len(w)
                vm = 0
                for vv in seq:
                    vm |= 1 << vv
                # edge codes as L-bit windows with bit j = letter j
                es = set()
                for i in range(n):
                    code = 0
                    for j in range(L):
                        code |= w[(i + j) % n] << j
                    es.add(code)
                out.append((x, n, seq, vm, es))
            elif u > s and not ((visited >> u) & 1):
                dfs(s, u, path + [u], visited | (1 << u))

    for s in range(NV):
        dfs(s, s, [s], 1 << s)
    return out


def sec_H():
    L = 6
    cycles = b25_cycles()
    check(len(cycles) == 30176, f"[H1] B(2,5) simple cycles 30176 (got {len(cycles)})")
    # degree-2 groups, shared-one degree-2 count
    g2 = collections.defaultdict(list)
    for idx, (x, n, seq, vm, es) in enumerate(cycles):
        g2[norm_sig_bits(x, n, 2, L)].append(idx)
    shared1_deg2 = 0
    shared1_deg2_also3 = 0
    for grp in g2.values():
        if len(grp) < 2:
            continue
        for a in range(len(grp)):
            i = grp[a]
            for j in grp[a + 1:]:
                if popcnt(cycles[i][3] & cycles[j][3]) == 1:
                    shared1_deg2 += 1
                    xi, ni = cycles[i][0], cycles[i][1]
                    xj, nj = cycles[j][0], cycles[j][1]
                    if norm_sig_bits(xi, ni, 3, L) == norm_sig_bits(xj, nj, 3, L):
                        shared1_deg2_also3 += 1
    check(shared1_deg2 == 2, f"[H2] B(2,5) shared-one degree-2 pairs 2 (got {shared1_deg2})")
    check(shared1_deg2_also3 == 0, "[H3] no shared-one degree-2 pair is degree-3 equal")
    # equal degree-2,3 pairs with gcd > 1
    pairs = []
    hist = collections.Counter()
    for grp in g2.values():
        if len(grp) < 2:
            continue
        by3 = collections.defaultdict(list)
        for idx in grp:
            x, n, seq, vm, es = cycles[idx]
            by3[norm_sig_bits(x, n, 3, L)].append(idx)
        for g3 in by3.values():
            if len(g3) < 2:
                continue
            for i, j in itertools.combinations(g3, 2):
                if gcd(cycles[i][1], cycles[j][1]) == 1:
                    continue
                pairs.append((i, j))
                hist[popcnt(cycles[i][3] & cycles[j][3])] += 1
    check(len(pairs) == 29384, f"[H4] equal-2,3 pairs 29384 (got {len(pairs)})")
    check(1 not in hist, "[H5] no equal-2,3 pair shares exactly one vertex")
    check(min(hist) == 4, f"[H6] minimum shared vertices 4 (got {min(hist)})")
    # degree-4-equal pairs (gcd > 1)
    g4 = collections.defaultdict(list)
    for idx, (x, n, seq, vm, es) in enumerate(cycles):
        g4[norm_sig_bits(x, n, 4, L)].append(idx)
    deg4 = set()
    for grp in g4.values():
        if len(grp) < 2:
            continue
        for i, j in itertools.combinations(grp, 2):
            if gcd(cycles[i][1], cycles[j][1]) > 1:
                deg4.add((i, j) if i < j else (j, i))
    check(len(deg4) == 336, f"[H7] degree-4-equal pairs 336 (got {len(deg4)})")
    check(all((i, j) in deg4 or (j, i) in deg4 for i, j in pairs if (i, j) in deg4),
          "[H8] degree-4 pairs sit inside the equal-2,3 pairs (tautology guard)")
    check(all(bool(cycles[i][4] & cycles[j][4]) for i, j in deg4),
          "[H9] all degree-4-equal pairs share an edge")
    # no degree-4-equal pair is degree-5 equal (repair witness for Sec. 4.2)
    not5 = 0
    for i, j in deg4:
        xi, ni = cycles[i][0], cycles[i][1]
        xj, nj = cycles[j][0], cycles[j][1]
        if norm_sig_bits(xi, ni, 5, L) != norm_sig_bits(xj, nj, 5, L):
            not5 += 1
    check(not5 == 336, f"[H10] all 336 degree-4-equal pairs separate at degree 5 (got {not5})")
    # fibre quotients at (1,1)
    cache = {}
    minq = None
    minq_pair = None
    minq4 = None
    minq4_pair = None
    divisible = True
    for i, j in pairs:
        seq1, seq2 = cycles[i][2], cycles[j][2]
        set2 = set(seq2)
        sh1 = [v for v in seq1 if v in set2]
        pos = {v: t for t, v in enumerate(sh1)}
        yord = [pos[v] for v in seq2 if v in pos]
        z = yord.index(0)
        pat = tuple(yord[z:] + yord[:z])
        if pat not in cache:
            cache[pat] = contracted_tw(pat)
        tw = cache[pat]
        se = len(cycles[i][4] & cycles[j][4])
        if tw % (1 << se):
            divisible = False
            q = Fraction(tw, 1 << se)
        else:
            q = tw >> se
        if minq is None or q < minq:
            minq, minq_pair = q, (i, j, tw, se)
        key4 = (i, j) if i < j else (j, i)
        if key4 in deg4 and (minq4 is None or q < minq4):
            minq4, minq4_pair = q, (i, j, tw, se)
    check(divisible, "[H11] every quotient t_w/2^{shared edges} is integral")
    check(minq == 4, f"[H12] minimum quotient over all pairs 4 (got {minq})")
    check(minq4 == 2048, f"[H13] minimum quotient over degree-4 pairs 2048 (got {minq4})")
    # validate contraction against the full determinant on the extremal pairs
    for tag, info, expq in [("overall", minq_pair, 4), ("degree-4", minq4_pair, 2048)]:
        i, j, tw, se = info
        tw2, q2 = original_tw_and_quotient(cycles[i][2], cycles[j][2])
        check(tw2 == tw and q2 == expq,
              f"[H14] contraction validated ({tag}): t_w {tw2} == {tw}, quotient {q2} == {expq}")


def shared_one_scan(L, nmax, expected):
    cycles = binary_simple_cycles(L, nmax)
    groups = collections.defaultdict(list)
    for idx, (x, n, vm) in enumerate(cycles):
        groups[norm_sig_bits(x, n, 2, L)].append(idx)
    cnt = 0
    also3 = 0
    for grp in groups.values():
        if len(grp) < 2:
            continue
        for a in range(len(grp)):
            i = grp[a]
            for j in grp[a + 1:]:
                if popcnt(cycles[i][2] & cycles[j][2]) == 1:
                    cnt += 1
                    xi, ni, _ = cycles[i]
                    xj, nj, _ = cycles[j]
                    if norm_sig_bits(xi, ni, 3, L) == norm_sig_bits(xj, nj, 3, L):
                        also3 += 1
    check(cnt == expected, f"[I] ({L},2,{nmax}) shared-one degree-2 pairs {expected} (got {cnt})")
    check(also3 == 0, f"[I] ({L},2,{nmax}) none also degree-3 equal (got {also3})")


def sec_I():
    for L, nmax, e in [(6, 18, 2), (7, 16, 82), (8, 18, 694), (9, 18, 2172), (10, 20, 8754)]:
        shared_one_scan(L, nmax, e)


# ---------------------------------------------------------------- DNA [J]
def sec_J():
    """Shared-one degree-2 pairs in B(4,3) with length <= 12 (note Sec. 6.3)."""
    L = 4
    NV = 64
    cycles = []  # (word bytes, vertex mask)

    def dfs(s, v, path, visited):
        for b in range(4):
            u = ((v * 4) + b) % 64
            if u == s:
                seq = tuple(path)
                w = bytes(x // 16 for x in seq)
                vm = 0
                for vv in seq:
                    vm |= 1 << vv
                cycles.append((w, vm))
            elif u > s and not ((visited >> u) & 1) and len(path) < 12:
                dfs(s, u, path + [u], visited | (1 << u))

    for s in range(NV):
        dfs(s, s, [s], 1 << s)
    # simple cycles have distinct (L-1)-mers, hence are primitive words
    check(len(cycles) == 892682, f"[J1] DNA simple cycles <= 12: 892682 (got {len(cycles)})")

    def sig2(w):
        n = len(w)
        vals = bytearray()
        for t in range(1, L):
            counts = [0] * 16
            for i in range(n):
                counts[w[i] * 4 + w[(i + t) % n]] += 1
            for c in counts:
                g = gcd(c, n)
                vals.append(c // g)
                vals.append(n // g)
        return bytes(vals)

    def sig3(w):
        n = len(w)
        out = []
        for s_, t_ in itertools.combinations(range(1, L), 2):
            counts = collections.Counter(
                (w[i], w[(i + s_) % n], w[(i + t_) % n]) for i in range(n))
            ent = []
            for pat, c in counts.items():
                g = gcd(c, n)
                ent.append((pat, c // g, n // g))
            ent.sort()
            out.append(tuple(ent))
        return tuple(out)

    groups = collections.defaultdict(list)
    for idx, (w, vm) in enumerate(cycles):
        groups[sig2(w)].append(idx)
    cnt = 0
    also3 = 0
    for grp in groups.values():
        if len(grp) < 2:
            continue
        for a in range(len(grp)):
            i = grp[a]
            for j in grp[a + 1:]:
                if popcnt(cycles[i][1] & cycles[j][1]) == 1:
                    cnt += 1
                    if sig3(cycles[i][0]) == sig3(cycles[j][0]):
                        also3 += 1
    check(cnt == 24, f"[J2] DNA (4,4,12) shared-one degree-2 pairs 24 (got {cnt})")
    check(also3 == 0, f"[J3] DNA shared-one pairs also degree-3 equal: 0 (got {also3})")


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E()
    sec_F()
    sec_G()
    sec_H()
    sec_I()
    sec_J()
    print()
    if FAILS:
        print("FAILED", len(FAILS), "of", CHECKS, "checks")
        for f in FAILS:
            print("  FAIL:", f)
        raise SystemExit(1)
    print("OK", CHECKS, "checks passed")


if __name__ == "__main__":
    main()
