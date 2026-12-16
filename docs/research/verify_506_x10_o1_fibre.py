#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-fibre-506.md (#506, milestone 2, O1).

Standard library only; exact integers and Fractions; no floating point in
any decision.  Every statement checked here is finite:
the whole point of the note is a general proof, which this script cannot
check -- it checks the finite instances quoted in it and the two-petal
construction on explicit examples.

Checks
------
[A] binary necklace counts N(m,m2) (Burnside) for 1 <= m,m2 <= 6:
    N = 1 exactly when min(m,m2) = 1, N >= 2 otherwise;
[B] exact fibre sizes by Euler-circle enumeration:
    * the L = 2 one-vertex bouquet C = 01, Y = 02 (k = 1):
      F(1,1) = F(2,1) = F(1,2) = 1, F(2,2) = 2;
    * the L = 2 vertex-disjoint pair C = 01, Y = 23 over four letters:
      F(1,1) = 0 (a shared vertex is needed);
    * the L = 4 edge-disjoint pair A = 001, B = 00011 (k = 2):
      F(1,1) = 2, F(2,1) = F(1,2) = 3, F(3,1) = F(1,3) = 4, F(2,2) = 10;
    * the L = 6 mechanism of x7-o1-tb-506.md Sec. 5.1 (k = 4):
      F(1,1) = 4, F(2,1) = F(1,2) = 15, F(2,2) = 164;
    every k >= 2 value is >= 2 (Theorem 2.1 of the note);
[C] the two Euler circuits W1 = (P Q)^m R T and W2 = P T R Q (P Q)^(m-1)
    of the proof of Theorem 2.1, on the L = 4 pair and the L = 6 mechanism
    for m = 1, 2, 3: both have window multiset m 1_C + 1_Y and they are
    distinct cyclic words;
[D] the Euler-fibre quotient Q = t_w prod(out-1)! / prod c! at
    (m,1), m = 1..4: Q = m+1 on the L = 4 pair and Q = (m+1)(m^2+1) on
    the L = 6 mechanism (finite values only), and F(m,1) = Q(m);
[E] complete de Bruijn universes B(2,k), k = 1..5 (L = k+1): no pair of
    distinct simple cycles with gcd > 1, equal normalized degree-2 and
    degree-3 marginals and exactly one shared vertex; for k = 5 the counts
    reproduce the audited B(2,5) data (30176 cycles, 29384 equal-2,3
    pairs, minimum shared vertices 4);
[F] partial B(2,6) universe (L = 7), simple cycles of length <= CAP_LEN:
    same exclusion, no shared-one equal-2,3 pair; the run is partial (the
    complete universe is out of reach in this script), so it is evidence
    only.
"""
import collections
import itertools
from fractions import Fraction
from math import comb, factorial, gcd

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- words
def windows(word, L):
    n = len(word)
    return collections.Counter(tuple(word[(i + j) % n] for j in range(L)) for i in range(n))


def vertices(word, L):
    return set(windows(word, L - 1))


def marginal(word, offs):
    n = len(word)
    return collections.Counter(tuple(word[(x + o) % n] for o in offs) for x in range(n))


def normalized_degree(word, r, L):
    """Exact normalized degree-r marginal as a frozenset of
    (offsets, pattern, count/n reduced).  Offsets always contain 0."""
    n = len(word)
    out = []
    for tail in itertools.combinations(range(1, L), r - 1):
        offs = (0,) + tail
        for pat, c in marginal(word, offs).items():
            g = gcd(c, n)
            out.append((offs, pat, (c // g, n // g)))
    return frozenset(out)


def equal_normalized(A, B, r, L):
    return normalized_degree(A, r, L) == normalized_degree(B, r, L)


def shared_vertices(A, B, L):
    return len(vertices(A, L) & vertices(B, L))


def edge_disjoint(A, B, L):
    return not (set(windows(A, L)) & set(windows(B, L)))


# ------------------------------------------------------------- fibre
def fibre(cnt, cap=10 ** 7):
    """Exact set of fibre words (cyclic words) of a window multiset."""
    adj = collections.defaultdict(collections.Counter)
    for e, c in cnt.items():
        adj[e[:-1]][e[1:]] += c
    total = sum(cnt.values())
    rem = {u: dict(c) for u, c in adj.items()}
    out = set()

    def dfs(u, first, path, used):
        if len(out) >= cap:
            return
        if used == total:
            if u == first:
                w = tuple(e[0][0] for e in path)
                out.add(min(w[i:] + w[:i] for i in range(len(w))))
            return
        for v, c in list(rem.get(u, {}).items()):
            if c > 0:
                rem[u][v] -= 1
                dfs(v, first, path + [(u, v)], used + 1)
                rem[u][v] += 1

    start = min(adj)
    dfs(start, start, [], 0)
    return out


def scaled(cnt, f):
    return collections.Counter({k: f * v for k, v in cnt.items()})


# ------------------------------------------------------- Euler/BEST
def determinant(M):
    """Exact determinant by Bareiss fraction-free elimination."""
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
        for i in range(k + 1, n):
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def euler_quotient(cnt):
    """(t_w prod(out-1)!/prod c!, t_w) exactly, t_w by the matrix-tree theorem."""
    verts = sorted({e[:-1] for e in cnt} | {e[1:] for e in cnt})
    idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)
    outdeg = collections.Counter()
    lap = [[0] * nv for _ in range(nv)]
    for e, c in cnt.items():
        u, v = idx[e[:-1]], idx[e[1:]]
        outdeg[e[:-1]] += c
        lap[v][v] += c
        if u != v:
            lap[v][u] -= c
    rows = [i for i in range(nv) if i != idx[verts[0]]]
    tw = determinant([[lap[i][j] for j in rows] for i in rows])
    num = tw
    for v in verts:
        num *= factorial(outdeg[v] - 1)
    den = 1
    for c in cnt.values():
        den *= factorial(c)
    return Fraction(num, den), tw


# ------------------------------------------------------ de Bruijn
def simple_cycles(k, cap_len=None):
    """All simple cycles of B(2,k) as (vertex mask, word bits, length), each
    cycle once (canonical minimum vertex).  All lengths n >= 1 are included,
    as in the audited B(2,5) universe: the circular word of length n defines
    its length-L windows and marginals for every n (modular indexing)."""
    nv = 2 ** k
    succ = [(((v % 2 ** (k - 1)) * 2), ((v % 2 ** (k - 1)) * 2 + 1)) for v in range(nv)]
    out = []

    def run(s):
        stack = [(s, 1 << s, 0, ())]
        while stack:
            v, mask, word, path = stack.pop()
            for nxt in succ[v]:
                if nxt == s:
                    out.append((mask, word | ((v & 1) << len(path)), len(path) + 1))
                elif nxt > s and not (mask >> nxt) & 1:
                    if cap_len is None or len(path) + 1 < cap_len:
                        stack.append((nxt, mask | (1 << nxt),
                                      word | ((v & 1) << len(path)), path + (nxt,)))

    for s in range(nv):
        run(s)
    return out


def rotate(x, t, n):
    t %= n
    if t == 0:
        return x
    return ((x >> t) | (x << (n - t))) & ((1 << n) - 1)


def popcount(x):
    return x.bit_count()


def signature(word, n, r, L):
    """Exact normalized degree-r marginal of a binary circular word as a
    canonical tuple of (offsets, pattern, count/g, n/g)."""
    mask = (1 << n) - 1
    items = []
    for tail in itertools.combinations(range(1, L), r - 1):
        offs = (0,) + tail
        rots = [rotate(word, o, n) for o in offs]
        for key in range(2 ** r):
            pos = mask
            for j, rot in enumerate(rots):
                pos &= rot if (key >> j) & 1 else ~rot
            c = popcount(pos & mask)
            if c:
                g = gcd(c, n)
                items.append((offs, key, c // g, n // g))
    return tuple(items)


def pair_scan(cycles, L, degree=3):
    """Equal normalized degree-2 pairs, grouped, with the shared-vertex
    histogram over those that are also equal at `degree`."""
    groups = collections.defaultdict(list)
    for mask, word, n in cycles:
        groups[signature(word, n, 2, L)].append((mask, word, n))
    pairs = []
    hist = collections.Counter()
    for g in groups.values():
        if len(g) < 2:
            continue
        sig3 = {}
        for item in g:
            sig3[item] = signature(item[1], item[2], degree, L)
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                (m1, w1, n1), (m2, w2, n2) = g[i], g[j]
                if gcd(n1, n2) == 1:
                    continue
                if sig3[g[i]] == sig3[g[j]]:
                    pairs.append((w1, n1, w2, n2))
                    hist[popcount(m1 & m2)] += 1
    return pairs, dict(sorted(hist.items()))


# ------------------------------------------------------------- sections
def sec_A():
    def necklaces(m, m2):
        n, g = m + m2, gcd(m, m2)
        tot = 0
        for d in range(1, g + 1):
            if g % d:
                continue
            phi = sum(1 for x in range(1, d + 1) if gcd(x, d) == 1)
            tot += phi * comb(n // d, m // d)
        return tot // n

    for m in range(1, 7):
        for m2 in range(1, 7):
            N = necklaces(m, m2)
            if min(m, m2) == 1:
                check(N == 1, f"[A] N({m},{m2}) = 1 at min = 1")
            else:
                check(N >= 2, f"[A] N({m},{m2}) >= 2")


def sec_B():
    L, C, Y = 2, (0, 1), (0, 2)
    check(shared_vertices(C, Y, L) == 1, "[B] bouquet shares one vertex")
    for m, m2, f in [(1, 1, 1), (2, 1, 1), (1, 2, 1), (2, 2, 2)]:
        cnt = scaled(windows(C, L), m) + scaled(windows(Y, L), m2)
        check(len(fibre(cnt)) == f, f"[B] bouquet F({m},{m2}) = {f}")
    L = 2
    C, Y = (0, 1), (2, 3)
    check(shared_vertices(C, Y, L) == 0, "[B] pair is vertex-disjoint")
    check(len(fibre(windows(C, L) + windows(Y, L))) == 0, "[B] vertex-disjoint F = 0")
    L = 4
    A, B = (0, 0, 1), (0, 0, 0, 1, 1)
    check(shared_vertices(A, B, L) == 2, "[B] L = 4 pair shares two vertices")
    check(edge_disjoint(A, B, L), "[B] L = 4 pair is edge-disjoint")
    for m, m2, f in [(1, 1, 2), (2, 1, 3), (1, 2, 3), (3, 1, 4), (1, 3, 4), (2, 2, 10)]:
        cnt = scaled(windows(A, L), m) + scaled(windows(B, L), m2)
        check(len(fibre(cnt)) == f, f"[B] L = 4 pair F({m},{m2}) = {f}")
    L = 6
    Cm = tuple("AAACAACCCACC")
    Wm = tuple("AAACCACCCAAC")
    check(shared_vertices(Cm, Wm, L) == 4, "[B] mechanism shares four vertices")
    check(edge_disjoint(Cm, Wm, L), "[B] mechanism is edge-disjoint")
    for m, m2, f in [(1, 1, 4), (2, 1, 15), (1, 2, 15), (2, 2, 164)]:
        cnt = scaled(windows(Cm, L), m) + scaled(windows(Wm, L), m2)
        check(len(fibre(cnt)) == f, f"[B] mechanism F({m},{m2}) = {f}")


def arcs_between(word, u, v):
    """Arc of `word` from vertex u to vertex v (u, v (L-1)-mers), as the
    list of L-windows along it, ending when v is reached."""
    n = len(word)
    wd = word + word
    start = None
    for i in range(n):
        if wd[i:i + len(u)] == u:
            start = i
            break
    out = []
    i = start
    while True:
        out.append(wd[i:i + len(u) + 1])
        i += 1
        if wd[i:i + len(u)] == v:
            break
    return out


def sec_C():
    for (A, B, L) in [((0, 0, 1), (0, 0, 0, 1, 1), 4),
                     (tuple("AAACAACCCACC"), tuple("AAACCACCCAAC"), 6)]:
        common = sorted(vertices(A, L) & vertices(B, L))
        u, v = common[0], common[1]
        P = arcs_between(A, u, v)
        Q = arcs_between(A, v, u)
        R = arcs_between(B, u, v)
        T = arcs_between(B, v, u)
        check(P and Q and R and T, "[C] all four arcs nonempty")
        for m in (1, 2, 3):
            c = scaled(windows(A, L), m) + windows(B, L)
            w1 = tuple(e[0] for e in (P + Q) * m + R + T)
            w2 = tuple(e[0] for e in P + T + R + Q + (P + Q) * (m - 1))
            f1 = len(w1)
            cw1 = min(w1[i:] + w1[:i] for i in range(f1))
            cw2 = min(w2[i:] + w2[:i] for i in range(f1))
            check(windows(w1, L) == c, f"[C] W1 (m={m}) has the window multiset c")
            check(windows(w2, L) == c, f"[C] W2 (m={m}) has the window multiset c")
            check(cw1 != cw2, f"[C] W1 != W2 (m={m})")
            check(cw1 in fibre(c) and cw2 in fibre(c), f"[C] both lie in the fibre (m={m})")


def sec_D():
    for (A, B, L, formula) in [((0, 0, 1), (0, 0, 0, 1, 1), 4, lambda m: m + 1),
                              (tuple("AAACAACCCACC"), tuple("AAACCACCCAAC"), 6,
                               lambda m: (m + 1) * (m * m + 1))]:
        for m in range(1, 5):
            cnt = scaled(windows(A, L), m) + windows(B, L)
            Q, tw = euler_quotient(cnt)
            check(Q == formula(m), f"[D] quotient at (m,1), m = {m}: {Q} == {formula(m)}")
            F = len(fibre(cnt))
            check(F == Q, f"[D] F = {F} == Q = {Q} (m = {m})")


def sec_E():
    expected = {1: (3, 0), 2: (6, 0), 3: (19, 0), 4: (179, 12), 5: (30176, 29384)}
    for k in range(1, 6):
        L = k + 1
        cycles = simple_cycles(k)
        pairs, hist = pair_scan(cycles, L)
        check(1 not in hist, f"[E] B(2,{k}) (L = {L}): no shared-one equal-2,3 pair")
        check((len(cycles), len(pairs)) == expected[k],
              f"[E] B(2,{k}): {expected[k]} (cycles, equal-2,3 pairs) ({len(cycles)}, {len(pairs)})")
        if k == 4:
            check(hist == {12: 1, 13: 2, 14: 3, 15: 4, 16: 2},
                  f"[E] B(2,4) shared-vertex histogram {hist}")
        if k == 5:
            check(min(hist) == 4, f"[E] B(2,5) minimum shared vertices is 4 ({min(hist)})")


def sec_F():
    k, cap = 6, CAP_LEN
    cycles = simple_cycles(k, cap_len=cap)
    pairs, hist = pair_scan(cycles, k + 1)
    check(1 not in hist, f"[F] partial B(2,6) (lengths <= {cap}): no shared-one equal-2,3 pair")
    check(len(cycles) == CAP_CYCLES, f"[F] partial B(2,6): {CAP_CYCLES} cycles ({len(cycles)})")
    check(len(pairs) == CAP_PAIRS, f"[F] partial B(2,6): {CAP_PAIRS} equal-2,3 pairs ({len(pairs)})")


CAP_LEN = 24
CAP_CYCLES = 163225
CAP_PAIRS = 386


def main():
    global CAP_CYCLES, CAP_PAIRS
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E()
    sec_F()
    if FAILS:
        print("FAILED", len(FAILS), "of", CHECKS, "checks")
        for f in FAILS:
            print("  FAIL:", f)
        raise SystemExit(1)
    print("OK", CHECKS, "checks passed")


if __name__ == "__main__":
    main()
