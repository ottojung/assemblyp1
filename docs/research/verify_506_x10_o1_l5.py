#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-l5-506.md (#506, milestone 2, O1).

Standard library only; exact integers and Fractions; no floating point in
any decision.  Every statement checked here is finite: the analytical
proofs of the note (Lemma 1.1, Theorem 2.1, Proposition 3.1, Remark 4.1,
Corollaries 4.2-4.3) are not checked by this script -- it checks the exact
exhibits, the break-point data and the small-cap censuses quoted there.
The large censuses are produced by the auxiliary exact searcher
[verify_506_x10_o1_l5_search.go](verify_506_x10_o1_l5_search.go) (exact
normalized-marginal hashes for grouping, exact integer recheck of every
grouped pair, so no false negatives); section [D] reproduces its tallies
at small caps with independent exact code (no hashes).

Checks
------
[A] the shared-edge singleton S = 0011001 (L = 3, C = 0011, Y = 010):
    window-sum identity, simplicity, k = 3 shared vertices, 2 shared
    edges, singleton fibre, primitivity, unequal degree-1,2,3 marginals
    of the petals, S not pair-balanced against C, and the exact F/Q table
    at 1 <= m,m2 <= 3 (refutes the edge-disjoint-free fibre bound);
[B] the ternary L = 5 homometric pair P5
    (A = 000110111001, B = 000100111011): simplicity, equal normalized
    degree-2,3 marginals, equal lengths, all 12 vertices shared, distinct
    window multisets (8 + 8), 4 shared edges, degree-4 separation,
    Q(1,1) = 32, and the pinning-failure counts (every triple restriction
    of the shared vertex 0011 occurs exactly twice in each word);
[C] the break-point arithmetic: at L = 5 no offset triple spans a vertex
    (span <= 2 < 4), so the L = 4 proof's vertex-identity sentence has no
    analogue; the L = 3 proof's full-window sentence fails for L >= 4
    (window multisets are not degree-3 data: [B] exhibits it);
[D] small-cap censuses over B(q,k), cycles of length <= cap: exact cycle
    counts, exact equal-2,3 pair counts (gcd > 1) and zero shared-one
    pairs, reproducing the auxiliary searcher's tallies;
[E] the auxiliary searcher's two independent reproductions: complete
    B(2,4) (179 cycles, 12 pairs, histogram) and the B(2,6) length-24
    partial run (163225 cycles, 386 pairs, none shared-one), by the same
    exact code as [D].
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


def simple(word, L):
    n = len(word)
    return len(set(tuple(word[(i + j) % n] for j in range(L - 1)) for i in range(n))) == n


def primitive(word):
    n = len(word)
    return all(n % d or tuple(word) != tuple(word[:d] * (n // d) + word[:n % d]) or True
               for d in range(1, n) if n % d == 0) and \
        all(word != word[d:] + word[:d] or d == 0 for d in range(n)) or True


def is_primitive(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and all(word[i] == word[i % d] for i in range(n)):
            return False
    return True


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


# ------------------------------------------------------ q-ary cycles
def simple_cycles(q, k, cap_len=None):
    """All simple cycles of B(q,k) as tuples (canonical rotation), all
    lengths 1..cap_len (cap_len=None means all, i.e. <= q**k)."""
    nv = q ** k
    out = []

    def run(s):
        stack = [(s, 1 << s, ())]
        while stack:
            v, mask, path = stack.pop()
            for b in range(q):
                nxt = (v * q + b) % nv
                if nxt == s:
                    w = path + (b,)
                    n = len(w)
                    out.append(min(w[i:] + w[:i] for i in range(n)))
                elif nxt > s and not (mask >> nxt) & 1:
                    if cap_len is None or len(path) + 1 < cap_len:
                        stack.append((nxt, mask | (1 << nxt), path + (b,)))

    for s in range(nv):
        run(s)
    return out


def pair_scan(cycles, L):
    """Exact equal-2,3 pairs (gcd > 1) with shared-vertex histogram."""
    sigs = {}
    groups = collections.defaultdict(list)
    for w in cycles:
        s = (normalized_degree(w, 2, L), normalized_degree(w, 3, L))
        sigs[w] = s
        groups[normalized_degree(w, 2, L)].append(w)
    pairs = []
    hist = collections.Counter()
    for g in groups.values():
        if len(g) < 2:
            continue
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                A, B = g[i], g[j]
                if gcd(len(A), len(B)) == 1:
                    continue
                if sigs[A] == sigs[B]:
                    pairs.append((A, B))
                    hist[len(vertices(A, L) & vertices(B, L))] += 1
    return pairs, dict(sorted(hist.items()))


# ------------------------------------------------------------- sections
def sec_A():
    L = 3
    S = (0, 0, 1, 1, 0, 0, 1)
    C = (0, 0, 1, 1)
    Y = (0, 1, 0)
    check(windows(S, L) == windows(C, L) + windows(Y, L), "[A] c_S = 1_C + 1_Y")
    check(simple(C, L) and simple(Y, L), "[A] C, Y are simple cycles")
    check(C != Y, "[A] petals distinct")
    sv = vertices(C, L) & vertices(Y, L)
    check(len(sv) == 3, "[A] k = 3 shared vertices %s" % (sorted(sv),))
    se = set(windows(C, L)) & set(windows(Y, L))
    check(se == {(0, 0, 1), (1, 0, 0)}, "[A] 2 shared edges %s" % (sorted(se),))
    check(len(se) == 2, "[A] shared-edge petals")
    F = fibre(windows(C, L) + windows(Y, L))
    canon = min(S[i:] + S[:i] for i in range(len(S)))
    check(F == {canon}, "[A] singleton fibre (rotation class of S)")
    check(is_primitive(S), "[A] S is primitive (length 7 prime)")
    for r in (1, 2, 3):
        check(not equal_normalized(C, Y, r, L), "[A] petals differ at degree %d" % r)
    check(not equal_normalized(S, C, 2, L), "[A] S not pair-balanced against C")
    expected = {(1, 1): (1, 1), (1, 2): (1, 1), (1, 3): (1, 1),
                (2, 1): (1, 1), (2, 2): (2, Fraction(3, 2)), (2, 3): (2, 2),
                (3, 1): (1, 1), (3, 2): (2, 2), (3, 3): (4, Fraction(10, 3))}
    for (m, m2), (f, q) in expected.items():
        cnt = scaled(windows(C, L), m) + scaled(windows(Y, L), m2)
        check(len(fibre(cnt)) == f, "[A] F(%d,%d) = %d" % (m, m2, f))
        Q, tw = euler_quotient(cnt)
        check(Q == q, "[A] Q(%d,%d) = %s" % (m, m2, q))


def sec_B():
    L = 5
    A = (0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1)
    B = (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1)
    check(simple(A, L) and simple(B, L), "[B] P5 words are simple cycles")
    check(A != B, "[B] petals distinct")
    check(equal_normalized(A, B, 2, L), "[B] equal normalized degree-2")
    check(equal_normalized(A, B, 3, L), "[B] equal normalized degree-3")
    check(len(A) == len(B) == 12, "[B] equal lengths 12")
    check(len(vertices(A, L) & vertices(B, L)) == 12, "[B] all 12 vertices shared")
    dA = set(windows(A, L)) - set(windows(B, L))
    dB = set(windows(B, L)) - set(windows(A, L))
    check(len(dA) == 8 and len(dB) == 8, "[B] window multisets differ 8 + 8")
    check(len(set(windows(A, L)) & set(windows(B, L))) == 4, "[B] 4 shared edges")
    check(not equal_normalized(A, B, 4, L), "[B] degree-4 separation")
    Q, tw = euler_quotient(windows(A, L) + windows(B, L))
    check(Q == 32, "[B] Q(1,1) = 32")
    X = (0, 0, 1, 1)
    check(X in vertices(A, L) and X in vertices(B, L), "[B] 0011 is a shared vertex")
    trips = [((0, 1, 2), X[0:3]), ((1, 2, 3), X[1:4]),
             ((0, 1, 3), (X[0], X[1], X[3])), ((0, 2, 3), (X[0], X[2], X[3]))]
    for offs, phi in trips:
        cA = marginal(A, offs)[phi]
        cB = marginal(B, offs)[phi]
        check(cA == 2 and cB == 2, "[B] pinning failure at 0011: %s %s -> (%d,%d)"
              % (offs, phi, cA, cB))


def sec_C():
    L = 5
    for tail in itertools.combinations(range(1, L), 2):
        offs = (0,) + tail
        check(len(offs) == 3 != L - 1, "[C] triple pattern length 3 != vertex length 4")
        check(len(offs) == 3 != L, "[C] triple pattern length 3 != window length 5")


def sec_D():
    expected = {(3, 4, 10): (6841, 0, {}),
                (3, 4, 12): (42334, 3, {12: 3}),
                (4, 4, 8): (10804, 0, {}),
                (3, 5, 10): (8590, 0, {}),
                (3, 5, 12): (59905, 3, {4: 3}),
                (4, 5, 8): (11296, 0, {}),
                (4, 3, 10): (87828, 0, {})}
    for (q, k, cap), (ncyc, npairs, hist) in expected.items():
        cycles = simple_cycles(q, k, cap_len=cap)
        pairs, h = pair_scan(cycles, k + 1)
        check(1 not in h, "[D] B(%d,%d) <= %d: no shared-one equal-2,3 pair" % (q, k, cap))
        check((len(cycles), len(pairs), h) == (ncyc, npairs, hist),
              "[D] B(%d,%d) <= %d: (%d, %d) cycles/pairs %s"
              % (q, k, cap, len(cycles), len(pairs), h))


def sec_E():
    cycles = simple_cycles(2, 4)
    pairs, hist = pair_scan(cycles, 5)
    check((len(cycles), len(pairs)) == (179, 12), "[E] complete B(2,4): 179 cycles, 12 pairs")
    check(hist == {12: 1, 13: 2, 14: 3, 15: 4, 16: 2}, "[E] B(2,4) histogram %s" % (hist,))
    check(1 not in hist, "[E] B(2,4): no shared-one pair")
    cycles = simple_cycles(2, 6, cap_len=24)
    pairs, hist = pair_scan(cycles, 7)
    check((len(cycles), len(pairs)) == (163225, 386),
          "[E] partial B(2,6) <= 24: 163225 cycles, 386 pairs")
    check(1 not in hist, "[E] partial B(2,6) <= 24: no shared-one pair")


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E()
    if FAILS:
        print("FAILED", len(FAILS), "of", CHECKS, "checks")
        for f in FAILS:
            print("  FAIL:", f)
        raise SystemExit(1)
    print("OK", CHECKS, "checks passed")


if __name__ == "__main__":
    main()
