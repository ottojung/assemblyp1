#!/usr/bin/env python3
"""Independent audit verifier for x10-o1-rig-506.md (#506, milestone 2, leaf O1).

Written for this audit from the definitions, standard library only, exact
integers and Fractions, no floating point in any decision.  No routine is
imported from or copied from the packet verifier verify_506_x10_o1_rig.py;
this is an independent reimplementation.

It independently recomputes every computed claim of the note:
  [A] Theorem 2.1 instance and sharpness (C = 0011, Y = C^3).
  [B] Proposition 2.5 primitive-necklace homometric groups (binary, L = 5,
      lengths <= 16).
  [C] Proposition 2.6 at B(2,4), L = 5: census, degree-2/3 pairs, length
      histogram, Euler quotients Q(1,1)=32, Q(1,2)=675.
  [D] Proposition 2.6 at B(2,5), L = 6: census, degree-2/3 pairs, exact
      shared-path histogram 0:1, 2:5, 4:688, 6:16554, 8:10120, 10:2016,
      every B(2,5) word re-checked simple, no r = 1.
  [E] Lemma 3.1 theta arborescence formula, Theorem 3.2 quotient
      Q = (m+m2-1)!/(m! m2!), Corollary 3.3 (Q = 1 iff min = 1), Exhibit S
      quotient table, and an independent Euler-circuit fibre count for
      Exhibit S at (m, m2) = (1, 1) giving F = 1.

Sections execute unconditionally; a failed check raises AssertionError.
Use --deep for the larger theta/corollary grid and the full Exhibit S fibre
enumeration (longer run).  Default run targets well under 20 minutes and
under 1.5 GB peak RSS.
"""
import sys
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
from math import factorial, gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError('CHECK %d failed: %s' % (CHECKS, msg))


# ------------------------------------------------------------------ utilities

def canon(counts, n):
    """Canonical normalized count vector: divide counts and n by their gcd."""
    g = n
    for c in counts.values():
        g = gcd(g, c)
    n //= g
    return (n, tuple(sorted((k, c // g) for k, c in counts.items() if c)))


def marginals(word, L, degrees):
    """Exact canonical normalized degree-r marginals of a circular word."""
    n = len(word)
    key = []
    for r in degrees:
        if r == 2:
            # lags t = 0 .. L-1 of pairs (word[x], word[x+t])
            for t in range(L):
                cnt = defaultdict(int)
                for x in range(n):
                    cnt[(word[x], word[(x + t) % n])] += 1
                key.append(canon(cnt, n))
        elif r == 3:
            # offset triples (0, s, t), 1 <= s < t <= L-1
            for s in range(1, L):
                for t in range(s + 1, L):
                    cnt = defaultdict(int)
                    for x in range(n):
                        cnt[(word[x], word[(x + s) % n], word[(x + t) % n])] += 1
                    key.append(canon(cnt, n))
        else:
            raise ValueError(r)
    return tuple(key)


def is_primitive(word):
    n = len(word)
    return all(n % d != 0 or word != word[:d] * (n // d) for d in range(1, n))


def is_simple(word, K):
    """Simple at window L = K+1: all K-mers distinct."""
    n = len(word)
    return len({tuple(word[(x + i) % n] for i in range(K)) for x in range(n)}) == n


def necklaces(q, n):
    """All binary/q-ary necklaces of length n, each once (lex-min rotation)."""
    seen = set()
    out = []
    for t in product(range(q), repeat=n):
        if t in seen:
            continue
        rots = [t[i:] + t[:i] for i in range(n)]
        seen.update(rots)
        out.append(min(rots))
    return out


# De Bruijn graph B(q, K): vertices are K-bit integers 0..2^K-1, edge v->w
# appends bit b: w = ((v << 1) | b) & mask.  A simple cycle is a directed
# simple cycle, counted once starting at its minimum vertex.
def db_cycles(q, K, maxlen):
    mask = (1 << K) - 1
    nverts = 1 << K
    out = []
    for start in range(nverts):
        # iterative DFS, only visit vertices > start (so start is the cycle min)
        stack = [(start, iter(_outs(start, q, mask)), frozenset([start]))]
        path = [start]
        while stack:
            v, it, vis = stack[-1]
            advanced = False
            for w in it:
                if w == start:
                    out.append(tuple(path))
                elif w > start and w not in vis and len(path) < maxlen:
                    path.append(w)
                    stack.append((w, iter(_outs(w, q, mask)), vis | {w}))
                    advanced = True
                    break
            if not advanced:
                stack.pop()
                if path:
                    path.pop()
    return out


def _outs(v, q, mask):
    return [((v << 1) | b) & mask for b in range(q)]


def vertex_to_word(cycle, K):
    """Circular word = leading bit of each vertex; its K-mers are the vertices."""
    return tuple((v >> (K - 1)) & 1 for v in cycle)


def windows(word, L):
    n = len(word)
    return tuple(tuple(word[(x + i) % n] for i in range(L)) for x in range(n))


def vertices_set(word, L):
    n = len(word)
    return {tuple(word[(x + i) % n] for i in range(L - 1)) for x in range(n)}


# ------------------------------------------------------------------ Bareiss determinant (fraction-free)

def bareiss_det(M):
    M = [row[:] for row in M]
    n = len(M)
    if n == 0:
        return 1
    sign = 1
    prev = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            sign = -sign
        pivval = M[i][i]
        for r in range(i + 1, n):
            mir = M[r][i]
            if mir == 0:
                for c in range(i + 1, n):
                    M[r][c] = (M[r][c] * pivval) // prev
            else:
                for c in range(i + 1, n):
                    M[r][c] = (M[r][c] * pivval - mir * M[i][c]) // prev
        prev = pivval
        if prev == 0:
            return 0
    return sign * M[n - 1][n - 1]


# Multigraph m * 1_C + m2 * 1_Y on vertices = (L-1)-mers, edges = L-mers with
# multiplicity mu(e) = m*[e in C] + m2*[e in Y].  Matrix-tree: t_w = any
# cofactor of the Laplacian (independent of w for Eulerian multigraph).
def tw_two_cycles(C, Y, L, m, m2):
    ec = Counter(windows(C, L))
    ey = Counter(windows(Y, L))
    # windows(word, L) returns L-mers = edges; an edge e goes from e[:-1] to e[1:].
    edge_set = set(ec) | set(ey)
    allverts = set()
    for e in edge_set:
        allverts.add(e[:-1])
        allverts.add(e[1:])
    V = sorted(allverts)
    idx = {v: i for i, v in enumerate(V)}
    n = len(V)
    if n <= 1:
        return 1
    Lap = [[0] * n for _ in range(n)]
    for e in edge_set:
        mu = m * ec.get(e, 0) + m2 * ey.get(e, 0)
        u, v = idx[e[:-1]], idx[e[1:]]
        if u == v:
            continue
        Lap[u][u] += mu
        Lap[u][v] -= mu
    # delete row/col 0
    sub = [[Lap[i][j] for j in range(1, n)] for i in range(1, n)]
    return bareiss_det(sub)


def quotient(C, Y, L, m, m2):
    """Euler-fibre quotient Q = t_w * prod_v (out(v)-1)! / prod_e c(e)!."""
    tw = tw_two_cycles(C, Y, L, m, m2)
    ec = Counter(windows(C, L))
    ey = Counter(windows(Y, L))
    outdeg = Counter()
    B = 1
    for e in set(ec) | set(ey):
        mu = m * ec.get(e, 0) + m2 * ey.get(e, 0)
        outdeg[e[:-1]] += mu
        B *= factorial(mu)
    A = 1
    for o in outdeg.values():
        A *= factorial(o - 1)
    return Fraction(tw * A, B), tw, A, B


# Theta multigraph: root w, D path length s with multiplicity m+m2 from w to u,
# private path P length a (mult m) from u back to w, private path R length b
# (mult m2) from u back to w.
def theta_tw(s, a, b, m, m2):
    names = ['w'] + ['d%d' % i for i in range(1, s)] + ['u'] \
        + ['q%d' % i for i in range(1, a)] + ['r%d' % i for i in range(1, b)]
    idx = {x: i for i, x in enumerate(names)}
    n = len(names)
    Lap = [[0] * n for _ in range(n)]

    def add(fr, to, mu):
        iu, iv = idx[fr], idx[to]
        if iu == iv:
            return
        Lap[iu][iu] += mu
        Lap[iu][iv] -= mu

    prev = 'w'
    for i in range(1, s + 1):
        cur = 'u' if i == s else 'd%d' % i
        add(prev, cur, m + m2)
        prev = cur
    prev = 'u'
    for i in range(1, a):
        add(prev, 'q%d' % i, m)
        prev = 'q%d' % i
    add(prev, 'w', m)
    prev = 'u'
    for i in range(1, b):
        add(prev, 'r%d' % i, m2)
        prev = 'r%d' % i
    add(prev, 'w', m2)
    sub = [[Lap[i][j] for j in range(1, n)] for i in range(1, n)]
    return bareiss_det(sub)


def theta_quotient(s, a, b, m, m2):
    tw = theta_tw(s, a, b, m, m2)
    A = factorial(m + m2 - 1) ** (s + 1) * factorial(m - 1) ** (a - 1) \
        * factorial(m2 - 1) ** (b - 1)
    B = factorial(m + m2) ** s * factorial(m) ** a * factorial(m2) ** b
    return Fraction(tw * A, B), tw


# ------------------------------------------------------------------ shared paths

def shared_paths(C, Y, L):
    """Number of maximal shared directed paths (shared L-mer edges chained)."""
    shared = set(windows(C, L)) & set(windows(Y, L))
    if not shared:
        return 0, []
    by_prefix = {e[:-1]: e for e in shared}
    succ = {}
    haspred = set()
    for e in shared:
        f = by_prefix.get(e[1:])
        if f is not None:
            succ[e] = f
            haspred.add(f)
    paths = []
    for st in shared - haspred:
        e = st
        seen = {st}
        n = 1
        while e in succ and succ[e] not in seen and n <= len(shared):
            e = succ[e]
            seen.add(e)
            n += 1
        paths.append(n)
    paths.sort(reverse=True)
    return len(paths), paths


# ------------------------------------------------------------------ fibre enumeration (distinct words)

def fibre_word_count(C, Y, L, m, m2, q=2):
    """Count distinct circular words (rotation classes) over a q-ary alphabet
    of length h = m|C| + m2|Y| whose L-mer multiset equals m*1_C + m2*1_Y.

    Brute force over all q^h linear words (feasible only for tiny Exhibit S,
    h = 7, q = 2 -> 128 words), run under --deep.  Parallel edges are
    indistinguishable in a word, so this counts words, not Euler circuits.
    """
    ec = Counter(windows(C, L))
    ey = Counter(windows(Y, L))
    target = Counter()
    for e in set(ec) | set(ey):
        target[e] = m * ec.get(e, 0) + m2 * ey.get(e, 0)
    h = sum(target.values())
    nC, nY = len(C), len(Y)
    check(h == m * nC + m2 * nY, 'fibre length h = m|C| + m2|Y|')

    def rotations(w):
        n = len(w)
        return [w[i:] + w[:i] for i in range(n)]

    classes = set()
    for t in product(range(q), repeat=h):
        wc = Counter(windows(t, L))
        if wc == target:
            classes.add(min(rotations(t)))
    return len(classes)


# ------------------------------------------------------------------ sections

def sec_A():
    # Theorem 2.1: C = 0011 at L = 5, lag p = |C| = 4 <= L - 1, M_p diagonal.
    L = 5
    C = (0, 0, 1, 1)
    n = len(C)
    cnt = defaultdict(int)
    for x in range(n):
        cnt[(C[x], C[(x + 4) % n])] += 1
    check(all(k[0] == k[1] for k in cnt), 'M_4(C) diagonal')
    check(cnt[(0, 0)] == 2 and cnt[(1, 1)] == 2, 'diag counts 0:2 1:2')
    # sharpness: Y = C^3, length 12, equal normalized degree-2 marginals,
    # imprimitive; C simple.
    Y = C * 3
    check(len(Y) == 12 and len(Y) != n, 'Y length 12 != 4')
    check(marginals(Y, L, (2,)) == marginals(C, L, (2,)),
          'Y = C^3 equal normalized degree-2 marginals')
    check(not is_primitive(Y), 'Y = C^3 imprimitive')
    check(is_simple(C, L - 1), 'C = 0011 simple at L = 5')


def sec_B():
    L = 5
    K = L - 1
    groups = defaultdict(list)
    for nlen in range(1, 17):
        for w in necklaces(2, nlen):
            if is_primitive(w):
                groups[marginals(w, L, (2,))].append(w)
    multi = [g for g in groups.values() if len({len(w) for w in g}) > 1]
    check(len(multi) == 37, 'exactly 37 unequal-length primitive groups')
    w12 = (0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1)
    w16 = (0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1)
    check(len(w12) == 12 and len(w16) == 16, 'lengths 12, 16')
    check(12 % 16 and 16 % 12, 'incomparable')
    group = marginals(w12, L, (2,))
    check(w12 in groups[group] and w16 in groups[group],
          '12 and 16 homometric at degree 2')
    check(is_primitive(w12) and is_primitive(w16), 'both primitive')
    w6a = (0, 0, 1, 0, 1, 1)
    w6b = (0, 0, 1, 1, 0, 1)
    w12c = (0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1)
    w12d = (0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1)
    g = marginals(w6a, L, (2,))
    check(all(w in groups[g] for w in (w6a, w6b, w12c, w12d)), '(6,12) members')
    check(is_simple(w6a, K) and is_simple(w6b, K), 'length-6 members simple')
    check(not is_simple(w12c, K) and not is_simple(w12d, K),
          'length-12 members not simple')
    bad = 0
    for g in groups.values():
        lens = {len(w) for w in g if is_simple(w, K)}
        if len(lens) > 1:
            bad += 1
    check(bad == 0, 'no group has two simple members of different lengths')


def sec_C():
    L = 5
    K = L - 1
    words = [vertex_to_word(v, K) for v in db_cycles(2, K, 16)]
    check(len(words) == 179, 'B(2,4) has 179 simple cycles')
    check(len(set(words)) == 179, 'cycles give distinct words')
    check(all(is_simple(w, K) for w in words), 'every B(2,4) word simple')
    g2 = defaultdict(list)
    for w in words:
        g2[marginals(w, L, (2,))].append(w)
    pairs2 = sum(len(g) * (len(g) - 1) // 2 for g in g2.values())
    check(pairs2 == 353, 'B(2,4) degree-2 pairs = 353')
    check(all(len({len(w) for w in g}) == 1 for g in g2.values()),
          'B(2,4): no unequal-length degree-2 group')
    g3 = defaultdict(list)
    for w in words:
        g3[marginals(w, L, (3,))].append(w)
    pairs3 = sum(len(g) * (len(g) - 1) // 2 for g in g3.values())
    check(pairs3 == 12, 'B(2,4) degree-3 pairs = 12')
    check(all(len({len(w) for w in g}) == 1 for g in g3.values()),
          'B(2,4): no unequal-length degree-3 group')
    hist = Counter()
    for g in g3.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                hist[tuple(sorted((len(g[i]), len(g[j]))))] += 1
    check(dict(hist) == {(12, 12): 1, (13, 13): 2, (14, 14): 3,
                         (15, 15): 4, (16, 16): 2}, 'B(2,4) pair-length histogram')
    qs = Counter()
    qs2 = Counter()
    for g in g3.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                qs[quotient(g[i], g[j], L, 1, 1)[0]] += 1
                qs2[quotient(g[i], g[j], L, 1, 2)[0]] += 1
    check(dict(qs) == {32: 12}, 'Q(1,1) = 32 on all 12 pairs')
    check(dict(qs2) == {675: 12}, 'Q(1,2) = 675 on all 12 pairs')


def sec_D():
    L = 6
    K = L - 1
    words = [vertex_to_word(v, K) for v in db_cycles(2, K, 32)]
    check(len(words) == 30176, 'B(2,5) has 30176 simple cycles')
    check(len(set(words)) == 30176, 'cycles give distinct words')
    check(all(is_simple(w, K) for w in words), 'every B(2,5) word simple')
    g2 = defaultdict(list)
    for w in words:
        g2[marginals(w, L, (2,))].append(w)
    pairs2 = sum(len(g) * (len(g) - 1) // 2 for g in g2.values())
    check(pairs2 == 3727830, 'B(2,5) degree-2 pairs = 3727830')
    check(all(len({len(w) for w in g}) == 1 for g in g2.values()),
          'B(2,5): no unequal-length degree-2 group')
    g3 = defaultdict(list)
    for w in words:
        g3[marginals(w, L, (3,))].append(w)
    pairs3 = sum(len(g) * (len(g) - 1) // 2 for g in g3.values())
    check(pairs3 == 29384, 'B(2,5) degree-3 pairs = 29384')
    check(all(len({len(w) for w in g}) == 1 for g in g3.values()),
          'B(2,5): no unequal-length degree-3 group')
    rhist = Counter()
    for g in g3.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                r, _ = shared_paths(g[i], g[j], L)
                rhist[r] += 1
    check(dict(rhist) == {0: 1, 2: 5, 4: 688, 6: 16554, 8: 10120, 10: 2016},
          'B(2,5) shared-path histogram')
    check(1 not in rhist, 'no equal pair with a single shared path')
    check(all(r % 2 == 0 for r in rhist), 'shared-path counts are even')


def sec_E(deep):
    # Lemma 3.1 + Theorem 3.2 on the grid.
    for s in range(1, 4):
        for a in range(1, 4):
            for b in range(1, 4):
                for m in range(1, 4):
                    for m2 in range(1, 4):
                        tw = theta_tw(s, a, b, m, m2)
                        want = (m + m2) ** s * m ** (a - 1) * m2 ** (b - 1)
                        check(tw == want, 'theta t_w formula')
                        Q, _ = theta_quotient(s, a, b, m, m2)
                        check(Q == Fraction(factorial(m + m2 - 1),
                                            factorial(m) * factorial(m2)),
                              'theta quotient formula')
    # Corollary 3.3: Q = 1 iff min = 1 on the grid.
    for m in range(1, 4):
        for m2 in range(1, 4):
            Q, _ = theta_quotient(2, 2, 1, m, m2)
            check((Q == 1) == (min(m, m2) == 1), 'Q = 1 iff min = 1')
    # Exhibit S: L = 3, C = 0011, Y = 010, s = 2, a = 2, b = 1.
    C = (0, 0, 1, 1)
    Y = (0, 1, 0)
    L = 3
    sv = {tuple(map(int, v)) for v in ('00', '01', '10')}
    check(vertices_set(C, L) & vertices_set(Y, L) == sv, 'Exhibit S shared vertices')
    check(len(set(windows(C, L)) & set(windows(Y, L))) == 2,
          'Exhibit S shared edges = 2')
    expected = {(1, 1): Fraction(1), (1, 2): Fraction(1), (2, 1): Fraction(1),
                (1, 3): Fraction(1), (3, 1): Fraction(1),
                (2, 2): Fraction(3, 2), (2, 3): Fraction(2), (3, 2): Fraction(2),
                (3, 3): Fraction(10, 3)}
    for (m, m2), want in expected.items():
        Q, tw, A, B = quotient(C, Y, L, m, m2)
        check(Q == want, 'Exhibit S quotient %s' % ((m, m2),))
        check(Q == theta_quotient(2, 2, 1, m, m2)[0],
              'Exhibit S matches theta formula %s' % ((m, m2),))
    if deep:
        # Independent brute-force fibre word count: Exhibit S at (1, 1) has F = 1.
        F = fibre_word_count(C, Y, L, 1, 1, q=2)
        check(F == 1, 'Exhibit S fibre word count F(1,1) = 1')
        # Larger grid for Lemma 3.1 / Theorem 3.2 / Corollary 3.3.
        for s in range(1, 7):
            for a in range(1, 7):
                for b in range(1, 7):
                    for m in range(1, 7):
                        for m2 in range(1, 7):
                            tw = theta_tw(s, a, b, m, m2)
                            want = (m + m2) ** s * m ** (a - 1) * m2 ** (b - 1)
                            check(tw == want, 'deep theta t_w')
                            Q, _ = theta_quotient(s, a, b, m, m2)
                            check(Q == Fraction(factorial(m + m2 - 1),
                                                factorial(m) * factorial(m2)),
                                  'deep theta quotient')
        for m in range(1, 13):
            for m2 in range(1, 13):
                Q, _ = theta_quotient(2, 2, 1, m, m2)
                check((Q == 1) == (min(m, m2) == 1),
                      'deep Q = 1 iff min = 1')


def main():
    deep = '--deep' in sys.argv
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E(deep)
    print('OK %d checks passed' % CHECKS)


if __name__ == '__main__':
    main()
