#!/usr/bin/env python3
"""Exact checks for x10-o1-rig-506.md (#506, milestone 2, leaf O1).

Standard library only; exact integers and Fractions; no floating point in
any decision.  Exhaustive statements are complete only for the stated
bounds.  Checks no analytical proof.

Sections:
  [A] Theorem 2.1 on an instance and its sharpness example.
  [B] Proposition 2.5: primitive-necklace homometric groups, L = 5,
      lengths <= 16 (complete for that bound).
  [C] Proposition 2.6 at B(2,4), L = 5: census and Euler quotients.
  [D] Proposition 2.6 at B(2,5), L = 6: census and shared-path histogram.
  [E] Lemma 3.1, Theorem 3.2, Corollary 3.3 and the Exhibit S table.
"""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
from math import factorial, gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- utilities
def canon(counts, n):
    """Canonical form of the rational vector counts/n: (n/g, counts/g)."""
    g = n
    for c in counts.values():
        g = gcd(g, c)
    return (n // g, tuple(sorted((k, c // g) for k, c in counts.items())))


def marginals(word, L, degrees):
    """Exact canonical normalized marginals of a circular word."""
    n = len(word)
    key = []
    for r in degrees:
        if r == 2:
            for t in range(L):
                cnt = defaultdict(int)
                for x in range(n):
                    cnt[(word[x], word[(x + t) % n])] += 1
                key.append(canon(cnt, n))
        elif r == 3:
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
    n = len(word)
    return len({tuple(word[(x + i) % n] for i in range(K)) for x in range(n)}) == n


def necklaces(q, n):
    seen = set()
    out = []
    for t in product(range(q), repeat=n):
        if t in seen:
            continue
        for i in range(n):
            seen.add(t[i:] + t[:i])
        out.append(t)
    return out


def db_cycles(q, K, maxlen):
    """Simple cycles of the de Bruijn graph B(q,K) as vertex cycles, once."""
    out = []
    views = []

    def gen(pref):
        if len(pref) == K:
            views.append(tuple(pref))
            return
        for c in range(q):
            gen(pref + (c,))

    gen(())
    for start in views:
        stack = [(start, iter([start[1:] + (c,) for c in range(q)]), {start})]
        path = [start]
        while stack:
            v, it, vis = stack[-1]
            advanced = False
            for w in it:
                if w == start:
                    out.append(tuple(path))
                elif w not in vis and w > start and len(path) < maxlen:
                    path.append(w)
                    stack.append((w, iter([w[1:] + (c,) for c in range(q)]), vis | {w}))
                    advanced = True
                    break
            if not advanced:
                stack.pop()
                if path:
                    path.pop()
    return out


def word_of(vertex_cycle):
    """Circular word of a simple vertex cycle: first letters of the vertices."""
    return tuple(v[0] for v in vertex_cycle)


def windows(word, L):
    n = len(word)
    return [tuple(word[(x + i) % n] for i in range(L)) for x in range(n)]


def vertices(word, L):
    n = len(word)
    return {tuple(word[(x + i) % n] for i in range(L - 1)) for x in range(n)}


def bareiss(M):
    M = [row[:] for row in M]
    n = len(M)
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
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                M[r][c] = (M[r][c] * M[i][i] - M[r][i] * M[i][c]) // prev
        prev = M[i][i]
        if prev == 0:
            return 0
    return sign * M[-1][-1]


def tw_two_cycles(C, Y, L, m, m2):
    """Arborescence count of the multigraph m 1_C + m2 1_Y (matrix-tree)."""
    V = sorted(vertices(C, L) | vertices(Y, L))
    idx = {v: i for i, v in enumerate(V)}
    ec = Counter(windows(C, L))
    ey = Counter(windows(Y, L))
    n = len(V)
    if n == 1:
        return 1, V
    Lap = [[0] * n for _ in range(n)]
    for e in set(ec) | set(ey):
        mu = m * ec.get(e, 0) + m2 * ey.get(e, 0)
        u, v = idx[e[:-1]], idx[e[1:]]
        if u == v:
            continue
        Lap[u][u] += mu
        Lap[u][v] -= mu
    M = [[Lap[i][j] for j in range(1, n)] for i in range(1, n)]
    return bareiss(M), V


def quotient(C, Y, L, m, m2):
    tw, V = tw_two_cycles(C, Y, L, m, m2)
    ec = Counter(windows(C, L))
    ey = Counter(windows(Y, L))
    out = Counter()
    B = 1
    for e in set(ec) | set(ey):
        mu = m * ec.get(e, 0) + m2 * ey.get(e, 0)
        out[e[:-1]] += mu
        B *= factorial(mu)
    A = 1
    for o in out.values():
        A *= factorial(o - 1)
    return Fraction(tw * A, B), tw, A, B


def shared_paths(C, Y, L):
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
        n = 1
        e = st
        seen = {st}
        while e in succ and succ[e] not in seen and n <= len(shared):
            e = succ[e]
            seen.add(e)
            n += 1
        paths.append(n)
    paths.sort(reverse=True)
    return len(paths), paths


def theta_tw(s, a, b, m, m2):
    """Matrix-tree for the theta multigraph: D path length s (mult m+m2),
    P path length a (mult m), R path length b (mult m2)."""
    names = ['w'] + ['d%d' % i for i in range(1, s)] + ['u'] \
        + ['q%d' % i for i in range(1, a)] + ['r%d' % i for i in range(1, b)]
    idx = {x: i for i, x in enumerate(names)}
    n = len(names)
    Lap = [[0] * n for _ in range(n)]

    def add(u, v, mu):
        iu, iv = idx[u], idx[v]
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
    return bareiss([[Lap[i][j] for j in range(1, n)] for i in range(1, n)])


def theta_quotient(s, a, b, m, m2):
    tw = theta_tw(s, a, b, m, m2)
    A = factorial(m + m2 - 1) ** (s + 1) * factorial(m - 1) ** (a - 1) \
        * factorial(m2 - 1) ** (b - 1)
    B = factorial(m + m2) ** s * factorial(m) ** a * factorial(m2) ** b
    return Fraction(tw * A, B), tw


# ------------------------------------------------------------------- [A]
def sec_A():
    L = 5
    C = tuple(map(int, '0011'))
    # M_4(C) is diagonal at lag p = |C| = 4 <= L-1
    cnt = defaultdict(int)
    n = len(C)
    for x in range(n):
        cnt[(C[x], C[(x + 4) % n])] += 1
    check(all(k[0] == k[1] for k in cnt), 'lag p pair must be diagonal')
    check(cnt[(0, 0)] == 2 and cnt[(1, 1)] == 2, 'diag counts 0:2 1:2')
    Y = C * 3
    check(len(Y) == 12 and len(Y) != len(C), 'Y length 12')
    check(marginals(Y, L, (2,)) == marginals(C, L, (2,)),
          'Y = C^3 has equal normalized degree-2 marginals')
    check(not is_primitive(Y), 'Y = C^3 imprimitive')
    check(is_simple(C, L - 1), 'C = 0011 simple at L = 5')


# ------------------------------------------------------------------- [B]
def sec_B():
    L = 5
    K = L - 1
    groups = defaultdict(list)
    for n in range(1, 17):
        for w in necklaces(2, n):
            if is_primitive(w):
                groups[marginals(w, L, (2,))].append(w)
    multi = [g for g in groups.values() if len({len(w) for w in g}) > 1]
    check(len(multi) == 37, 'exactly 37 unequal-length primitive groups')
    # incomparable lengths 12 and 16
    w12 = tuple(map(int, '000010111011'))
    w16 = tuple(map(int, '0000011010111011'))
    check(len(w12) == 12 and len(w16) == 16, 'lengths 12, 16')
    check(gcd(12, 16) == 4 and 12 % 16 and 16 % 12, 'incomparable')
    group = marginals(w12, L, (2,))
    check(w12 in groups[group] and w16 in groups[group],
          '12 and 16 words are homometric at degree 2')
    check(is_primitive(w12) and is_primitive(w16), 'both primitive')
    # the (6,12) group with simple length-6 members
    w6a = tuple(map(int, '001011'))
    w6b = tuple(map(int, '001101'))
    w12c = tuple(map(int, '001011001101'))
    w12d = tuple(map(int, '001011010011'))
    g = marginals(w6a, L, (2,))
    check(all(w in groups[g] for w in (w6a, w6b, w12c, w12d)), '(6,12) group members')
    check(is_simple(w6a, K) and is_simple(w6b, K), 'length-6 members simple')
    check(not is_simple(w12c, K) and not is_simple(w12d, K), 'length-12 members not simple')
    # no group with two simple members of different lengths
    bad = 0
    for g in groups.values():
        lens = {len(w) for w in g if is_simple(w, K)}
        if len(lens) > 1:
            bad += 1
    check(bad == 0, 'no group has two simple members of different lengths')


# ------------------------------------------------------------------- [C]
def sec_C():
    L = 5
    K = L - 1
    words = [word_of(v) for v in db_cycles(2, K, 16)]
    check(len(words) == 179, 'B(2,4) has 179 simple cycles')
    check(len(set(words)) == 179, 'cycles are distinct words')
    check(all(is_simple(w, K) for w in words), 'every B(2,4) word is simple')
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


# ------------------------------------------------------------------- [D]
def sec_D():
    L = 6
    K = L - 1
    words = [word_of(v) for v in db_cycles(2, K, 32)]
    check(len(words) == 30176, 'B(2,5) has 30176 simple cycles')
    check(len(set(words)) == 30176, 'cycles are distinct words')
    check(all(is_simple(w, K) for w in words), 'every B(2,5) word is simple')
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


# ------------------------------------------------------------------- [E]
def sec_E():
    for s in range(1, 4):
        for a in range(1, 4):
            for b in range(1, 4):
                for m in range(1, 4):
                    for m2 in range(1, 4):
                        tw = theta_tw(s, a, b, m, m2)
                        want = (m + m2) ** s * m ** (a - 1) * m2 ** (b - 1)
                        check(tw == want, 'theta t_w formula at %s' % ((s, a, b, m, m2),))
                        Q, _ = theta_quotient(s, a, b, m, m2)
                        check(Q == Fraction(factorial(m + m2 - 1),
                                            factorial(m) * factorial(m2)),
                              'theta quotient formula at %s' % ((s, a, b, m, m2),))
    # Corollary 3.3: Q = 1 iff min = 1 on the grid
    for m in range(1, 4):
        for m2 in range(1, 4):
            Q, _ = theta_quotient(2, 2, 1, m, m2)
            check((Q == 1) == (min(m, m2) == 1), 'Q = 1 iff min = 1 at %s' % ((m, m2),))
    # Exhibit S: L = 3, C = 0011, Y = 010, s = 2, a = 2, b = 1
    C = tuple(map(int, '0011'))
    Y = tuple(map(int, '010'))
    L = 3
    check(vertices(C, L) & vertices(Y, L) == {tuple(map(int, v)) for v in ('00', '01', '10')},
          'Exhibit S shared vertices')
    check(len(set(windows(C, L)) & set(windows(Y, L))) == 2, 'Exhibit S shared edges = 2')
    expected = {(1, 1): Fraction(1), (1, 2): Fraction(1), (2, 1): Fraction(1),
                (1, 3): Fraction(1), (3, 1): Fraction(1),
                (2, 2): Fraction(3, 2), (2, 3): Fraction(2), (3, 2): Fraction(2),
                (3, 3): Fraction(10, 3)}
    for (m, m2), want in expected.items():
        Q, tw, A, B = quotient(C, Y, L, m, m2)
        check(Q == want, 'Exhibit S quotient %s' % ((m, m2),))
        check(Q == theta_quotient(2, 2, 1, m, m2)[0],
              'Exhibit S matches the theta formula %s' % ((m, m2),))


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E()
    print('OK %d checks passed' % CHECKS)


if __name__ == '__main__':
    main()
