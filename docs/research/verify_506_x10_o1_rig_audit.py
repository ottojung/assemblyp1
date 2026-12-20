#!/usr/bin/env python3
"""Independent audit verifier for x10-o1-rig-506.md (#506, milestone 2, O1).

Written from the definitions for the audit; no code is imported from the
packet verifier `verify_506_x10_o1_rig.py` and none of its routines are
reused.  Standard library only; exact integers and `Fraction`s; no floating
point in any decision.

Sections:
  [A] Theorem 2.1 instance and its sharpness example.
  [B] Proposition 2.5: primitive-necklace homometric groups at L = 5,
      lengths <= 16 (complete for the bound).
  [C] Proposition 2.6 at B(2,4), L = 5: census, length pairs, Euler
      quotients, and the Sec. 3.1 arborescence/factorial decomposition.
  [D] Proposition 2.6 at B(2,5), L = 6: census, length pairs, shared-path
      histogram, and the explicit r = 0 pair.
  [E] Lemma 3.1 / Theorem 3.2 on a parameter grid, and the second equality
      displayed in Theorem 3.2 (which is false as printed; repair R-O1R-2).
  [F] Corollary 3.3 over a wider multiplicity grid.
  [G] Exhibit S: shared structure, the exact Q/t_w table, and F(1,1) = 1
      by own Euler-circuit enumeration.
Optional:
  --deep   a sample of complete-B(2,5) Euler quotients at (1,1), supporting
           the imported minimum Q(1,1) = 4 of the share audit.

The exhaustive statements are complete only for the stated bounds.
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# --------------------------------------------------------------- utilities
def necklaces_prim(q, n):
    """Primitive necklaces of length n over q letters, as words."""
    seen = set()
    out = []
    for t in product(range(q), repeat=n):
        if t in seen:
            continue
        for i in range(n):
            seen.add(t[i:] + t[:i])
        if all(t != t[:d] * (n // d) for d in range(1, n) if n % d == 0):
            out.append(t)
    return out


def windows(w, L):
    n = len(w)
    return [tuple(w[(x + i) % n] for i in range(L)) for x in range(n)]


def is_simple(w, L):
    """All (L-1)-mers distinct: a simple cycle of the spectrum graph."""
    return len({tuple(w[(x + i) % len(w)] for i in range(L - 1))
                for x in range(len(w))}) == len(w)


def marginal_key(w, L, deg):
    """Exact normalized degree-deg marginal; offset sets containing 0.

    Every offset set is a translate of one containing 0, so equality of the
    normalized count vectors over these sets is the full degree-deg
    marginal equality.
    """
    n = len(w)
    if deg == 2:
        offsets = [(0, t) for t in range(1, L)]
    elif deg == 3:
        offsets = [(0, s, t) for s in range(1, L) for t in range(s + 1, L)]
    else:
        raise ValueError(deg)
    key = []
    for off in offsets:
        cnt = Counter(tuple(w[(x + o) % n] for o in off) for x in range(n))
        g = n
        for c in cnt.values():
            g = gcd(g, c)
        key.append((n // g, tuple(sorted((k, c // g) for k, c in cnt.items()))))
    return tuple(key)


def grouped(words, L, deg):
    groups = defaultdict(list)
    for w in words:
        groups[marginal_key(w, L, deg)].append(w)
    return groups


def pair_total(groups):
    return sum(len(g) * (len(g) - 1) // 2 for g in groups.values())


def de_bruijn_cycles(q, K):
    """All simple directed cycles of B(q,K) as circular words, once each.

    Iterative DFS rooted at the minimum vertex of the cycle; all other
    vertices are larger than the root.  A simple cycle has a unique minimum
    vertex and a unique directed traversal, so nothing is double counted.
    """
    verts = sorted(product(range(q), repeat=K))
    succ = {v: [v[1:] + (c,) for c in range(q)] for v in verts}
    cycles = []
    for root in verts:
        stack = [(root, iter(succ[root]), [root])]
        visited = {root}
        while stack:
            v, it, path = stack[-1]
            advanced = False
            for w in it:
                if w == root:
                    cycles.append(tuple(x[0] for x in path))
                elif w not in visited and w > root:
                    visited.add(w)
                    path.append(w)
                    stack.append((w, iter(succ[w]), path))
                    advanced = True
                    break
            if not advanced:
                stack.pop()
                visited.discard(path.pop())
    return cycles


def det_int(M):
    """Exact determinant by fraction-free (Bareiss) elimination."""
    A = [row[:] for row in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n):
        piv = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for r in range(k + 1, n):
            for c in range(k + 1, n):
                A[r][c] = (A[r][c] * A[k][k] - A[r][k] * A[k][c]) // prev
        prev = A[k][k]
    return sign * A[-1][-1]


def two_petal_data(words, L, mults):
    """(t_w, A, B, Q, n_C, n_Y, k, s) of the multigraph sum mults[i] 1_{words[i]}."""
    verts = sorted({v for w in words
                    for v in {tuple(w[(x + i) % len(w)] for i in range(L - 1))
                              for x in range(len(w))}})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    ec = [Counter(windows(w, L)) for w in words]
    out = Counter()
    B = 1
    edge_mult = Counter()
    for e_count, mu in zip(ec, mults):
        for e, c in e_count.items():
            edge_mult[e] += mu * c
    for e, c in edge_mult.items():
        out[e[:-1]] += c
        B *= factorial(c)
    A = 1
    for o in out.values():
        A *= factorial(o - 1)
    if n == 1:
        tw = 1
    else:
        Lap = [[0] * n for _ in range(n)]
        for e, c in edge_mult.items():
            u, v = idx[e[:-1]], idx[e[1:]]
            if u == v:
                continue
            Lap[u][u] += c
            Lap[u][v] -= c
        tw = det_int([[Lap[i][j] for j in range(1, n)] for i in range(1, n)])
    n_C = len({v for v in verts if v in {e[:-1] for e in ec[0]}} - {e[:-1] for e in ec[1]})
    n_Y = len({v for v in verts if v in {e[:-1] for e in ec[1]}} - {e[:-1] for e in ec[0]})
    k = n - n_C - n_Y
    s = len(set(ec[0]) & set(ec[1])) if len(words) == 2 else None
    return tw, A, B, Fraction(tw * A, B), n_C, n_Y, k, s


def shared_paths(C, Y, L):
    """Maximal shared directed paths of two simple cycles."""
    eC = set(windows(C, L))
    eY = set(windows(Y, L))
    shared = eC & eY
    if not shared:
        return 0, []
    wC = windows(C, L)
    pos = {e: i for i, e in enumerate(wC)}
    succ = {}
    for e in shared:
        nxt = wC[(pos[e] + 1) % len(wC)]
        if nxt in shared:
            succ[e] = nxt
    haspred = set(succ.values())
    lengths = []
    for e in shared - haspred:
        ln = 1
        x = e
        seen = {x}
        while x in succ:
            x = succ[x]
            assert x not in seen
            seen.add(x)
            ln += 1
        lengths.append(ln)
    assert sum(lengths) == len(shared)
    lengths.sort(reverse=True)
    return len(lengths), lengths


def theta_edges(s, a, b, m, m2):
    """Edge list (tail, head, multiplicity) of the one-shared-path theta graph.

    D: w -> ... -> u (s edges, mult m+m2); P: u -> ... -> w (a edges, mult m);
    R: u -> ... -> w (b edges, mult m2).
    """
    names = (['w'] + ['d%d' % i for i in range(1, s)] + ['u']
             + ['q%d' % i for i in range(1, a)] + ['r%d' % i for i in range(1, b)])
    E = []
    prev = 'w'
    for i in range(1, s + 1):
        cur = 'u' if i == s else 'd%d' % i
        E.append((prev, cur, m + m2))
        prev = cur
    prev = 'u'
    for i in range(1, a):
        E.append((prev, 'q%d' % i, m))
        prev = 'q%d' % i
    E.append((prev, 'w', m))
    prev = 'u'
    for i in range(1, b):
        E.append((prev, 'r%d' % i, m2))
        prev = 'r%d' % i
    E.append((prev, 'w', m2))
    return names, E


def theta_tw(s, a, b, m, m2):
    names, E = theta_edges(s, a, b, m, m2)
    idx = {x: i for i, x in enumerate(names)}
    n = len(names)
    if n == 1:
        return 1
    Lap = [[0] * n for _ in range(n)]
    for u, v, mu in E:
        iu, iv = idx[u], idx[v]
        if iu == iv:
            continue
        Lap[iu][iu] += mu
        Lap[iu][iv] -= mu
    return det_int([[Lap[i][j] for j in range(1, n)] for i in range(1, n)])


def theta_quotient(s, a, b, m, m2):
    tw = theta_tw(s, a, b, m, m2)
    A = (factorial(m + m2 - 1) ** (s + 1) * factorial(m - 1) ** (a - 1)
         * factorial(m2 - 1) ** (b - 1))
    B = factorial(m + m2) ** s * factorial(m) ** a * factorial(m2) ** b
    return Fraction(tw * A, B), tw


def euler_words(edge_mult):
    """Distinct circular words with a given multiset of L-mer windows.

    Brute-force enumeration of cyclic edge-type Euler sequences (parallel
    edges of one type indistinguishable), i.e. the fibre F(c) of the r0 note.
    """
    edges = sorted(edge_mult)
    total = sum(edge_mult.values())
    words = set()

    def rec(cur, used, path):
        if len(path) == total:
            if cur == path[0][:-1]:
                verts = [path[0][:-1]] + [e[1:] for e in path]
                assert all(verts[i] == path[i][:-1] for i in range(len(path)))
                assert verts[-1] == verts[0]
                words.add(tuple(v[0] for v in verts[:-1]))
            return
        for e in edges:
            if used[e] < edge_mult[e] and e[:-1] == cur:
                used[e] += 1
                path.append(e)
                rec(e[1:], used, path)
                path.pop()
                used[e] -= 1

    for st in sorted({e[:-1] for e in edges}):
        rec(st, Counter(), [])
    canon = set()
    for w in words:
        n = len(w)
        canon.add(min(w[i:] + w[:i] for i in range(n)))
    return canon


# --------------------------------------------------------------------- [A]
def sec_A():
    L = 5
    C = tuple(map(int, '0011'))
    n = len(C)
    cnt = Counter((C[x], C[(x + n) % n]) for x in range(n))  # lag |C| = 4 = L-1
    check(set(cnt) == {(0, 0), (1, 1)}, 'M_p(C) is diagonal')
    check(cnt[(0, 0)] == 2 and cnt[(1, 1)] == 2, 'diagonal counts 2, 2')
    Y = C * 3
    check(len(Y) == 12 and len(Y) != n, 'Y = C^3 has length 12')
    check(marginal_key(Y, L, 2) == marginal_key(C, L, 2),
          'Y = C^3 has equal normalized degree-2 marginals')
    check(not all(len(Y) % d != 0 or Y != Y[:d] * (len(Y) // d)
                  for d in range(1, len(Y))), 'Y is imprimitive')
    check(is_simple(C, L), 'C is simple at L = 5')


# --------------------------------------------------------------------- [B]
def sec_B():
    L = 5
    groups = defaultdict(list)
    for n in range(1, 17):
        for w in necklaces_prim(2, n):
            groups[marginal_key(w, L, 2)].append(w)
    multi = [g for g in groups.values() if len({len(w) for w in g}) > 1]
    check(len(multi) == 37, 'exactly 37 unequal-length primitive groups')
    w12 = tuple(map(int, '000010111011'))
    w16 = tuple(map(int, '0000011010111011'))
    check(len(w12) == 12 and len(w16) == 16, 'lengths 12 and 16')
    check(gcd(12, 16) == 4 and 12 % 16 and 16 % 12, 'lengths incomparable')
    g = marginal_key(w12, L, 2)
    check(w12 in groups[g] and w16 in groups[g], '12 and 16 homometric')
    check(all(all(w != w[:d] * (len(w) // d) for d in range(1, len(w)) if len(w) % d == 0)
              for w in (w12, w16)), 'both primitive')
    w6a = tuple(map(int, '001011'))
    w6b = tuple(map(int, '001101'))
    w12c = tuple(map(int, '001011001101'))
    w12d = tuple(map(int, '001011010011'))
    h = marginal_key(w6a, L, 2)
    check(all(w in groups[h] for w in (w6a, w6b, w12c, w12d)),
          'the (6,12) group contains all four words')
    check(is_simple(w6a, L) and is_simple(w6b, L), 'length-6 members are simple')
    check(not is_simple(w12c, L) and not is_simple(w12d, L),
          'length-12 members are not simple')
    bad = sum(1 for grp in groups.values()
              if len({len(w) for w in grp if is_simple(w, L)}) > 1)
    check(bad == 0, 'no group has two simple members of different lengths')
    # the L = 3 proof sentence: the window multiset alone does not determine
    # a circular word (it does for simple cycles)
    wa = tuple(map(int, '001011'))
    wb = tuple(map(int, '001101'))
    check(Counter(windows(wa, 3)) == Counter(windows(wb, 3)) and wa != wb,
          'window multiset does not determine a general circular word')


# --------------------------------------------------------------------- [C]
def sec_C():
    L = 5
    words = de_bruijn_cycles(2, L - 1)
    check(len(words) == 179, 'B(2,4) has 179 simple cycles')
    check(len(set(words)) == 179, 'B(2,4) cycles are distinct words')
    check(all(is_simple(w, L) for w in words), 'every B(2,4) word is simple')
    g2 = grouped(words, L, 2)
    check(pair_total(g2) == 353, 'B(2,4) degree-2 pairs = 353')
    check(all(len({len(w) for w in g}) == 1 for g in g2.values()),
          'B(2,4): no unequal-length degree-2 group')
    g3 = grouped(words, L, 3)
    check(pair_total(g3) == 12, 'B(2,4) degree-3 pairs = 12')
    check(all(len({len(w) for w in g}) == 1 for g in g3.values()),
          'B(2,4): no unequal-length degree-3 group')
    hist = Counter()
    q11 = Counter()
    q12 = Counter()
    for g in g3.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                hist[tuple(sorted((len(g[i]), len(g[j]))))] += 1
                q11[two_petal_data([g[i], g[j]], L, [1, 1])[3]] += 1
                tw, A, B, Q, n_C, n_Y, k, s = two_petal_data([g[i], g[j]], L, [1, 2])
                q12[Q] += 1
                # Sec. 3.1 display: A and B factor through n_C, n_Y, k, s
                check(A == (factorial(1) ** n_C * factorial(1) ** n_Y
                            * factorial(2) ** k), 'Sec. 3.1 A decomposition at (1,2)')
                check(B == (factorial(1) ** (len(g[i]) - s) * factorial(2) ** (len(g[j]) - s)
                            * factorial(3) ** s), 'Sec. 3.1 B decomposition at (1,2)')
    check(dict(hist) == {(12, 12): 1, (13, 13): 2, (14, 14): 3,
                         (15, 15): 4, (16, 16): 2}, 'B(2,4) pair-length histogram')
    check(dict(q11) == {Fraction(32): 12}, 'Q(1,1) = 32 on all twelve pairs')
    check(dict(q12) == {Fraction(675): 12}, 'Q(1,2) = 675 on all twelve pairs')


# --------------------------------------------------------------------- [D]
def sec_D():
    L = 6
    words = de_bruijn_cycles(2, L - 1)
    check(len(words) == 30176, 'B(2,5) has 30176 simple cycles')
    check(len(set(words)) == 30176, 'B(2,5) cycles are distinct words')
    check(all(is_simple(w, L) for w in words),
          'every one of the 30176 B(2,5) words is simple')
    g2 = grouped(words, L, 2)
    check(pair_total(g2) == 3727830, 'B(2,5) degree-2 pairs = 3727830')
    check(all(len({len(w) for w in g}) == 1 for g in g2.values()),
          'B(2,5): no unequal-length degree-2 group')
    g3 = grouped(words, L, 3)
    check(pair_total(g3) == 29384, 'B(2,5) degree-3 pairs = 29384')
    check(all(len({len(w) for w in g}) == 1 for g in g3.values()),
          'B(2,5): no unequal-length degree-3 group')
    # equal-(2,3) pairs are exactly the degree-3 pairs
    in2 = sum(1 for g in g3.values() for i in range(len(g)) for j in range(i + 1, len(g))
              if marginal_key(g[i], L, 2) == marginal_key(g[j], L, 2))
    check(in2 == 29384, 'every degree-3 pair is also a degree-2 pair')
    rhist = Counter()
    lhist = Counter()
    zero_pair = None
    for g in g3.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                lhist[tuple(sorted((len(g[i]), len(g[j]))))] += 1
                r, pl = shared_paths(g[i], g[j], L)
                rhist[r] += 1
                if r == 0:
                    zero_pair = (g[i], g[j])
    check(dict(rhist) == {0: 1, 2: 5, 4: 688, 6: 16554, 8: 10120, 10: 2016},
          'B(2,5) shared-path histogram')
    check(rhist.get(1, 0) == 0, 'no equal pair has a single shared path')
    check(all(r % 2 == 0 for r in rhist), 'shared-path counts are even')
    check(zero_pair is not None and not (set(windows(zero_pair[0], L))
                                        & set(windows(zero_pair[1], L))),
          'the r = 0 pair has no shared edge')
    check(all(p == q for p, q in lhist), 'every equal pair has equal lengths')
    first = [(12, 12), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18)]
    check([lhist[x] for x in first] == [1, 1, 2, 4, 4, 9],
          'B(2,5) pair-length histogram starts 1,1,2,4,4,9')


# --------------------------------------------------------------------- [E]
def sec_E():
    for s in range(1, 4):
        for a in range(1, 4):
            for b in range(1, 4):
                for m in range(1, 4):
                    for m2 in range(1, 4):
                        tw = theta_tw(s, a, b, m, m2)
                        check(tw == (m + m2) ** s * m ** (a - 1) * m2 ** (b - 1),
                              'Lemma 3.1 at %s' % ((s, a, b, m, m2),))
                        Q, _ = theta_quotient(s, a, b, m, m2)
                        want = Fraction(factorial(m + m2 - 1),
                                        factorial(m) * factorial(m2))
                        check(Q == want, 'Theorem 3.2 first formula at %s'
                              % ((s, a, b, m, m2),))
    # Theorem 3.2's second displayed equality as printed is the reciprocal of
    # the truth; the correct identity is Q = binom(m+m2,m)/(m+m2).
    for m, m2 in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]:
        Q, _ = theta_quotient(2, 2, 1, m, m2)
        good = Fraction(factorial(m + m2), factorial(m) * factorial(m2) * (m + m2))
        check(Q == good, 'Theorem 3.2 corrected second equality at %s' % ((m, m2),))
        if m == m2 == 1:
            check(Q == 1 and Fraction(1, (m + m2) * factorial(m + m2)
                                      // (factorial(m) * factorial(m2))) == Fraction(1, 4),
                  'the printed reciprocal equality is false at (1,1)')


# --------------------------------------------------------------------- [F]
def sec_F():
    for m in range(1, 13):
        for m2 in range(1, 13):
            Q, _ = theta_quotient(2, 2, 1, m, m2)
            check((Q == 1) == (min(m, m2) == 1), 'Q = 1 iff min = 1 at %s' % ((m, m2),))
            check((Q > 1) == (min(m, m2) >= 2), 'Q > 1 iff both >= 2 at %s' % ((m, m2),))


# --------------------------------------------------------------------- [G]
def sec_G():
    C = tuple(map(int, '0011'))
    Y = tuple(map(int, '010'))
    L = 3
    vC = {tuple(C[(x + i) % len(C)] for i in range(L - 1)) for x in range(len(C))}
    vY = {tuple(Y[(x + i) % len(Y)] for i in range(L - 1)) for x in range(len(Y))}
    check(vC & vY == {(0, 0), (0, 1), (1, 0)}, 'Exhibit S shared vertices')
    check(len(set(windows(C, L)) & set(windows(Y, L))) == 2,
          'Exhibit S shared edges = 2')
    s = 2
    a = len(C) - s
    b = len(Y) - s
    check((s, a, b) == (2, 2, 1), 'Exhibit S theta parameters (2,2,1)')
    expected = {(1, 1): Fraction(1), (1, 2): Fraction(1), (2, 1): Fraction(1),
                (1, 3): Fraction(1), (3, 1): Fraction(1),
                (2, 2): Fraction(3, 2), (2, 3): Fraction(2), (3, 2): Fraction(2),
                (3, 3): Fraction(10, 3)}
    twant = {(1, 1): 4, (1, 2): 9, (2, 1): 18, (1, 3): 16, (3, 1): 48,
             (2, 2): 32, (2, 3): 50, (3, 2): 75, (3, 3): 108}
    for (m, m2), want in expected.items():
        tw, A, B, Q, n_C, n_Y, k, sh = two_petal_data([C, Y], L, [m, m2])
        check(Q == want, 'Exhibit S quotient at %s' % ((m, m2),))
        check(tw == twant[(m, m2)], 'Exhibit S t_w at %s' % ((m, m2),))
        check(Q == theta_quotient(s, a, b, m, m2)[0],
              'Exhibit S matches the theta formula at %s' % ((m, m2),))
        check((n_C, n_Y, k, sh) == (a - 1, b - 1, s + 1, s),
              'Exhibit S counts at %s' % ((m, m2),))
    em = Counter()
    for w, mu in [(C, 1), (Y, 1)]:
        for e, c in Counter(windows(w, L)).items():
            em[e] += mu * c
    fibre = euler_words(em)
    check(len(fibre) == 1, 'Exhibit S has F(1,1) = 1')
    S = tuple(map(int, '0011001'))
    check(next(iter(fibre)) == min(S[i:] + S[:i] for i in range(len(S))),
          'the unique fibre word is S = 0011001')


# ------------------------------------------------------------------ [deep]
def deep():
    L = 6
    words = de_bruijn_cycles(2, L - 1)
    g3 = grouped(words, L, 3)
    done = 0
    qmin = None
    for g in g3.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if done >= 12:
                    print('deep: sampled %d pairs, minimum Q(1,1) = %s' % (done, qmin))
                    return
                Q = two_petal_data([g[i], g[j]], L, [1, 1])[3]
                qmin = Q if qmin is None else min(qmin, Q)
                done += 1
    print('deep: sampled %d pairs, minimum Q(1,1) = %s' % (done, qmin))


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E()
    sec_F()
    sec_G()
    if '--deep' in sys.argv[1:]:
        deep()
    print('OK %d checks passed' % CHECKS)


if __name__ == '__main__':
    main()
