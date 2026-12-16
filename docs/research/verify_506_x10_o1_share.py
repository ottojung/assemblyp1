#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o1-share-506.md (#506, O1).

Standard library only; exact integers and Fractions; no floating point in any
decision.

  [A] constants and cutoffs: L* = floor(C'/(560 V4max)) = 91154 and the
      L = 400 triple/quadruple thresholds < 1; necklace counts N(m,m2) = 1
      iff min(m,m2) = 1, N >= 2 iff m,m2 >= 2 (m,m2 <= 6);
  [B] exact fibre examples: the one-shared-vertex bouquet C=01, Y=02 at
      L=2 has fibre 1 for (m,m2)=(1,1) and fibre 2 = N(2,2) for (2,2);
      the edge-disjoint pair A=001, B=00011 at L=4 (2 shared vertices) has
      fibre 2 at (1,1) and 10 at (2,2) (>= N(2,2) = 2);
  [C] the two-petal numerator formula (x7-o1-r0-506.md Thm 3.5(4), with the
      repaired factor m2) on the L=2 bouquet: N_P = p m2 |e_Y - (|Y|/p) e_C|;
  [D] support equality (Lemma 3.1): at degree 2 the pair support of the
      p=401 light cycle is contained in that of the heavy cycle; at degree 3
      an unbalanced pair has a triple of Y absent from C;
  [E] pair table: (5,2,18) 12 pairs with histogram {8:1, 9:2, 10:3, 11:4,
      12:2} and (7,2,16) 6 pairs with {0:1, 2:1, 4:2, 8:2} (the r0 note's
      ranges, same counts); (6,2,18) 21 pairs, none sharing one vertex;
  [F] shared-one at degree 2 only: C=0001011, Y=0001101 at L=6 share
      exactly one vertex, have gcd 7 and equal degree-2 marginals but
      unequal degree-3 marginals (so degree 2 alone does not exclude);
  [G] truth search: for (L,q,nmax) = (4,2,16) and (5,2,16) count the
      primitive circular words with singleton own-length-L spectrum fibre
      (1040, 3955) and check no simple cycle of their spectrum graph is
      pair+triple balanced.  Complete only for the stated bounds.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, factorial, comb
import collections

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- words
def win_mult(word, L):
    n = len(word)
    wd = word + word
    return collections.Counter(wd[i:i + L] for i in range(n))


def marg(word, offs):
    n = len(word)
    wd = word + word
    return collections.Counter(tuple(wd[x + o] for o in offs) for x in range(n))


def primitive(w):
    n = len(w)
    return not any(n % d == 0 and w == w[:d] * (n // d) for d in range(1, n))


def balanced(A, B, L, maxdeg):
    h, p = len(A), len(B)
    for r in range(1, maxdeg + 1):
        for offs0 in combinations(range(1, L), r - 1):
            full = (0,) + offs0
            mA, mB = marg(A, full), marg(B, full)
            for key in set(mA) | set(mB):
                if mA.get(key, 0) * p != mB.get(key, 0) * h:
                    return False
    return True


def norm_sig(word, r, L):
    n = len(word)
    items = []
    for offs0 in combinations(range(1, L), r - 1):
        full = (0,) + offs0
        for key, k in marg(word, full).items():
            items.append(((full, key), Fraction(k, n)))
    return frozenset(items)


def vertex_set(word, L):
    n = len(word)
    wd = word + word
    return {wd[i:i + L - 1] for i in range(n)}


def edge_set(word, L):
    n = len(word)
    wd = word + word
    return [wd[i:i + L] for i in range(n)]


# ------------------------------------------------------------- Euler/BEST
def bareiss_det(M):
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


def euler_data(cnt):
    """(t_w, prod (out-1)!, prod c!) for a window multiset cnt."""
    verts = sorted({e[:-1] for e in cnt} | {e[1:] for e in cnt})
    idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)
    outdeg = collections.Counter()
    Lap = [[0] * nv for _ in range(nv)]
    for e, c in cnt.items():
        u, v = idx[e[:-1]], idx[e[1:]]
        outdeg[e[:-1]] += c
        Lap[v][v] += c
        if u != v:
            Lap[v][u] -= c
    root = idx[verts[0]]
    rows = [i for i in range(nv) if i != root]
    tw = bareiss_det([[Lap[i][j] for j in rows] for i in rows])
    num = tw
    for v in verts:
        num *= factorial(outdeg[v] - 1)
    den = 1
    for c in cnt.values():
        den *= factorial(c)
    return num, den


def fibre_words(cnt, cap=10 ** 6):
    """Exactly the set of fibre words (rotation classes of first letters)."""
    adj = collections.defaultdict(collections.Counter)
    for e, c in cnt.items():
        adj[e[:-1]][e[1:]] += c
    total = sum(cnt.values())
    out = set()
    rem = {u: dict(c) for u, c in adj.items()}

    def dfs(u, edges, used):
        if used == total:
            word = tuple(e[0][0] for e in edges)
            out.add(min(word[i:] + word[:i] for i in range(len(word))))
            return
        for v, c in list(rem.get(u, {}).items()):
            if c > 0:
                rem[u][v] -= 1
                dfs(v, edges + [(u, v)], used + 1)
                rem[u][v] += 1

    dfs(sorted(adj)[0], [], 0)
    return out


def rotations_fixing(w):
    n = len(w)
    return sum(1 for i in range(n) if w[i:] + w[:i] == w)


def totients(n):
    out = []
    for d in range(1, n + 1):
        if n % d:
            continue
        x, t, k = d, d, 2
        while k * k <= x:
            if x % k == 0:
                while x % k == 0:
                    x //= k
                t -= t // k
            k += 1
        if x > 1:
            t -= t // x
        out.append((d, t))
    return out


def necklaces(m, m2):
    """Binary necklaces with m beads of one colour and m2 of the other."""
    n = m + m2
    g = gcd(m, m2)
    total = 0
    for d, ph in totients(g):
        total += ph * comb(n // d, m // d)
    return total // n


# ------------------------------------------------------- de Bruijn cycles
def simple_cycle_words(L, q, nmax):
    """Primitive words of length <= nmax with distinct (L-1)-mers."""
    out = []
    for n in range(max(L - 1, 1), nmax + 1):
        for mask in range(q ** n):
            w = []
            x = mask
            for _ in range(n):
                w.append(x % q)
                x //= q
            w = tuple(w)
            if not primitive(w):
                continue
            if w != min(w[i:] + w[:i] for i in range(n)):
                continue
            if len(vertex_set(w, L)) == n:
                out.append(w)
    return out


def pair_search(L, q, nmax):
    words = simple_cycle_words(L, q, nmax)
    groups = collections.defaultdict(list)
    for w in words:
        groups[norm_sig(w, 2, L)].append(w)
    pairs = []
    for g in groups.values():
        for A, B in combinations(g, 2):
            if gcd(len(A), len(B)) == 1:
                continue
            if norm_sig(A, 3, L) == norm_sig(B, 3, L):
                pairs.append((A, B))
    hist = collections.Counter()
    for A, B in pairs:
        hist[len(vertex_set(A, L) & vertex_set(B, L))] += 1
    return pairs, dict(sorted(hist.items()))


# ------------------------------------------------------------ truth search
def fibre_singleton(w, L):
    return len(fibre_words(win_mult(w, L))) == 1


def simple_cycles_of(w, L):
    n = len(w)
    adj = collections.defaultdict(list)
    for e in edge_set(w, L):
        adj[e[:-1]].append(e[1:])
    out = []
    for v0 in sorted(vertex_set(w, L)):
        stack = [(v0,)]
        while stack:
            path = stack.pop()
            for nv in adj[path[-1]]:
                if nv == v0:
                    if L <= len(path) < n:
                        out.append(tuple(x[0] for x in path))
                elif nv > v0 and nv not in path:
                    stack.append(path + (nv,))
    return out


def truth_search(L, q, nmax):
    kept = tested = hits = 0
    for n in range(L, nmax + 1):
        for mask in range(q ** n):
            w = []
            x = mask
            for _ in range(n):
                w.append(x % q)
                x //= q
            w = tuple(w)
            if not primitive(w):
                continue
            if w != min(w[i:] + w[:i] for i in range(n)):
                continue
            if not fibre_singleton(w, L):
                continue
            kept += 1
            for C in simple_cycles_of(w, L):
                tested += 1
                if balanced(w, C, L, 3):
                    hits += 1
    return kept, tested, hits


# --------------------------------------------------------------- sections
def sec_A():
    Cprime = 1252698796
    alpha = Fraction(59, 56)
    V3max = 9 * alpha ** 6 + Fraction(1, 4)
    V4max = 16 * alpha ** 8 + Fraction(1, 4)
    # exact floor(C' / (560 V4max))
    den = 560 * V4max
    Lstar = (Cprime * den.denominator) // den.numerator
    check(Lstar == 91154, f"[A1] L* = {Lstar} == 91154")
    check(560 * V4max * (Lstar + 1) > Cprime, "[A2] L* is the exact floor cutoff")
    check(560 * V4max * 400 < Cprime, "[A3] quadruple threshold < 1 at L = 400")
    check(560 * V3max * 400 < Cprime, "[A4] triple threshold < 1 at L = 400")
    for m in range(1, 7):
        for m2 in range(1, 7):
            N = necklaces(m, m2)
            if min(m, m2) == 1:
                check(N == 1, f"[A5] N({m},{m2}) = 1 when min = 1")
            else:
                check(N >= 2, f"[A6] N({m},{m2}) >= 2 when both >= 2")


def sec_B():
    L = 2
    C, Y = (0, 1), (0, 2)
    check(len(vertex_set(C, L) & vertex_set(Y, L)) == 1, "[B1] C, Y share one vertex")
    cnt = win_mult(C, L) + win_mult(Y, L)
    fw = fibre_words(cnt)
    check(len(fw) == 1 and fw == {(0, 1, 0, 2)}, f"[B2] (1,1) bouquet fibre 1: {fw}")
    cnt = collections.Counter({k: 2 * v for k, v in cnt.items()})
    fw = fibre_words(cnt)
    check(len(fw) == 2 and len(fw) == necklaces(2, 2), f"[B3] (2,2) bouquet fibre 2 = N(2,2): {fw}")
    # edge-disjoint pair at L = 4 with two shared vertices
    L = 4
    A, B = (0, 0, 1), (0, 0, 0, 1, 1)
    check(len(vertex_set(A, L) & vertex_set(B, L)) == 2, "[B4] A, B share two vertices")
    check(len(set(edge_set(A, L)) & set(edge_set(B, L))) == 0, "[B5] A, B edge-disjoint")
    cnt = win_mult(A, L) + win_mult(B, L)
    check(len(fibre_words(cnt)) == 2, "[B6] (1,1) edge-disjoint fibre 2")
    cnt = collections.Counter({k: 2 * v for k, v in win_mult(A, L).items()})
    cnt += collections.Counter({k: 2 * v for k, v in win_mult(B, L).items()})
    check(len(fibre_words(cnt)) == 10, "[B7] (2,2) edge-disjoint fibre 10")
    # L = 6 mechanism of x7-o1-tb-506.md Sec. 5.1: edge-disjoint, 4 shared vertices
    L = 6
    Cm, Wm = tuple("AAACAACCCACC"), tuple("AAACCACCCAAC")
    check(len(vertex_set(Cm, L) & vertex_set(Wm, L)) == 4, "[B8] mechanism: 4 shared vertices")
    check(len(set(edge_set(Cm, L)) & set(edge_set(Wm, L))) == 0, "[B9] mechanism: edge-disjoint")
    cnt = win_mult(Cm, L) + win_mult(Wm, L)
    check(len(fibre_words(cnt)) == 4, "[B10] mechanism: (1,1) fibre 4")
    cnt = collections.Counter({k: 2 * v for k, v in win_mult(Cm, L).items()})
    cnt += collections.Counter({k: 2 * v for k, v in win_mult(Wm, L).items()})
    check(len(fibre_words(cnt)) == 164, "[B11] mechanism: (2,2) fibre 164 >= N(2,2)")


def sec_C():
    L = 2
    C, Y = (0, 1), (0, 2)
    m, m2 = 1, 2
    p, r = len(C), len(Y)
    h = m * p + m2 * r
    cnt = win_mult(C, L)
    cnt += collections.Counter({k: m2 * v for k, v in win_mult(Y, L).items()})
    for offs in [(0, 1)]:
        for key in set(marg(C, offs)) | set(marg(Y, offs)):
            d_h = cnt[key]
            eC = marg(C, offs).get(key, 0)
            eY = marg(Y, offs).get(key, 0)
            N_actual = abs(p * d_h - eC * h)
            N_formula = p * m2 * abs(eY - Fraction(r, p) * eC)
            check(N_actual == N_formula, f"[C1] numerator {N_actual} == {N_formula} at {key}")
    # the displayed formula without m2 would be wrong on this instance
    key = (0, 2)
    d_h = cnt[key]
    eC = marg(C, (0, 1)).get(key, 0)
    N_nom2 = p * abs(marg(Y, (0, 1)).get(key, 0) - Fraction(r, p) * eC)
    check(abs(p * d_h - eC * h) != N_nom2, "[C2] the m2 factor is needed")


def sec_D():
    L = 400
    C = tuple("A" * 397 + "CACC")
    Y = tuple("A" * 397 + "CCAC")
    # degree-2 support: every pair of Y occurs in C
    ok = True
    for t in range(1, L):
        mC, mY = marg(C, (0, t)), marg(Y, (0, t))
        for key in mY:
            if mC.get(key, 0) == 0:
                ok = False
    check(ok, "[D1] p=401: pair support of Y contained in C")
    # degree-3: find a triple of Y absent from the bouquet light cycle? use a
    # small unbalanced witness instead: C=001, B=00011 at L=4.
    L = 4
    A, B = (0, 0, 1), (0, 0, 0, 1, 1)
    bad = None
    for s, t in combinations(range(1, L), 2):
        mA, mB = marg(A, (0, s, t)), marg(B, (0, s, t))
        for key in mB:
            if mA.get(key, 0) == 0:
                bad = (s, t, key)
    check(bad is not None, "[D2] an unbalanced pair has a triple of B absent from A")
    check(not balanced(A, B, L, 3), "[D3] and is not triple-balanced")


def sec_E():
    pairs5, hist5 = pair_search(5, 2, 18)
    check(len(pairs5) == 12, f"[E1] (5,2,18) 12 pairs ({len(pairs5)})")
    check(hist5 == {12: 1, 13: 2, 14: 3, 15: 4, 16: 2}, f"[E2] (5,2,18) histogram {hist5}")
    pairs7, hist7 = pair_search(7, 2, 16)
    check(len(pairs7) == 6, f"[E3] (7,2,16) 6 pairs ({len(pairs7)})")
    check(hist7 == {0: 1, 2: 1, 4: 2, 8: 2}, f"[E4] (7,2,16) histogram {hist7}")
    pairs6, hist6 = pair_search(6, 2, 18)
    check(len(pairs6) == 21, f"[E5] (6,2,18) 21 pairs ({len(pairs6)})")
    check(1 not in hist6, f"[E6] (6,2,18) none shares exactly one vertex ({hist6})")


def sec_F():
    L = 6
    C, Y = (0, 0, 0, 1, 0, 1, 1), (0, 0, 0, 1, 1, 0, 1)
    check(len(vertex_set(C, L) & vertex_set(Y, L)) == 1, "[F1] exactly one shared vertex")
    check(gcd(len(C), len(Y)) == 7, "[F2] gcd 7")
    check(balanced(C, Y, L, 2), "[F3] equal degree-2 marginals")
    check(not balanced(C, Y, L, 3), "[F4] unequal degree-3 marginals")


def sec_G():
    for (L, q, nmax, exp_kept) in [(4, 2, 16, 1040), (5, 2, 16, 3955)]:
        kept, tested, hits = truth_search(L, q, nmax)
        check(kept == exp_kept, f"[G] ({L},{q},{nmax}) singleton-fibre count {kept} == {exp_kept}")
        check(tested > 0, f"[G] ({L},{q},{nmax}) cycles tested ({tested})")
        check(hits == 0, f"[G] ({L},{q},{nmax}) no pair+triple-balanced truth")


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_E()
    sec_F()
    sec_G()
    print()
    if FAILS:
        print("FAILED", len(FAILS), "of", CHECKS, "checks")
        for f in FAILS:
            print("  FAIL:", f)
        raise SystemExit(1)
    print("OK", CHECKS, "checks passed")


if __name__ == "__main__":
    main()
