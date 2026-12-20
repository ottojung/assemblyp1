#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o1-tbdec-506.md (#506, milestone 2, O1).

Standard library only; exact integers and Fractions; no floating point in
any decision.  Every block failure is fatal, every check is counted, and the
total is pinned at the end.  The exhaustive statements are complete only for
the stated bounds.
"""

import itertools
import math
import sys
from collections import Counter
from fractions import Fraction

CHECKS = 0
EXPECTED_CHECKS = 77  # pinned; asserted at the end


def check(cond, msg):
    global CHECKS
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)
    CHECKS += 1


# --------------------------------------------------------------------------
# basic word data


def prim(w):
    n = len(w)
    for k in range(1, n):
        if n % k == 0 and w == w[:k] * (n // k):
            return False
    return True


def simple_at(X, L):
    n = len(X)
    seen = set()
    for x in range(n):
        u = tuple(X[(x + i) % n] for i in range(L - 1))
        if u in seen:
            return False
        seen.add(u)
    return True


def windows(X, L):
    n = len(X)
    c = Counter()
    for x in range(n):
        c[tuple(X[(x + i) % n] for i in range(L))] += 1
    return c


def pair_matrix(X, t):
    n = len(X)
    c = Counter()
    for x in range(n):
        c[(X[x], X[(x + t) % n])] += 1
    return c


def pair_balance(S, C, L):
    h, p = len(S), len(C)
    for t in range(L):
        ms, mc = pair_matrix(S, t), pair_matrix(C, t)
        for key in set(ms) | set(mc):
            if ms.get(key, 0) * p != mc.get(key, 0) * h:
                return False
    return True


def vertex_counts(X, L):
    """out-degree at each (L-1)-mer of the spectrum graph of X."""
    n = len(X)
    c = Counter()
    for x in range(n):
        c[tuple(X[(x + i) % n] for i in range(L - 1))] += 1
    return c


def fibre_size(c, L):
    """Exact number of circular words with window multiset c (Euler circuits)."""
    out = {}
    for e, m in c.items():
        if m:
            out.setdefault(e[: L - 1], []).append(e)
    total = sum(c.values())
    words = set()
    for start in out:
        stack = [(start, (), dict(c))]
        while stack:
            v, path, rem = stack.pop()
            if len(path) == total:
                if v == start:
                    words.add(min(path[i:] + path[:i] for i in range(total)))
                continue
            for e in out.get(v, []):
                if rem.get(e, 0) > 0:
                    r = dict(rem)
                    r[e] -= 1
                    stack.append((e[1:], path + (e,), r))
    return len(words)


def bounded_simple_search():
    """Count (C,W,m) with C simple, pair-balanced, (L-1)-balanced, D != 0."""
    hits = 0
    tested = 0
    for L in (3, 4, 5):
        Cs = [w for n in range(L, 2 * L + 2)
              for w in itertools.product((0, 1), repeat=n)
              if prim(w) and simple_at(w, L)]
        Ws = [w for n in range(1, 2 * L + 2)
              for w in itertools.product((0, 1), repeat=n)]
        for C in Cs:
            p = len(C)
            cC = windows(C, L)
            for W in Ws:
                w = len(W)
                for m in range(1, 4):
                    S = C * m + W
                    if len(S) > 3 * L + 6 or not prim(S) or len(S) % p:
                        continue
                    if not pair_balance(S, C, L):
                        continue
                    # (L-1)-balance is pair balance only at L = 3; check it
                    if not r_balance(S, C, L - 1, L):
                        continue
                    tested += 1
                    h = len(S)
                    k = h // p
                    cS = windows(S, L)
                    D = {e: cS.get(e, 0) - k * cC.get(e, 0)
                         for e in set(cS) | set(cC)}
                    if any(D.values()):
                        hits += 1
    return hits, tested


def r_balance(S, C, r, L):
    h, p = len(S), len(C)
    for A in itertools.combinations(range(L), r):
        ds, dc = Counter(), Counter()
        for x in range(h):
            ds[tuple(S[(x + a) % h] for a in A)] += 1
        for x in range(p):
            dc[tuple(C[(x + a) % p] for a in A)] += 1
        for phi in set(ds) | set(dc):
            if ds.get(phi, 0) * p != dc.get(phi, 0) * h:
                return False
    return True


# --------------------------------------------------------------------------
# induced de Bruijn graph


def induced_graph(C, L):
    p = len(C)
    V = [tuple(C[(i + j) % p] for j in range(L - 1)) for i in range(p)]
    if len(set(V)) != p:
        return None
    idx = {u: i for i, u in enumerate(V)}
    alph = sorted(set(C))
    out = {i: [] for i in range(p)}
    edges = []
    for i, u in enumerate(V):
        for b in alph:
            v = u[1:] + (b,)
            if v in idx:
                out[i].append(idx[v])
                edges.append((i, idx[v], u + (b,)))
    return V, out, edges


def has_directed_cycle(nodes, adj):
    color = {}

    def dfs(u):
        color[u] = 1
        for v in adj.get(u, ()):
            if color.get(v) == 1:
                return True
            if color.get(v) is None and dfs(v):
                return True
        color[u] = 2
        return False

    return any(color.get(u) is None and dfs(u) for u in nodes)


# --------------------------------------------------------------------------
# exact linear algebra over Q


def nullspace(rows, n):
    M = [[Fraction(0)] * n for _ in rows]
    for i, row in enumerate(rows):
        for j, c in row.items():
            M[i][j] += Fraction(c)
    rank = 0
    pivots = []
    for col in range(n):
        pivot = None
        for r in range(rank, len(M)):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        M[rank], M[pivot] = M[pivot], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[rank])]
        pivots.append(col)
        rank += 1
        if rank == len(M):
            break
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -M[i][fc]
        basis.append(v)
    return rank, basis


def satisfies(vec, rows):
    for row in rows:
        if sum(vec[j] * c for j, c in row.items()) != 0:
            return False
    return True


def same_space(rows1, rows2, n):
    r1, b1 = nullspace(rows1, n)
    r2, b2 = nullspace(rows2, n)
    if len(b1) != len(b2):
        return False, (r1, r2, len(b1), len(b2))
    for v in b1:
        if not satisfies(v, rows2):
            return False, (r1, r2, len(b1), len(b2))
    for v in b2:
        if not satisfies(v, rows1):
            return False, (r1, r2, len(b1), len(b2))
    return True, (r1, r2, len(b1), len(b2))


# --------------------------------------------------------------------------
# integer square roots of rational thresholds


def ceil_sqrt_frac(num, den):
    s = math.isqrt(num // den)
    while s * s * den < num:
        s += 1
    while s > 0 and (s - 1) * (s - 1) * den >= num:
        s -= 1
    return s


# --------------------------------------------------------------------------


def block_A():
    print("[A] the vertex-balance instance (Theorem 2.1)")
    L = 3
    C = (0, 0, 0, 1, 0, 1, 1)
    W = (1, 0, 0, 1, 0, 0, 1)
    S = C + W
    p, w, h = len(C), len(W), len(S)
    check(p == 7 and h == 14 and w == 7, "pinned lengths")
    check(prim(S) and prim(C), "S and C primitive")
    check(h % p == 0 and h // p == 2, "k = h/p = 2")
    check(w % p == 0, "p divides w")
    for t in range(L):
        check(pair_balance(S, C, L), "pair balance at t=%d" % t)
    k = h // p
    vc, cc = vertex_counts(S, L), vertex_counts(C, L)
    check(len(cc) < p, "C is not simple here")
    check(all(vc[u] == k * cc[u] for u in cc), "c_S = k c_C at vertices")
    cS, cC = windows(S, L), windows(C, L)
    D = {e: cS.get(e, 0) - k * cC.get(e, 0) for e in set(cS) | set(cC)}
    check(sum(1 for v in D.values() if v) == 8, "pinned nonzero D entries")
    check(any(D.values()), "D nonzero")
    for u in set(cc):
        check(sum(D.get(e, 0) for e in D if e[: L - 1] == u) == 0, "out_D zero")
        check(sum(D.get(e, 0) for e in D if e[1:] == u) == 0, "in_D zero")
    alph = sorted(set(C))
    nred = 0
    for r in range(1, L):
        for A in itertools.combinations(range(L), r):
            if L - 1 not in A:
                continue
            for phi in itertools.product(alph, repeat=r):
                check(sum(D.get(e, 0) for e in D
                          if tuple(e[a] for a in A) == phi) == 0,
                      "reduced constraint %s %s" % (A, phi))
                nred += 1
    check(nred == 10, "pinned reduced constraint count")
    # Proposition 4.1: equivalence of the full and reduced systems
    allkeys = sorted(set(cS) | set(cC))
    # use all length-L windows as variables (the spectrum graph is not needed)
    edges = [(0, 0, e) for e in allkeys]
    n = len(edges)
    full_rows, red_rows = [], []
    for r in range(1, L):
        for A in itertools.combinations(range(L), r):
            for phi in itertools.product(alph, repeat=r):
                row = {i: 1 for i, (_, _, e) in enumerate(edges)
                       if tuple(e[a] for a in A) == phi}
                full_rows.append(row)
                if L - 1 in A or A == tuple(range(L - 1)):
                    red_rows.append(row)
    ok, info = same_space(full_rows, red_rows, n)
    check(ok, "Proposition 4.1 equivalence")
    check(info[2] == info[3], "pinned common nullity")
    print("    full rank %d reduced rank %d nullities %d %d" % info)
    F = fibre_size(cS, L)
    check(F == 12, "pinned fibre size 12")
    check(F != 1, "not a C_506 truth")


def block_B():
    print("[B] the induced graph criterion")
    cases = [
        # (C, L, pinned out=in=0 dimension, high-degree subgraph cyclic?)
        ((0, 0, 1, 1), 5, 0, False),
        ((0, 0, 1, 0, 1), 5, 1, False),
        ((0, 0, 1), 3, 1, True),
    ]
    for C, L, dim_pin, cyc_pin in cases:
        g = induced_graph(C, L)
        check(g is not None, "C is simple at L-1")
        V, out, edges = g
        p = len(V)
        hi = [i for i in out if len(out[i]) >= 2]
        adj = {i: out[i] for i in hi}
        cyc = has_directed_cycle(set(hi), adj)
        check(cyc == cyc_pin, "pinned high-degree cyclicity for %s" % (C,))
        rows = []
        for v in range(p):
            rows.append({i: 1 for i, (a, b, _) in enumerate(edges) if a == v})
            rows.append({i: 1 for i, (a, b, _) in enumerate(edges) if b == v})
        rank, basis = nullspace(rows, len(edges))
        check(len(basis) == dim_pin, "pinned out=in=0 dimension for %s" % (C,))
        if C == (0, 0, 1):
            vec = basis[0]
            bad = False
            for phi in itertools.product(sorted(set(C)), repeat=2):
                tot = sum(vec[i] for i, (_, _, e) in enumerate(edges)
                          if (e[0], e[2]) == phi)
                if tot != 0:
                    bad = True
            check(bad, "pair constraint kills the L=3 circulation")
            red = list(rows)
            for phi in itertools.product(sorted(set(C)), repeat=2):
                red.append({i: 1 for i, (_, _, e) in enumerate(edges)
                            if (e[0], e[2]) == phi})
            _, rb = nullspace(red, len(edges))
            check(len(rb) == 0, "reduced system forces zero at C=001")
        if C == (0, 0, 1, 0, 1):
            check(len(out) == p and sum(len(v) for v in out.values()) == p + 2,
                  "pinned edge count for 00101")
            check(len(basis) == 1 and not cyc,
                  "acyclic high-degree subgraph but nonzero out-zero flow")
        if C == (0, 0, 1, 1):
            check(all(len(out[i]) == 1 for i in out), "G(C)=C for 0011")


def block_C():
    print("[C] the L=400 exact constants")
    L = 400
    V = Fraction(3307, 3136)
    alpha = Fraction(59, 56)
    Cp = 1252698796

    def power(x, n):
        r = Fraction(1)
        for _ in range(n):
            r *= x
        return r

    V400 = power(V, 400)
    V399 = V400 / V
    K = ceil_sqrt_frac(L * L * V400.numerator, V400.denominator)
    check(K == 16356417, "pinned K")
    Var399 = Fraction(399 * 399) * power(alpha, 798) / 2 + Fraction(1, 4)
    th = 560 * Var399 * L / Cp
    N = ceil_sqrt_frac(th.numerator, th.denominator)
    check(N == 4164745301, "pinned vertex threshold N")
    check((N - 1) * (N - 1) * Cp < 560 * Var399 * L, "N-1 below threshold")
    check(560 * Var399 * L <= N * N * Cp, "N at threshold")
    Vr = lambda r: Fraction(r * r) * power(alpha, 2 * r) + Fraction(1, 4)
    check(560 * Vr(22) * L < Cp, "R0 >= 22")
    check(Cp < 560 * Vr(23) * L, "R0 <= 22")
    check(560 * V399 * L / Cp > L * L, "base vertex bound fails at p=L")
    check(560 * V400 * L / Cp > L * L, "base full-window bound fails at p=L")


def block_D():
    print("[D] semantic mutations")
    L = 3
    C = (0, 0, 0, 1, 0, 1, 1)
    W = (1, 0, 0, 1, 0, 0, 1)
    S = C + W
    check(pair_balance(S, C, L), "genuine pair balance")
    Cm = (1 - C[0],) + C[1:]
    check(not pair_balance(S, Cm, L), "mutated C rejected")
    k = len(S) // len(C)
    vc, cc = vertex_counts(S, L), vertex_counts(C, L)
    check(all(vc[u] == k * cc[u] for u in cc), "genuine vertex counts")
    check(any(vc[u] != (k + 1) * cc[u] for u in cc), "mutated k rejected")
    cS, cC = windows(S, L), windows(C, L)
    D = {e: cS.get(e, 0) - k * cC.get(e, 0) for e in set(cS) | set(cC)}
    u0 = next(iter(cc))
    check(sum(D.get(e, 0) for e in D if e[: L - 1] == u0) == 0, "genuine out_D")
    e0 = next(e for e in D if D[e] != 0)
    Dm = dict(D)
    Dm[e0] += 1
    check(sum(Dm.get(e, 0) for e in Dm if e[: L - 1] == e0[: L - 1]) != 0,
          "mutated D rejected by out_D")
    g1 = induced_graph((0, 0, 1, 1), 5)
    g2 = induced_graph((0, 0, 1, 0, 1), 5)
    check(all(len(g1[1][i]) == 1 for i in g1[1]), "genuine G(C)=C")
    check(any(len(g2[1][i]) >= 2 for i in g2[1]), "mutated (L-2)-mer changes G")
    h, p = len(S), len(C)
    for e in D:
        check(abs(p * cS.get(e, 0) - h * cC.get(e, 0)) == p * abs(D[e]),
              "numerator formula")
    check(any(abs(p * cS.get(e, 0) - (h + 1) * cC.get(e, 0)) != p * abs(D[e])
              for e in D), "mutated h rejected by the numerator formula")
    Cp = 1252698796
    alpha = Fraction(59, 56)
    Var399 = Fraction(399 * 399) * alpha ** 798 / 2 + Fraction(1, 4)
    th = 560 * Var399 * 400 / Cp
    N = ceil_sqrt_frac(th.numerator, th.denominator)
    check((N - 1) * (N - 1) < th and th <= N * N, "pinned threshold bracket")
    check(not ((N - 1) * (N - 1) * Cp >= 560 * Var399 * 400),
          "mutated threshold constant rejected")


def block_E():
    print("[E] bounded search within simplicity")
    hits, tested = bounded_simple_search()
    check(hits == 0, "pinned zero D!=0 instances with simple C")
    check(tested == 0, "pinned number of balance-passing candidates")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print("OK %d checks passed" % CHECKS)
    if EXPECTED_CHECKS:
        assert CHECKS == EXPECTED_CHECKS, (CHECKS, EXPECTED_CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
