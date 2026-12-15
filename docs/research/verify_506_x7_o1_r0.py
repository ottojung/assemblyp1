#!/usr/bin/env python3
"""Finite checks for docs/research/x7-o1-r0-506.md (#506, milestone 2, leaf O1).

Standard library only.  Exact integers and Fractions; no floating point in
any decision.  It checks the constants and cutoff of Sec. 2.2, the
support-equality lemma (Lemma 3.1, Corollary 3.2), the Euler-fibre identity
(Theorem 3.4) on explicit graphs, the dumbbell example of Sec. 4.4, the
homometric family of Sec. 4.3, the collision pair, small exhaustive
instances of the searches of Sec. 4, and the insertion decomposition
(Lemma 3.3).  It checks no analytical proof, and the exhaustive statements
are complete only for the bounds printed here.
"""

import collections
import itertools
from fractions import Fraction
from math import gcd

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)


# ------------------------------------------------------------------ words
def windows(word, L):
    n = len(word)
    return collections.Counter(tuple(word[(i + j) % n] for j in range(L)) for i in range(n))


def marginal(word, offs):
    n = len(word)
    c = collections.Counter()
    for x in range(n):
        c[tuple(word[(x + o) % n] for o in offs)] += 1
    return c


def marginal_mult(mult, offs):
    """Offset projection of a window multiset (an Euler word's marginal)."""
    c = collections.Counter()
    for w, cnt in mult.items():
        if cnt:
            c[tuple(w[o] for o in offs)] += cnt
    return c


def primitive(word):
    n = len(word)
    return not any(n % d == 0 and word == word[:d] * (n // d) for d in range(1, n))


def rot_eq(a, b):
    n = len(a)
    return len(b) == n and any(a[i:] + a[:i] == b for i in range(n))


def balanced(S, C, L, maxdeg):
    h, p = len(S), len(C)
    for r in range(1, maxdeg + 1):
        for offs in itertools.combinations(range(1, L), r - 1):
            full = (0,) + offs
            mS, mC = marginal(S, full), marginal(C, full)
            for key in set(mS) | set(mC):
                if mS[key] * p != mC[key] * h:
                    return False
    return True


def fibre_words(word, L, cap=4):
    """Distinct cyclic words with the same own-length-L spectrum (capped)."""
    mult = windows(word, L)
    adj = collections.defaultdict(collections.Counter)
    for w, c in mult.items():
        adj[w[:-1]][w[1:]] += c
    start = min(adj)
    words = set()
    total = sum(mult.values())
    path = []

    def dfs(v, remaining):
        if len(words) >= cap:
            return
        if remaining == 0:
            w = tuple(path)
            words.add(min(w[i:] + w[:i] for i in range(len(w))))
            return
        for u in list(adj[v]):
            if adj[v][u] > 0:
                adj[v][u] -= 1
                path.append(u[-1])
                dfs(u, remaining - 1)
                path.pop()
                adj[v][u] += 1
                if len(words) >= cap:
                    return

    dfs(start, total)
    return words


def euler_type_words(adj, cap=4):
    """Distinct cyclic Euler words of an arc-type multigraph (capped)."""
    adj = {v: collections.Counter(c) for v, c in adj.items()}
    start = min(adj)
    total = sum(sum(c.values()) for c in adj.values())
    words = set()
    path = []

    def dfs(v, remaining):
        if len(words) >= cap:
            return
        if remaining == 0:
            w = tuple(path)
            words.add(min(w[i:] + w[:i] for i in range(len(w))))
            return
        for u in list(adj[v]):
            if adj[v][u] > 0:
                adj[v][u] -= 1
                path.append(u)
                dfs(u, remaining - 1)
                path.pop()
                adj[v][u] += 1
                if len(words) >= cap:
                    return

    dfs(start, total)
    return words


# --------------------------------------------------------- linear algebra
def det_fraction(M):
    n = len(M)
    M = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        det *= M[i][i]
        inv = 1 / M[i][i]
        for r in range(i + 1, n):
            if M[r][i] != 0:
                f = M[r][i] * inv
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
    return det


def arborescence_count(adj, root):
    """Number of spanning in-arborescences rooted at root (matrix-tree)."""
    verts = sorted(adj)
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    Lap = [[Fraction(0)] * n for _ in range(n)]
    for v in verts:
        for u, c in adj[v].items():
            Lap[idx[v]][idx[v]] += c
            Lap[idx[v]][idx[u]] -= c
    keep = [i for i in range(n) if verts[i] != root]
    M = [[Lap[i][j] for j in keep] for i in keep]
    if not M:
        return 1
    d = det_fraction(M)
    assert d.denominator == 1
    return int(d)


def graph_of(mult):
    adj = collections.defaultdict(collections.Counter)
    for w, c in mult.items():
        if c:
            adj[w[:-1]][w[1:]] += c
    return adj


def factorial(n):
    f = 1
    for i in range(2, n + 1):
        f *= i
    return f


def best_fibre(adj, root=None):
    """BEST-type fibre count t_w prod (out-1)! / prod c! for an arc multigraph."""
    if root is None:
        root = min(adj)
    t = arborescence_count(adj, root)
    num = t
    den = 1
    for v in adj:
        num *= factorial(sum(adj[v].values()) - 1)
        for u, c in adj[v].items():
            den *= factorial(c)
    return Fraction(num, den), t


# ---------------------------------------------------------------- search
def necklaces(n, q):
    a = [0] * (n + 1)

    def rec(t, p):
        if t > n:
            if n % p == 0:
                yield tuple(a[1:n + 1])
        else:
            a[t] = a[t - p]
            yield from rec(t + 1, p)
            for j in range(a[t - p] + 1, q):
                a[t] = j
                yield from rec(t + 1, t)

    yield from rec(1, 1)


def sig(word, L, r):
    n = len(word)
    d = {}
    for offs in itertools.combinations(range(1, L), r - 1):
        full = (0,) + offs
        c = collections.Counter()
        for x in range(n):
            c[tuple(word[(x + o) % n] for o in full)] += 1
        d[full] = tuple(sorted((k, Fraction(v, n)) for k, v in c.items()))
    return tuple(sorted(d.items()))


def vertex_set(word, L):
    return frozenset(w[:-1] for w in windows(word, L))


def simple(word, L):
    ws = windows(word, L)
    return len(ws) == len(word) and len(set(w[:-1] for w in ws)) == len(word)


def simple_cycles_word(word, L):
    adj = collections.defaultdict(set)
    for w in windows(word, L):
        adj[w[:-1]].add(w[1:])
        adj[w[1:]]
    verts = sorted(adj)
    idx = {v: i for i, v in enumerate(verts)}
    out = {v: sorted(adj[v]) for v in verts}
    cycles = []

    def dfs(s, v, path, visited):
        for u in out[v]:
            if u == s:
                cycles.append(tuple(e[0] for e in path + [(v, s)]))
            elif idx[u] > idx[s] and u not in visited:
                visited.add(u)
                path.append((v, u))
                dfs(s, u, path, visited)
                path.pop()
                visited.remove(u)

    for s in verts:
        dfs(s, s, [], {s})
    return cycles


def main():
    Cprime = 1252698796
    alpha = Fraction(59, 56)

    # ---------------------------------------------------------------- [A]
    V4max = 16 * alpha ** 8 + Fraction(1, 4)
    V3max = 9 * alpha ** 6 + Fraction(1, 4)
    check(V4max == Fraction(148341645597665, 6044831973376), "[A1] V4max exact")
    Lstar = Cprime // (560 * V4max)
    check(Lstar == 91154, "[A2] exact cutoff L*")
    check(560 * V4max * Lstar <= Cprime, "[A2a] L* satisfies the threshold")
    check(560 * V4max * (Lstar + 1) > Cprime, "[A2b] L*+1 fails")
    check(560 * V4max * 400 < Cprime, "[A3] degree-4 threshold < 1 at L=400")
    check(560 * V3max * 400 < Cprime, "[A4] degree-3 threshold < 1 at L=400")
    check(3 * 560 // 28 == 60 and Fraction(4, 60) == Fraction(1, 15), "[A5] guard algebra")
    check(Fraction(56, 225) < Fraction(1, 4), "[A6] majority fraction")

    # ---------------------------------------------------------------- [B]
    C6 = tuple("AAACAACCCACC")
    W6 = tuple("AAACCACCCAAC")
    L = 6
    supp_ok = True
    offset_sets = [(0,)] + [(0, t) for t in range(1, L)] + \
                  [(0,) + o for o in itertools.combinations(range(1, L), 2)]
    for full in offset_sets:
        supp_ok &= set(marginal(C6, full)) == set(marginal(W6, full))
    check(supp_ok, "[B1] 1,2,3-supports agree on the L=6 mechanism")
    check(marginal(C6, (0, 1, 2, 4)) != marginal(W6, (0, 1, 2, 4)),
          "[B2] quadruple counts differ at (0,1,2,4)")
    check(not balanced(tuple("AA"), tuple("AC"), 2, 1), "[B3] different letter supports fail degree 1")
    # Lemma 5.2 (mixture) on a 4-balanced pair: every window of S, triple A, i.
    Sfam = tuple("01001011")
    Cfam = tuple("01101001")
    Lfam = 4
    mix_ok = balanced(Sfam, Cfam, Lfam, 4)
    for w in windows(Sfam, Lfam):
        for A in itertools.combinations(range(Lfam), 3):
            occ = [q for q in range(len(Cfam))
                   if all(Cfam[(q + a - A[0]) % len(Cfam)] == w[a] for a in A)]
            if not occ:
                mix_ok = False
                continue
            for i in range(Lfam):
                if w[i] not in {Cfam[(q + i - A[0]) % len(Cfam)] for q in occ}:
                    mix_ok = False
    check(mix_ok, "[B4] mixture lemma on the 4-balanced family pair")

    # ---------------------------------------------------------------- [C]
    S = C6 + W6
    adj = graph_of(windows(S, L))
    val, t = best_fibre(adj)
    shared = len(vertex_set(C6, L) & vertex_set(W6, L))
    check(shared == 4, "[C1] L=6 mechanism shared vertices = 4")
    check(t == shared, "[C1b] t_w = shared vertices on the two-cycle mechanism")
    check(val == shared, "[C1c] BEST identity gives the shared count")
    check(len(fibre_words(S, L, cap=6)) == 4, "[C1d] fibre search gives 4")
    # Theorem 3.5(2) on the mechanism: W is normalized-equal to C at 2,3.
    norm_ok = all(marginal(W6, (0, t)) == marginal(C6, (0, t)) for t in range(L))
    norm_ok &= all(marginal(W6, (0,) + o) == marginal(C6, (0,) + o)
                   for o in itertools.combinations(range(1, L), 2))
    check(norm_ok, "[C4] Theorem 3.5(2) normalized equality on the mechanism")

    X7 = tuple("AAAACAACCCCACC")
    Y7 = tuple("AAAACCACCCCAAC")
    L7 = 7
    adj7 = graph_of(windows(X7 + Y7, L7))
    val7, t7 = best_fibre(adj7)
    sh7 = len(vertex_set(X7, L7) & vertex_set(Y7, L7))
    check(sh7 == 2, "[C2] L=7 pair shared vertices = 2")
    check(t7 == sh7 and val7 == sh7, "[C2b] BEST identity = shared count = fibre")
    check(len(fibre_words(X7 + Y7, L7, cap=4)) == 2, "[C2c] fibre search gives 2")

    Cp = tuple("AAACACC")
    Wp = tuple("AAACCAC")
    Lb = 6
    Sb = Cp * 2 + Wp
    adjb = graph_of(windows(Sb, Lb))
    valb, tb = best_fibre(adjb)
    check(tb == 64, "[C3] t_w = 2^(p-1) = 64 for the m=2 bouquet")
    check(valb == 1, "[C3b] BEST identity gives fibre 1")
    check(len(fibre_words(Sb, Lb, cap=3)) == 1, "[C3c] fibre search gives 1")
    check(primitive(Sb), "[C3d] S primitive")

    # The per-correction is needed: 2 1_C + 2 1_Y on two 2-cycles.
    G2 = collections.defaultdict(collections.Counter)
    for u, v in [("a", "b"), ("b", "a"), ("a", "c"), ("c", "a")]:
        G2[u][v] += 2
    val2, t2 = best_fibre(G2)
    check(val2 == Fraction(3, 2), "[C5] naive quotient is 3/2 for 2 1_C + 2 1_Y")
    check(t2 == 4, "[C5b] t_w = 4 there")
    check(len(euler_type_words(G2, cap=10)) == 2, "[C5c] fibre is 2 words")

    # ---------------------------------------------------------------- [D]
    G = collections.defaultdict(collections.Counter)
    for u, v in [("a", "x"), ("x", "a"), ("a", "y"), ("y", "b"),
                 ("b", "z"), ("z", "a"), ("b", "t"), ("t", "b")]:
        G[u][v] += 1
    branch = [v for v in G if sum(G[v].values()) == 2]
    check(sorted(branch) == ["a", "b"], "[D1] two branch vertices")
    check(all(sum(G[v].values()) == 1 for v in G if v not in ("a", "b")), "[D2] all others out 1")
    t_d = arborescence_count(G, "a")
    check(t_d == 1, "[D3] t_w = 1")
    val_d, _ = best_fibre(G)
    check(val_d == 1, "[D4] fibre = 1 from the identity")
    check(len(euler_type_words(G, cap=3)) == 1, "[D5] Euler search gives one word")

    # ---------------------------------------------------------------- [E]
    seen_shared = set()
    fam_ok = True
    prim_ok = True
    deg4_ok = True
    for k in range(1, 7):
        for j in range(1, 7):
            C = tuple("0" * k + "100" + "1" * j + "011")
            Y = tuple("0" * k + "110" + "1" * j + "001")
            n = len(C)
            prim_ok &= primitive(C) and primitive(Y)
            for Lf in range(3, n + 1):
                if not balanced(C, Y, Lf, 3):
                    continue
                sh = len(vertex_set(C, Lf) & vertex_set(Y, Lf))
                seen_shared.add(sh)
                if k == j and not rot_eq(tuple(reversed(C)), Y):
                    fam_ok = False
                if Lf >= 6 and sh < n and balanced(C, Y, Lf, 4):
                    deg4_ok = False
    check(prim_ok, "[E0] family words primitive")
    check(fam_ok, "[E1] k=j: Y is a rotation of reverse(C)")
    check(1 not in seen_shared, "[E2] shared-vertex count is never 1")
    check(0 in seen_shared and 2 in seen_shared, "[E3] counts 0 and 2 do occur")
    check(deg4_ok, "[E4] L>=6: degree-4 equality only when all vertices are shared")

    # ---------------------------------------------------------------- [F]
    X = tuple("AAAAACAAAACC")
    Y = tuple("AAAAACCAAAAC")
    eq4 = True
    for r in (2, 3, 4):
        for offs in itertools.combinations(range(1, 6), r - 1):
            eq4 &= marginal(X, (0,) + offs) == marginal(Y, (0,) + offs)
    check(eq4, "[F1] collision pair equal at degrees 2,3,4 for offsets < 6")
    X5 = [tuple(X[(i + j) % len(X)] for j in range(5)) for i in range(len(X))]
    check(len(set(X5)) < len(X5), "[F2] X has a repeated (L-1)-vertex at L=6")
    check(not rot_eq(X, Y), "[F3] collision pair in different rotation classes")

    # ---------------------------------------------------------------- [G]
    Lg, qg, nmax = 4, 2, 10
    words = [w for n in range(Lg, nmax + 1) for w in necklaces(n, qg)
             if primitive(w) and simple(w, Lg)]
    hist = collections.Counter()
    groups = collections.defaultdict(list)
    for w in words:
        groups[sig(w, Lg, 2)].append(w)
    for members in groups.values():
        for i in range(len(members)):
            for j in range(i + 1, len(members)):
                A, B = members[i], members[j]
                if gcd(len(A), len(B)) == 1:
                    continue
                if sig(A, Lg, 3) != sig(B, Lg, 3):
                    continue
                hist[len(vertex_set(A, Lg) & vertex_set(B, Lg))] += 1
    check(1 not in hist, "[G1] no shared-one pair at L=4 q=2 n<=10")
    check(sum(hist.values()) == 0, "[G2] no 2,3-equal pair at all at L=4 q=2 n<=10")
    hits = 0
    for n in range(Lg, nmax + 1):
        for Sg in necklaces(n, qg):
            if not primitive(Sg) or len(fibre_words(Sg, Lg, cap=2)) != 1:
                continue
            for cyc in simple_cycles_word(Sg, Lg):
                if len(cyc) < Lg or len(cyc) == n:
                    continue
                cycle_word = tuple(v[0] for v in cyc)
                if balanced(Sg, cycle_word, Lg, 3):
                    hits += 1
    check(hits == 0, "[G3] no triple-balanced truth at L=4 q=2 n<=10")

    # ---------------------------------------------------------------- [H]
    multb = windows(Sb, Lb)
    R = collections.Counter(multb)
    for w, c in windows(Cp, Lb).items():
        R[w] -= 1
    check(all(v >= 0 for v in R.values()), "[H1] R nonnegative")
    check(sum(R.values()) == len(Cp) + len(Wp), "[H2] |R| = p + w")
    adjR = graph_of(R)
    euler = all(sum(adjR[v].values()) == sum(adjR[u][v] for u in adjR) for v in adjR)
    check(euler, "[H3] R Eulerian")
    pair_ok = all(marginal_mult(R, (0, t)) ==
                  collections.Counter({k: 2 * v for k, v in marginal(Cp, (0, t)).items()})
                  for t in range(Lb))
    check(pair_ok, "[H4] R pair marginals = 2 x C")

    # ------------------------------------------------------------- summary
    print()
    if FAILS:
        print("FAILED", len(FAILS), "of", CHECKS, "checks")
        for f in FAILS:
            print("  FAIL:", f)
        raise SystemExit(1)
    print("OK", CHECKS, "checks passed")


if __name__ == "__main__":
    main()
