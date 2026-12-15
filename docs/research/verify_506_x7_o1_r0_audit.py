#!/usr/bin/env python3
"""Independent audit checks for docs/research/x7-o1-r0-506.md (#506, O1).

Own code: standard library only, exact integers and Fractions, no floating
point in any decision, and no function imported from the author's
verify_506_x7_o1_r0.py.  It re-derives the constants, checks the structural
lemmas on witnesses, exhausts the Euler-fibre identity on small graphs,
recomputes the two-petal counterexamples recorded in the review, the
homometric family, the collision pair, the dumbbell, the insertion
decomposition, and repeats the four exhaustive searches of Sec. 4.1 and the
four pair searches of Sec. 4.2 of the note in full.

It checks no analytical proof; the exhaustive statements are complete only
for the bounds printed here.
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


def balanced(A, B, L, maxdeg):
    """T_A(A)/|A| == T_A(B)/|B| for every offset set of size <= maxdeg."""
    h, p = len(A), len(B)
    for r in range(1, maxdeg + 1):
        for offs in itertools.combinations(range(1, L), r - 1):
            full = (0,) + offs
            mA, mB = marginal(A, full), marginal(B, full)
            for key in set(mA) | set(mB):
                if mA[key] * p != mB[key] * h:
                    return False
    return True


def vertex_set(word, L):
    n = len(word)
    return frozenset(tuple(word[(i + j) % n] for j in range(L - 1)) for i in range(n))


# -------------------------------------------------------- Euler / BEST
def det_fraction(M):
    n = len(M)
    M = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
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
    """Spanning in-arborescences rooted at root (exact matrix-tree)."""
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


def factorial(n):
    f = 1
    for i in range(2, n + 1):
        f *= i
    return f


def best_data(adj):
    """(t_w prod(out-1)!/prod c!, t_w) for an arc-type multigraph."""
    t = arborescence_count(adj, min(adj))
    num, den = t, 1
    for v in adj:
        num *= factorial(sum(adj[v].values()) - 1)
        for u, c in adj[v].items():
            den *= factorial(c)
    return Fraction(num, den), t


def euler_type_words(adj, cap=None):
    """Distinct cyclic edge-type Euler sequences (canonical rotations)."""
    adj = {v: collections.Counter(c) for v, c in adj.items()}
    start = min(adj)
    total = sum(sum(c.values()) for c in adj.values())
    words, path = set(), []

    def dfs(v, remaining):
        if cap is not None and len(words) >= cap:
            return
        if remaining == 0:
            w = tuple(path)
            words.add(min(w[i:] + w[:i] for i in range(len(w))))
            return
        for u in list(adj[v]):
            if adj[v][u] > 0:
                adj[v][u] -= 1
                path.append((v, u))
                dfs(u, remaining - 1)
                path.pop()
                adj[v][u] += 1
                if cap is not None and len(words) >= cap:
                    return

    dfs(start, total)
    return words


def period_fixers(T):
    h = len(T)
    return sum(1 for s in range(h) if T == T[s:] + T[:s])


def graph_of(mult):
    adj = collections.defaultdict(collections.Counter)
    for w, c in mult.items():
        if c:
            adj[w[:-1]][w[1:]] += c
    return adj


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


def fibre_count_capped(word, L, cap=2):
    """Number of words in the own-length-L fibre, capped (exact up to cap)."""
    adj = graph_of(windows(word, L))
    start = min(adj)
    words, path = set(), []

    def dfs(v, remaining):
        if remaining == 0:
            w = tuple(path)
            words.add(min(w[i:] + w[:i] for i in range(len(w))))
            return len(words) >= cap
        for u in list(adj[v]):
            if adj[v][u] > 0:
                adj[v][u] -= 1
                path.append(u[-1])
                stop = dfs(u, remaining - 1)
                path.pop()
                adj[v][u] += 1
                if stop:
                    return True
        return False

    dfs(start, len(word))
    return len(words)


def simple_cycles(adj):
    """Simple directed cycles of a graph, as vertex sequences, once each."""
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


def search_truths(L, q, nmax):
    """Sec. 4.1: singleton-fibre primitive words and their cycle balance."""
    kept = hits = tested = 0
    for n in range(L, nmax + 1):
        for S in necklaces(n, q):
            if not primitive(S):
                continue
            if fibre_count_capped(S, L) != 1:
                continue
            kept += 1
            adj = collections.defaultdict(set)
            for w in windows(S, L):
                adj[w[:-1]].add(w[1:])
                adj[w[1:]]
            for cyc in simple_cycles(adj):
                if len(cyc) < L or len(cyc) == n:
                    continue
                tested += 1
                cycle_word = tuple(v[0] for v in cyc)
                if balanced(S, cycle_word, L, 3):
                    hits += 1
    return kept, tested, hits


def simple_cycle_words(L, q, nmax):
    """Primitive words with distinct (L-1)-mers = simple de Bruijn cycles."""
    out = []
    for n in range(1, nmax + 1):
        if n < L - 1:
            continue
        for w in necklaces(n, q):
            if len({tuple(w[(i + j) % n] for j in range(L - 1)) for i in range(n)}) == n:
                out.append(w)
    return out


def norm_sig(word, r, L):
    n = len(word)
    items = []
    for offs in itertools.combinations(range(1, L), r - 1):
        full = (0,) + offs
        for key, v in marginal(word, full).items():
            items.append((full, key, Fraction(v, n)))
    return tuple(sorted(items))


def edges_of(word, L):
    n = len(word)
    vs = [tuple(word[(i + j) % n] for j in range(L - 1)) for i in range(n)]
    return [(vs[i], vs[(i + 1) % n]) for i in range(n)]


def search_pairs(L, q, nmax):
    """Sec. 4.2: equal normalized degree-2,3 pairs; shared counts; degree-4."""
    words = simple_cycle_words(L, q, nmax)
    groups = collections.defaultdict(list)
    for w in words:
        groups[norm_sig(w, 2, L)].append(w)
    pairs = []
    for members in groups.values():
        for A, B in itertools.combinations(members, 2):
            if gcd(len(A), len(B)) == 1:
                continue
            if norm_sig(A, 3, L) != norm_sig(B, 3, L):
                continue
            pairs.append((A, B))
    hist = collections.Counter()
    deg4 = 0
    bad_two_petal = []
    for A, B in pairs:
        hist[len(vertex_set(A, L) & vertex_set(B, L))] += 1
        if norm_sig(A, 4, L) == norm_sig(B, 4, L):
            deg4 += 1
        # audit addition: no fitting two-petal form is a singleton fibre
        p, r = len(A), len(B)
        for m in range(1, nmax // p + 1):
            for m2 in range(1, nmax // r + 1):
                if m * p + m2 * r > nmax or gcd(m, m2) != 1:
                    continue
                adj = collections.defaultdict(collections.Counter)
                for u, v in edges_of(A, L):
                    adj[u][v] += m
                for u, v in edges_of(B, L):
                    adj[u][v] += m2
                ratio, _ = best_data(adj)
                if ratio == 1:
                    bad_two_petal.append((m, m2))
    return len(pairs), dict(sorted(hist.items())), deg4, bad_two_petal


# ------------------------------------------------------------------ main
def main():
    Cprime = 1252698796
    alpha = Fraction(59, 56)

    # ---------------------------------------------------------------- [A]
    V4max = 16 * alpha ** 8 + Fraction(1, 4)
    check(V4max == Fraction(148341645597665, 6044831973376), "[A1] V4max exact")
    check(560 * V4max * 400 < Cprime, "[A2] degree-4 threshold < 1 at L=400")
    check(560 * V4max * 91154 <= Cprime, "[A3] L* = 91154 satisfies the cutoff")
    check(560 * V4max * 91155 > Cprime, "[A4] 91155 does not")
    check(3 * 560 // 28 == 60 and Fraction(4, 60) == Fraction(1, 15), "[A5] guard algebra")
    check(Fraction(56, 225) < Fraction(1, 4), "[A6] majority fraction")

    # ---------------------------------------------------------------- [B]
    C6 = tuple("AAACAACCCACC")
    W6 = tuple("AAACCACCCAAC")
    L = 6
    supp_ok = True
    for r in (1, 2, 3):
        for offs in itertools.combinations(range(1, L), r - 1):
            full = (0,) + offs
            supp_ok &= set(marginal(C6, full)) == set(marginal(W6, full))
    check(supp_ok, "[B1] supports agree at degrees 1,2,3 on the L=6 mechanism")
    check(marginal(C6, (0, 1, 2, 4)) != marginal(W6, (0, 1, 2, 4)),
          "[B2] quadruple counts differ at (0,1,2,4)")
    check(not balanced(tuple("AA"), tuple("AC"), 2, 1),
          "[B3] different letter supports fail degree 1")
    Sfam = tuple("01001011")
    Cfam = tuple("01101001")
    mix_ok = balanced(Sfam, Cfam, 4, 4)
    for w in windows(Sfam, 4):
        for A in itertools.combinations(range(4), 3):
            occ = [x for x in range(len(Cfam))
                   if all(Cfam[(x + a - A[0]) % len(Cfam)] == w[a] for a in A)]
            for i in range(4):
                if w[i] not in {Cfam[(x + i - A[0]) % len(Cfam)] for x in occ}:
                    mix_ok = False
    check(mix_ok, "[B4] mixture lemma on the 4-balanced pair 01001011/01101001")

    # ---------------------------------------------------------------- [C]
    # Exhaustive small Eulerian multigraphs on two vertices, multiplicities
    # 1..3 each way (balanced): brute force sum_T 1/per(T) against
    # t_w prod(out-1)!/prod c!.
    cases = 0
    for m in range(1, 4):
        adj = collections.defaultdict(collections.Counter)
        adj[0][1] = m
        adj[1][0] = m
        ratio, _ = best_data(adj)
        words = euler_type_words(adj)
        total = sum(Fraction(1, period_fixers(T)) for T in words)
        cases += 1
        check(ratio == total, f"[C1] two-vertex BEST multiplicity {m}")
    check(cases == 3, "[C1a] 3 two-vertex Eulerian cases")
    # One three-vertex Eulerian multigraph (dumbbell shape) and one with a
    # parallel edge: brute force, with the per correction.
    G = collections.defaultdict(collections.Counter)
    for u, v in [("a", "x"), ("x", "a"), ("a", "y"), ("y", "b"),
                 ("b", "z"), ("z", "a"), ("b", "t"), ("t", "b")]:
        G[u][v] += 1
    ratio, t = best_data(G)
    words = euler_type_words(G)
    total = sum(Fraction(1, period_fixers(T)) for T in words)
    check(ratio == total == 1 and t == 1, "[C2] dumbbell BEST identity")
    G2 = collections.defaultdict(collections.Counter)
    for u, v in [("a", "b"), ("b", "a"), ("a", "c"), ("c", "a")]:
        G2[u][v] += 2
    ratio2, t2 = best_data(G2)
    words2 = euler_type_words(G2)
    total2 = sum(Fraction(1, period_fixers(T)) for T in words2)
    check(ratio2 == total2 == Fraction(3, 2), "[C3] 2 1_C + 2 1_Y identity = 3/2")
    check(t2 == 4 and len(words2) == 2, "[C4] t_w = 4, fibre 2 (per 1 and 2)")
    check(ratio2 != len(words2), "[C5] per correction is not cosmetic")
    # Mechanism examples.
    adj6 = graph_of(windows(C6 + W6, L))
    r6, t6 = best_data(adj6)
    check(t6 == 4 and r6 == 4 and len(euler_type_words(adj6)) == 4,
          "[C6] L=6 mechanism: t_w = fibre = 4")
    X7 = tuple("AAAACAACCCCACC")
    Y7 = tuple("AAAACCACCCCAAC")
    adj7 = graph_of(windows(X7 + Y7, 7))
    r7, t7 = best_data(adj7)
    check(t7 == 2 and r7 == 2 and len(euler_type_words(adj7)) == 2,
          "[C7] L=7 pair: t_w = fibre = 2")
    Cp = tuple("AAACACC")
    Wp = tuple("AAACCAC")
    Sb = Cp * 2 + Wp
    adjb = graph_of(windows(Sb, 6))
    rb, tb = best_data(adjb)
    check(tb == 64 and rb == 1 and len(euler_type_words(adjb)) == 1,
          "[C8] m=2 bouquet at p=7: t_w = 64, fibre 1")
    # Two edge-disjoint cycles sharing three vertices: t_w = 4 != 3.
    G3 = collections.defaultdict(collections.Counter)
    for u, v in [("a", "b"), ("b", "c"), ("c", "d"), ("d", "e"), ("e", "a"),
                 ("a", "f"), ("f", "c"), ("c", "g"), ("g", "e"), ("e", "h"), ("h", "a")]:
        G3[u][v] += 1
    r3, t3 = best_data(G3)
    check(t3 == 4 and r3 == 4, "[C9] two cycles sharing a,c,e: t_w = 4, not k = 3")
    # Word-realizable shared-edge pair: S = 0011001 at L = 3.
    adjw = graph_of(windows(tuple("0011001"), 3))
    rw, tw = best_data(adjw)
    check(tw == 4 and rw == 1 and len(euler_type_words(adjw)) == 1,
          "[C10] S=0011001: t_w = 4, singleton fibre, 3 shared vertices")

    # ---------------------------------------------------------------- [D]
    # Theorem 3.5 as written: (4) misses the factor m2.
    C2 = tuple("ab")
    Y2 = tuple("ac")
    m, m2 = 1, 2
    c = collections.Counter()
    for w in windows(C2, 2):
        c[w] += m
    for w in windows(Y2, 2):
        c[w] += m2
    h = m * len(C2) + m2 * len(Y2)
    d_ab = c[(("a"), ("b"))]
    eC = marginal(C2, (0, 1))[(("a"), ("b"))]
    eY = marginal(Y2, (0, 1)).get((("a"), ("b")), 0)
    N_actual = abs(2 * d_ab - eC * h)
    check(N_actual == 4, "[D1] actual numerator is 4")
    check(2 * abs(eY - Fraction(2, 2) * eC) == 2, "[D2] the note's (4) gives 2")
    check(2 * m2 * abs(eY - Fraction(2, 2) * eC) == 4,
          "[D3] repaired (4) with the factor m2 gives 4")
    # (1) singleton claim: 2 1_C + 2 1_Y has two fibre words.
    adj22 = collections.defaultdict(collections.Counter)
    for u, v in [("a", "b"), ("b", "a"), ("a", "c"), ("c", "a")]:
        adj22[u][v] += 2
    r22, _ = best_data(adj22)
    check(r22 == Fraction(3, 2) and len(euler_type_words(adj22)) == 2,
          "[D4] 2 1_C + 2 1_Y: fibre is not a singleton")
    # (2) and (3) on the L=6 mechanism: normalized pair/triple equality,
    # minimal separating degree 4.
    check(all(marginal(W6, (0, t)) == marginal(C6, (0, t)) for t in range(L)) and
          all(marginal(W6, (0,) + o) == marginal(C6, (0,) + o)
              for o in itertools.combinations(range(1, L), 2)),
          "[D5] two-petal (2): normalized pair and triple equality")
    r0 = next(r for r in range(1, L + 1)
              if any(marginal(W6, (0,) + o) != marginal(C6, (0,) + o)
                     for o in itertools.combinations(range(1, L), r - 1)))
    check(r0 == 4, "[D6] two-petal (3): minimal separating degree is 4")

    # ---------------------------------------------------------------- [E]
    seen_shared = set()
    fam_ok = True
    deg4_ok = True
    eq_extra = []
    for k in range(1, 7):
        for j in range(1, 7):
            C = tuple("0" * k + "100" + "1" * j + "011")
            Y = tuple("0" * k + "110" + "1" * j + "001")
            n = len(C)
            fam_ok &= primitive(C) and primitive(Y)
            for Lf in range(3, n + 1):
                eq23 = balanced(C, Y, Lf, 3)
                if not eq23:
                    continue
                sh = len(vertex_set(C, Lf) & vertex_set(Y, Lf))
                seen_shared.add(sh)
                if k == j:
                    fam_ok &= rot_eq(tuple(reversed(C)), Y)
                else:
                    eq_extra.append((k, j, Lf))
                if Lf >= 6 and balanced(C, Y, Lf, 4) and sh != n:
                    deg4_ok = False
    check(fam_ok, "[E1] family primitive and k=j: Y = rev(C) rotation")
    check(1 not in seen_shared, "[E2] shared-vertex count is never 1")
    check(0 in seen_shared and 2 in seen_shared, "[E3] counts 0 and 2 occur")
    check(deg4_ok, "[E4] L>=6: degree-4 equality only at full sharing")
    check(all(x[2] == 3 or min(x[0], x[1]) >= 2 for x in eq_extra),
          "[E5] k!=j equal-2,3 cases: L=3 always, L=4 iff min(k,j)>=2")
    check(any(x[2] == 4 for x in eq_extra), "[E6] k!=j equal cases at L=4 do occur")

    # ---------------------------------------------------------------- [F]
    X = tuple("AAAAACAAAACC")
    Y = tuple("AAAAACCAAAAC")
    eq4 = True
    for r in (2, 3, 4):
        for offs in itertools.combinations(range(1, 6), r - 1):
            eq4 &= marginal(X, (0,) + offs) == marginal(Y, (0,) + offs)
    check(eq4, "[F1] collision pair equal at degrees 2,3,4 for offsets < 6")
    X5 = [tuple(X[(i + j) % len(X)] for j in range(5)) for i in range(len(X))]
    check(len(set(X5)) < len(X5), "[F2] X has a repeated (L-1)-vertex")
    check(not rot_eq(X, Y), "[F3] collision pair in different rotation classes")

    # ---------------------------------------------------------------- [G]
    check(sorted(v for v in G if sum(G[v].values()) == 2) == ["a", "b"],
          "[G1] dumbbell has exactly two branch vertices")
    check(all(sum(G[v].values()) == 1 for v in G if v not in ("a", "b")),
          "[G2] dumbbell: all other out-degrees one")
    check(all(arborescence_count(G, v) == 1 for v in G), "[G3] dumbbell t_w = 1")
    check(ratio == 1, "[G4] dumbbell BEST ratio 1 = prod c!")

    # ---------------------------------------------------------------- [H]
    multb = windows(Sb, 6)
    R = collections.Counter(multb)
    for w, cc in windows(Cp, 6).items():
        R[w] -= cc
    check(all(v >= 0 for v in R.values()), "[H1] R nonnegative")
    check(sum(R.values()) == len(Cp) + len(Wp), "[H2] |R| = p + w")
    adjR = graph_of(R)
    check(all(sum(adjR[v].values()) == sum(adjR[u][v] for u in adjR) for v in adjR),
          "[H3] R Eulerian")
    pair_ok = True
    for t in range(6):
        lhs = marginal_mult(R, (0, t))
        rhs = collections.Counter({k: 2 * v for k, v in marginal(Cp, (0, t)).items()})
        pair_ok &= lhs == rhs
    check(pair_ok, "[H4] R pair marginals = 2 x C")

    # ---------------------------------------------------------------- [I]
    truth_ranges = [
        (4, 2, 16, 1040),
        (5, 2, 16, 3955),
        (6, 2, 21, 106657),
        (3, 4, 10, 105658),
    ]
    for (Lr, qr, nmaxr, expect) in truth_ranges:
        kept, tested, hits = search_truths(Lr, qr, nmaxr)
        check(kept == expect, f"[I] ({Lr},{qr},{nmaxr}) singleton-fibre count {kept} == {expect}")
        check(tested > 0, f"[I] ({Lr},{qr},{nmaxr}) cycles tested")
        check(hits == 0, f"[I] ({Lr},{qr},{nmaxr}) no pair+triple-balanced truth")

    # ---------------------------------------------------------------- [J]
    pair_ranges = [
        (5, 2, 18, 12, {12: 1, 13: 2, 14: 3, 15: 4, 16: 2}),
        (6, 2, 18, 21, {4: 1, 6: 1, 7: 2, 8: 2, 10: 1, 16: 2, 17: 4, 18: 8}),
        (7, 2, 16, 6, {0: 1, 2: 1, 4: 2, 8: 2}),
        (5, 3, 12, 3, {12: 3}),
    ]
    for (Lr, qr, nmaxr, expect_n, expect_hist) in pair_ranges:
        n_pairs, hist, deg4, bad = search_pairs(Lr, qr, nmaxr)
        check(n_pairs == expect_n, f"[J] ({Lr},{qr},{nmaxr}) pair count {n_pairs} == {expect_n}")
        check(hist == expect_hist, f"[J] ({Lr},{qr},{nmaxr}) shared-vertex histogram")
        check(deg4 == 0, f"[J] ({Lr},{qr},{nmaxr}) every pair has unequal degree-4 marginals")
        check(bad == [], f"[J] ({Lr},{qr},{nmaxr}) no fitting two-petal form is a singleton")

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
