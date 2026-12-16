#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-fibre-506.md
(#506, milestone 2, leaf O1).

Written for the audit from the definitions of the note and of its imports.
No code is shared with the packet verifier verify_506_x10_o1_fibre.py or
with the auxiliary Go searcher verify_506_x10_o1_fibre_search.go; every
count below is recomputed here.

Sections
--------
[A] binary necklace counts N(m,m2) for 1 <= m,m2 <= 6 by explicit
    rotation-class enumeration of all binary strings with m ones (no
    Burnside formula): N = 1 exactly when min(m,m2) = 1 and N >= 2 when
    m,m2 >= 2 (the two facts Theorem 2.1 uses).
[B] exact fibre sizes from an Euler-tour enumeration written for this
    audit: the L = 2 bouquet, the L = 2 vertex-disjoint pair, the L = 4
    pair and the L = 6 mechanism at the multiplicities quoted in the note
    (Remark 2.2, Sec. 2.3, Remark 2.3), and the explicit two-word
    construction (P Q)^m R T / P T R Q (P Q)^(m-1) of Theorem 2.1 on
    every edge-disjoint pair sharing k >= 2 vertices of B(2,3) and
    B(2,4), m = 1..3: both words are closed trails with window multiset
    m 1_C + 1_Y and they are distinct cyclic words.
[C] the Euler-fibre quotient Q = t_w prod(out-1)! / prod c! of Sec. 2.3,
    with t_w recomputed by exact rational Gaussian elimination on a
    Laplacian cofactor: Q = m+1 and Q = (m+1)(m^2+1) for m = 1..4, and
    F = Q.
[E] complete de Bruijn universes B(2,k), k = 1..5: simple-cycle counts,
    equal normalized degree-2,3 pair counts (gcd > 1), the shared-vertex
    histogram at k = 4, minimum shared vertices 4 at k = 5, and no equal
    pair sharing exactly one vertex.
[F] partial B(2,6) universe, simple cycles of length <= 24: 163225
    cycles, 386 equal-2,3 pairs, none sharing exactly one vertex.

All data are exact integers; no floating point enters any decision.
"""

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = 0
FAILS = []


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(label)


# ------------------------------------------------------- circular words
def windows(word, L):
    n = len(word)
    return Counter(tuple(word[(i + j) % n] for j in range(L)) for i in range(n))


def vertices(word, L):
    return set(windows(word, L - 1))


def canonical(word):
    n = len(word)
    if n == 0:
        return word
    return min(word[i:] + word[:i] for i in range(n))


def edge_disjoint(A, B, L):
    return not (set(windows(A, L)) & set(windows(B, L)))


def shared(A, B, L):
    return len(vertices(A, L) & vertices(B, L))


# ------------------------------------------------------------- fibres
def fibre_words(cnt):
    """All fibre words of a window multiset, as canonical letter tuples."""
    start = min({e[:-1] for e in cnt} | {e[1:] for e in cnt})
    by_start = defaultdict(list)
    for e in cnt:
        by_start[e[:-1]].append(e)
    rem = dict(cnt)
    total = sum(cnt.values())
    out = set()
    path = []

    def walk(u):
        if len(path) == total:
            if u == start:
                out.add(canonical(tuple(e[0] for e in path)))
            return
        for e in by_start.get(u, ()):
            if rem.get(e, 0) > 0:
                rem[e] -= 1
                path.append(e)
                walk(e[1:])
                path.pop()
                rem[e] += 1

    walk(start)
    return out


def scaled(cnt, f):
    return Counter({k: f * v for k, v in cnt.items()})


# ------------------------------------------------------ arborescence
def determinant(M):
    """Exact determinant over the rationals (Gaussian elimination)."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        inv = Fraction(1) / A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] * inv
                for c in range(col, n):
                    A[r][c] -= f * A[col][c]
    return det


def euler_quotient(cnt):
    """(t_w prod(out-1)! / prod c!, t_w), t_w by the matrix-tree theorem."""
    vs = sorted({e[:-1] for e in cnt} | {e[1:] for e in cnt})
    ix = {v: i for i, v in enumerate(vs)}
    nv = len(vs)
    outdeg = Counter()
    lap = [[0] * nv for _ in range(nv)]
    for e, c in cnt.items():
        u, v = ix[e[:-1]], ix[e[1:]]
        outdeg[e[:-1]] += c
        lap[v][v] += c
        if u != v:
            lap[v][u] -= c
    keep = list(range(1, nv))
    tw = determinant([[lap[i][j] for j in keep] for i in keep])
    num = tw
    for v in vs:
        num *= math.factorial(outdeg[v] - 1)
    den = 1
    for c in cnt.values():
        den *= math.factorial(c)
    return Fraction(num, den), tw


# -------------------------------------------------------- de Bruijn
def debruijn_cycles(k, maxlen=None):
    """Simple cycles of B(2,k) as (vertex mask, word bits, length), each
    once, from its minimum vertex.  Lengths 1..maxlen (all <= 2^k)."""
    nv = 1 << k
    succ = []
    for v in range(nv):
        a = (v << 1) & (nv - 1)
        succ.append((a, a | 1))
    out = []

    def walk(s, v, mask, bits, n):
        for nxt in succ[v]:
            if nxt == s:
                out.append((mask, bits | ((v & 1) << (n - 1)), n))
            elif nxt > s and not ((mask >> nxt) & 1):
                if maxlen is None or n + 1 <= maxlen:
                    walk(s, nxt, mask | (1 << nxt),
                         bits | ((v & 1) << (n - 1)), n + 1)

    for s in range(nv):
        walk(s, s, 1 << s, 0, 1)
    return out


def rot(word, t, n):
    """Rotate so that bit i of the result is bit i+t of the input."""
    t %= n
    if t == 0:
        return word
    return ((word >> t) | (word << (n - t))) & ((1 << n) - 1)


def sig2(bits, n, L):
    mask = (1 << n) - 1
    items = []
    for t in range(1, L):
        r = rot(bits, t, n)
        for a in (0, 1):
            x = bits if a else (~bits & mask)
            for b in (0, 1):
                y = r if b else (~r & mask)
                c = (x & y).bit_count()
                if c:
                    g = math.gcd(c, n)
                    items.append((t, a, b, c // g, n // g))
    return tuple(items)


def sig3(bits, n, L):
    mask = (1 << n) - 1
    items = []
    for s in range(1, L):
        rs = rot(bits, s, n)
        for t in range(s + 1, L):
            rt = rot(bits, t, n)
            for a in (0, 1):
                x = bits if a else (~bits & mask)
                for b in (0, 1):
                    y = rs if b else (~rs & mask)
                    for c in (0, 1):
                        z = rt if c else (~rt & mask)
                        cc = (x & y & z).bit_count()
                        if cc:
                            g = math.gcd(cc, n)
                            items.append((s, t, a, b, c, cc // g, n // g))
    return tuple(items)


def pair_scan(cycles, L):
    """Equal normalized degree-2,3 pairs with gcd > 1, and the shared-vertex
    histogram over them; the pairs with gcd = 1 are counted separately."""
    groups = defaultdict(list)
    for mask, bits, n in cycles:
        groups[sig2(bits, n, L)].append((mask, bits, n))
    pairs = []
    hist = Counter()
    gcd_one = 0
    for g in groups.values():
        if len(g) < 2:
            continue
        s3 = [sig3(bits, n, L) for (_, bits, n) in g]
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if s3[i] == s3[j]:
                    (m1, _, n1), (m2, _, n2) = g[i], g[j]
                    if math.gcd(n1, n2) == 1:
                        gcd_one += 1
                        continue
                    pairs.append((g[i], g[j]))
                    hist[(m1 & m2).bit_count()] += 1
    return pairs, dict(sorted(hist.items())), gcd_one


# ------------------------------------------------------------- [A]
def sec_A():
    def necklaces(m, m2):
        n = m + m2
        seen = set()
        for pos in itertools.combinations(range(n), m):
            w = [0] * n
            for p in pos:
                w[p] = 1
            w = tuple(w)
            seen.add(min(w[i:] + w[:i] for i in range(n)))
        return len(seen)

    for m in range(1, 7):
        for m2 in range(1, 7):
            N = necklaces(m, m2)
            if min(m, m2) == 1:
                check(N == 1, f"[A] N({m},{m2}) = 1 at min = 1 ({N})")
            else:
                check(N >= 2, f"[A] N({m},{m2}) >= 2 ({N})")


# ------------------------------------------------------------- [B]
def arcs_between(word, u, v):
    """Windows of `word` along the arc from vertex u to vertex v."""
    n, k = len(word), len(u)
    start = next(i for i in range(n)
                 if tuple(word[(i + j) % n] for j in range(k)) == u)
    out = []
    i = start
    while True:
        out.append(tuple(word[(i + j) % n] for j in range(k + 1)))
        i = (i + 1) % n
        if tuple(word[(i + j) % n] for j in range(k)) == v:
            return out


def sec_B():
    L, C, Y = 2, (0, 1), (0, 2)
    check(shared(C, Y, L) == 1, "[B] bouquet shares one vertex")
    for m, m2, f in [(1, 1, 1), (2, 1, 1), (1, 2, 1), (2, 2, 2), (3, 3, 4)]:
        cnt = scaled(windows(C, L), m) + scaled(windows(Y, L), m2)
        check(len(fibre_words(cnt)) == f, f"[B] bouquet F({m},{m2}) = {f}")

    L, C, Y = 2, (0, 1), (2, 3)
    check(shared(C, Y, L) == 0, "[B] L = 2 pair is vertex-disjoint")
    check(len(fibre_words(windows(C, L) + windows(Y, L))) == 0,
          "[B] vertex-disjoint F(1,1) = 0")

    L, A, B = 4, (0, 0, 1), (0, 0, 0, 1, 1)
    check(shared(A, B, L) == 2, "[B] L = 4 pair shares two vertices")
    check(edge_disjoint(A, B, L), "[B] L = 4 pair is edge-disjoint")
    for m, m2, f in [(1, 1, 2), (2, 1, 3), (1, 2, 3), (3, 1, 4), (1, 3, 4),
                     (2, 2, 10)]:
        cnt = scaled(windows(A, L), m) + scaled(windows(B, L), m2)
        check(len(fibre_words(cnt)) == f, f"[B] L = 4 pair F({m},{m2}) = {f}")

    L, Cm, Wm = 6, tuple("AAACAACCCACC"), tuple("AAACCACCCAAC")
    check(shared(Cm, Wm, L) == 4, "[B] mechanism shares four vertices")
    check(edge_disjoint(Cm, Wm, L), "[B] mechanism is edge-disjoint")
    for m, m2, f in [(1, 1, 4), (2, 1, 15), (1, 2, 15), (2, 2, 164)]:
        cnt = scaled(windows(Cm, L), m) + scaled(windows(Wm, L), m2)
        check(len(fibre_words(cnt)) == f, f"[B] mechanism F({m},{m2}) = {f}")

    # Theorem 2.1 construction on every edge-disjoint k >= 2 pair of
    # B(2,3) (L = 4) and B(2,4) (L = 5), m = 1..3.
    for k in (3, 4):
        L = k + 1
        cycles = [tuple((bits >> i) & 1 for i in range(n))
                  for _, bits, n in debruijn_cycles(k)]
        tested = 0
        for A, B in itertools.combinations(cycles, 2):
            if not edge_disjoint(A, B, L) or shared(A, B, L) < 2:
                continue
            common = sorted(vertices(A, L) & vertices(B, L))
            u, v = common[0], common[1]
            P, Q = arcs_between(A, u, v), arcs_between(A, v, u)
            R, T = arcs_between(B, u, v), arcs_between(B, v, u)
            check(bool(P and Q and R and T), f"[B] k={k} arcs nonempty")
            for m in (1, 2, 3):
                cnt = scaled(windows(A, L), m) + windows(B, L)
                e1 = (P + Q) * m + R + T
                e2 = P + T + R + Q + (P + Q) * (m - 1)
                w1 = tuple(e[0] for e in e1)
                w2 = tuple(e[0] for e in e2)
                ok1 = Counter(e1) == cnt and windows(w1, L) == cnt
                ok2 = Counter(e2) == cnt and windows(w2, L) == cnt
                check(ok1 and ok2,
                      f"[B] k={k} m={m}: both circuits are Euler circuits of m 1_C + 1_Y")
                check(canonical(w1) != canonical(w2),
                      f"[B] k={k} m={m}: the two circuits give distinct words")
                tested += 1
        check(tested > 0, f"[B] k={k}: at least one pair tested")


# ------------------------------------------------------------- [C]
def sec_C():
    for A, B, L, formula in [
            ((0, 0, 1), (0, 0, 0, 1, 1), 4, lambda m: m + 1),
            (tuple("AAACAACCCACC"), tuple("AAACCACCCAAC"), 6,
             lambda m: (m + 1) * (m * m + 1))]:
        for m in range(1, 5):
            cnt = scaled(windows(A, L), m) + windows(B, L)
            Q, tw = euler_quotient(cnt)
            check(Q == formula(m),
                  f"[C] L={L} m={m}: Q = {Q} == {formula(m)}")
            F = len(fibre_words(cnt))
            check(F == Q, f"[C] L={L} m={m}: F = {F} == Q = {Q}")


# ------------------------------------------------------------- [E]
def sec_E():
    expected = {1: (3, 0), 2: (6, 0), 3: (19, 0), 4: (179, 12),
                5: (30176, 29384)}
    for k in range(1, 6):
        L = k + 1
        cycles = debruijn_cycles(k)
        pairs, hist, gcd_one = pair_scan(cycles, L)
        check(1 not in hist,
              f"[E] B(2,{k}) (L = {L}): no shared-one equal-2,3 pair")
        check((len(cycles), len(pairs)) == expected[k],
              f"[E] B(2,{k}): (cycles, equal-2,3 pairs) = "
              f"{(len(cycles), len(pairs))} == {expected[k]}")
        if k == 4:
            check(hist == {12: 1, 13: 2, 14: 3, 15: 4, 16: 2},
                  f"[E] B(2,4) shared-vertex histogram {hist}")
            all_shared_one = sum(
                1 for x, y in itertools.combinations(cycles, 2)
                if (x[0] & y[0]).bit_count() == 1)
            check(all_shared_one > 0,
                  f"[E] B(2,4): shared-one pairs exist ({all_shared_one}), "
                  "so the exclusion is not vacuous")
        if k == 5:
            check(min(hist) == 4,
                  f"[E] B(2,5): minimum shared vertices is 4 ({min(hist)})")


# ------------------------------------------------------------- [F]
CAP_LEN = 24
CAP_CYCLES = 163225
CAP_PAIRS = 386


def sec_F():
    k = 6
    cycles = debruijn_cycles(k, maxlen=CAP_LEN)
    pairs, hist, gcd_one = pair_scan(cycles, k + 1)
    check(1 not in hist,
          f"[F] partial B(2,6) (lengths <= {CAP_LEN}): no shared-one pair")
    check(len(cycles) == CAP_CYCLES,
          f"[F] partial B(2,6): {CAP_CYCLES} cycles ({len(cycles)})")
    check(len(pairs) == CAP_PAIRS,
          f"[F] partial B(2,6): {CAP_PAIRS} equal-2,3 pairs ({len(pairs)})")


def main():
    sec_A()
    sec_B()
    sec_C()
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
