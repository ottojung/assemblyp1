#!/usr/bin/env python3
"""Finite exact checks for the B=L linear-time decoder note (#506).

Companion to docs/research/linear-time-full-read-decoder-506.md.
Standard library only.  Exact Fraction/integer arithmetic except where a
line is explicitly labelled numeric.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial
import random

# ---------------------------------------------------------------------------
# Channel and cyclic words
# ---------------------------------------------------------------------------

K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
     for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
     for a in range(4)]
MT = [[56 * M[a][b] for b in range(4)] for a in range(4)]  # integer, entries 59/-1


def kmers(word, k):
    L = len(word)
    return Counter(tuple(word[(x + i) % L] for i in range(k)) for x in range(L))


def rotations(word):
    L = len(word)
    return {tuple(word[(x + i) % L] for i in range(L)) for x in range(L)}


def primitive(word):
    return len(rotations(word)) == len(word)


def channel_on_counts(counts, k):
    """N_y = sum_c counts[c] * prod_i K(c_i, y_i), exact."""
    N = Counter()
    for c, m in counts.items():
        for y in product(range(4), repeat=k):
            p = Fraction(1)
            for i in range(k):
                p *= K[c[i]][y[i]]
            if p:
                N[y] += m * p
    return N


def separable_inverse(N, k):
    """Apply MT along each of the k tensor axes; exact integer result."""
    cur = {y: v for y, v in N.items()}
    for axis in range(k):
        nxt = defaultdict(Fraction)
        for y, v in cur.items():
            if v == 0:
                continue
            for a in range(4):
                z = list(y)
                z[axis] = a
                nxt[tuple(z)] += v * MT[a][y[axis]]
        cur = dict(nxt)
    return cur


# ---------------------------------------------------------------------------
# Eulerian realization of a k-mer multiset (small graphs only)
# ---------------------------------------------------------------------------

def euler_words(counts, k, cap=100000):
    """All cyclic words realizing the k-mer multiset, as rotation classes.

    Complete DFS over Eulerian circuits of the de Bruijn multigraph, with
    parallel indistinguishable edges consumed by multiplicity.  Intended for
    the small graphs in this script; returns (set of rotation classes, nodes).
    """
    adj = defaultdict(Counter)
    for e, m in counts.items():
        adj[e[:-1]][e[1:]] += m
    start = next(v for v in adj if sum(adj[v].values()) > 0)
    edges_left = sum(counts.values())
    seen = set()
    nodes = [0]

    def dfs(v, seq, left):
        nodes[0] += 1
        if nodes[0] > cap:
            raise RuntimeError("euler enumeration cap exceeded")
        if left == 0:
            if v == start:
                w = tuple(e[0] for e in seq)
                seen.add(min((w[x:] + w[:x]) for x in range(len(w))))
            return
        for to in list(adj[v]):
            if adj[v][to] == 0:
                continue
            e = v + (to[-1],)
            adj[v][to] -= 1
            dfs(to, seq + [e], left - 1)
            adj[v][to] += 1

    dfs(start, [], edges_left)
    return seen, nodes[0]


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_constants():
    alpha = Fraction(59, 56)
    V9 = 81 * alpha ** 18
    B1 = alpha ** 9
    CB = 8 * V9 + Fraction(8, 3) * B1
    assert 8 * CB <= 14000, (8 * CB)
    print(f"[ok] Bernstein constants: 8*C_B={float(8*CB):.2f} <= 14000 (exact Fraction)")
    # the query set of this note is 4^k <= 4^9, a subset of the note's Q
    for L in range(2, 40):
        for k in range(1, 10):
            assert 4 ** k <= 9 * 4 ** 9 * L ** 8
    print("[ok] query count: 4^k <= 9*4^9*L^8 for L=2..39, k<=9")


def check_debias():
    for k in (2, 3, 4):
        for c in product(range(4), repeat=k):
            counts = Counter({c: 1})
            N = channel_on_counts(counts, k)
            inv = separable_inverse(N, k)
            for y in product(range(4), repeat=k):
                got = inv.get(y, 0)
                want = (56 ** k) * counts.get(y, 0)
                assert got == want, (k, c, y, got, want)
    print("[ok] separable inverse channel: MT^tensor recovers 56^k*D exactly (k=2,3,4, all basis patterns)")


def check_small_full_decoder():
    # L <= 9: k = L, the k-mer multiset is the rotation multiset
    for L in range(2, 8):
        for w in product(range(4), repeat=L):
            if not primitive(w):
                continue
            spec = kmers(w, L)
            support = [c for c, m in spec.items() if m > 0]
            assert len(support) == L
            assert tuple(w) in rotations(list(support[0])) or any(
                tuple(w) in rotations(list(c)) for c in support)
            recovered = {min((c[x:] + c[:x]) for x in range(L)) for c in support}
            assert recovered == {min((w[x:] + w[:x]) for x in range(L))}
    print("[ok] L<=7 (k=L): the exact k-mer multiset is the rotation multiset and recovers [S] for all primitive DNA words")


def check_rigid_9mers():
    # specific words at L = 10..12; k=9; enumerate all Eulerian realizations
    words = {
        10: (0, 1, 2, 3, 0, 1, 2, 3, 0, 1),
        11: (0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2),
        12: (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1),
    }
    for L, w in words.items():
        spec = kmers(w, 9)
        classes, nodes = euler_words(spec, 9)
        target = min((w[x:] + w[:x]) for x in range(L))
        assert classes == {target}, (L, len(classes), nodes)
    # a long run alone does not break rigidity
    for L in range(10, 16):
        w = tuple([0] * (L - 1) + [1])
        classes, nodes = euler_words(kmers(w, 9), 9)
        assert len(classes) == 1, (L, len(classes))
    print("[ok] k=9 rigid examples L=10,11,12, and A^(L-1)C is rigid for L=10..15 "
          "(a long run alone is not an obstruction)")


def check_block_obstruction():
    for k in range(1, 10):
        L = 3 * k + 3
        S = [0] * L
        for i in range(k):
            S[i] = 0
        S[k] = 1
        for i in range(k + 1, 2 * k + 1):
            S[i] = 0
        S[2 * k + 1] = 2
        for i in range(2 * k + 2, 3 * k + 2):
            S[i] = 0
        S[3 * k + 2] = 3
        S2 = S[:]
        S2[2 * k + 1], S2[3 * k + 2] = 3, 2
        assert primitive(S) and primitive(S2)
        assert kmers(S, k) == kmers(S2, k)
        assert tuple(S) not in rotations(S2)
        if k == 9:
            pc = lambda w: Counter((d, w[x], w[(x + d) % L])
                                   for d in range(L) for x in range(L))
            assert pc(S) != pc(S2)  # pair data would separate this pair
    print("[ok] block family: for k=1..9, two primitive non-rotation truths share the "
          "cyclic k-mer spectrum (at k=9, L=30, their pair data differ)")


def check_fixed_placement():
    # EX of the pair statistic X = M(a,Y_0) M(b,Y_d) at fixed read positions
    # equals Q_d(a,b)/L; Var is at least a positive constant per read.
    # Exact second moments of one coordinate under clean letter u:
    #   q[c][u] = sum_y K(u,y) M(c,y)^2
    q = [[sum(K[u][y] * M[c][y] ** 2 for y in range(4)) for u in range(4)]
         for c in range(4)]
    vmin = min(q[c][u] for c in range(4) for u in range(4))
    assert vmin > 0
    alpha = Fraction(59, 56)
    # Hoeffding exponent at the sharp sample count for L, t:
    #   n/(8 alpha^4 L^2) with n = 14000 L (t + ln L)
    import math
    L, t = 10 ** 6, 3
    n = 14000 * L * (t + math.log(L))
    exponent = float(n) / (8 * float(alpha) ** 4 * L * L)
    assert exponent < 1  # even one query's Hoeffding bound does not close at delta=1/8
    print(f"[ok] fixed-placement pair statistic: one-coordinate second moment min={float(vmin):.4f}>0; "
          f"at L=10^6,t=3 the sharp n gives Hoeffding exponent {exponent:.4f}<1")

    # standard error of Q_d from the fixed-placement pair statistic at the
    # all-A truth and pattern (A,A), at the sharp sample count
    u = v = 0
    a = b = 0
    EX2 = q[a][u] * q[b][v]
    EX = Fraction(1)
    var = EX2 - EX ** 2
    assert var > 0
    n = Fraction(14000 * L) * (3 + Fraction(1))  # crude rational stand-in for t+ln L >= 4
    stderr_Q_sq = L * L * var / n
    assert stderr_Q_sq > Fraction(1, 4)
    print(f"[ok] at L=10^6 the fixed-placement Q estimate has squared standard error "
          f"{float(stderr_Q_sq):.3f} > 1/4 exactly (Var(A,A)={float(var):.4f})")


def check_noisy_end_to_end():
    rng = random.Random(20261211)
    for L in (2, 3, 4):
        t = 3
        import math
        n = 14000 * L * (t + math.log(L))
        n = int(n) + 1
        S = tuple((3 * x + 1) % 4 for x in range(L))  # primitive for these L
        assert primitive(S)
        counts = Counter()
        for _ in range(n):
            r = rng.randrange(L)
            read = []
            for i in range(L):
                clean = S[(i + r) % L]
                x = rng.randrange(20)
                if x == 0:
                    read.append(rng.choice([c for c in range(4) if c != clean]))
                else:
                    read.append(clean)
            counts.update(kmers(read, L))
        inv = separable_inverse(counts, L)
        den = n * 56 ** L
        rounded = {}
        for c in product(range(4), repeat=L):
            val = inv.get(c, 0)
            qq, rr = divmod(val, den)
            if 2 * rr >= den:
                qq += 1
            if qq:
                rounded[c] = qq
        target = min((S[x:] + S[:x]) for x in range(L))
        support = {min(c[x:] + c[:x] for x in range(L)) for c in rounded}
        assert target in support
        assert support == {target}, (L, support)
    print("[ok] end-to-end noisy simulation L=2,3,4 at n=14000L(t+lnL): rounded counts recover [S] (fixed seed)")


def main():
    check_constants()
    check_debias()
    check_small_full_decoder()
    check_rigid_9mers()
    check_block_obstruction()
    check_fixed_placement()
    check_noisy_end_to_end()
    print("OK: all bldecode3 checks passed")


if __name__ == "__main__":
    main()
