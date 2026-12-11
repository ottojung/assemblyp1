#!/usr/bin/env python3
"""Independent finite exact checks for the audit of the B=L linear-time
decoder note (#506), docs/research/linear-time-full-read-decoder-506.md.

Companion to docs/research/linear-time-full-read-decoder-audit-506.md.
Standard library only.  Exact Fraction/integer arithmetic except where a
line is explicitly labelled numeric.

This script is written from scratch for the audit; it does not import the
audited note's verifier.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import exp, log, log2
import cmath
import random


# ---------------------------------------------------------------------------
# Channel
# ---------------------------------------------------------------------------

K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
     for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
     for a in range(4)]
MT = [[56 * M[a][b] for b in range(4)] for a in range(4)]  # integer, 59 / -1


def kmers(word, k):
    """Cyclic k-mer multiplicity of a circular word."""
    L = len(word)
    return Counter(tuple(word[(x + i) % L] for i in range(k))
                   for x in range(L))


def rotations(word):
    L = len(word)
    return {tuple(word[(x + i) % L] for i in range(L)) for x in range(L)}


def primitive(word):
    return len(rotations(word)) == len(word)


def canon(word):
    L = len(word)
    return min(tuple(word[(x + i) % L] for i in range(L)) for x in range(L))


def tensor_inverse(N, k):
    """Apply MT along each tensor axis of a length-k pattern table."""
    cur = dict(N)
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
# (A) Constants, sliding window, inverse channel, L <= 9, noisy simulation
# ---------------------------------------------------------------------------

def check_constants():
    alpha = Fraction(59, 56)
    V9 = 81 * alpha ** 18
    B1 = alpha ** 9
    CB = 8 * V9 + Fraction(8, 3) * B1
    assert 8 * CB <= 14000, float(8 * CB)
    # ln(2Q) + t ln2 <= 15.5 + 0.7 t + 8 ln L <= 8(t + ln L) for t >= 3
    # using ln2 < 0.7, ln3 < 1.1, ln18 + 9 ln4 < 0.7 + 2.2 + 12.6 = 15.5.
    assert Fraction(7, 10) + Fraction(22, 10) + Fraction(126, 10) == Fraction(155, 10)
    assert Fraction(155, 10) <= Fraction(73, 10) * 3
    # 14000 X + 1 <= 15000 X for X >= 6 (integer rounding of n)
    for X in range(6, 100):
        assert 14000 * X + 1 <= 15000 * X
    # query-count inclusion used by the note
    for L in range(2, 40):
        for k in range(1, 10):
            assert 4 ** k <= 9 * 4 ** 9 * L ** 8
    print(f"[ok] Bernstein constant: 8*C_B={float(8*CB):.2f} <= 14000 exact; "
          f"query/rounding chains exact")


def check_sliding_window():
    rng = random.Random(20261211)
    for L in range(2, 41):
        for k in range(1, min(9, L) + 1):
            w = [rng.randrange(4) for _ in range(L)]
            p4 = 4 ** (k - 1)
            code = 0
            for i in range(k):
                code = 4 * code + w[i % L]
            got = []
            for x in range(L):
                got.append(code)
                code = 4 * (code - w[x % L] * p4) + w[(x + k) % L]
            want = [sum(w[(x + i) % L] * 4 ** (k - 1 - i) for i in range(k))
                    for x in range(L)]
            assert got == want, (L, k)
    print("[ok] sliding-window recurrence reproduces every cyclic k-mer code, L=2..40, k<=9")


def check_inverse_channel():
    for k in (1, 2, 3, 4):
        allp = list(product(range(4), repeat=k))
        for c in allp:
            N = defaultdict(Fraction)
            for y in allp:
                p = Fraction(1)
                for i in range(k):
                    p *= K[c[i]][y[i]]
                N[y] += p
            inv = tensor_inverse(N, k)
            for y in allp:
                want = (56 ** k) if y == c else 0
                assert inv.get(y, 0) == want, (k, c, y)
    print("[ok] separable inverse channel MT^tensor K^tensor = 56^k I on all basis patterns, k=1..4")


def check_singleton_fibre():
    # Lemma 1.1 at h=L: the own-length L-spectrum multiset determines the
    # rotation class.  Exhaustive for every DNA word of length L <= 8.
    for L in range(2, 9):
        groups = defaultdict(set)
        for w in product(range(4), repeat=L):
            groups[frozenset(rotations(w))].add(w)
        for key, g in groups.items():
            assert g == key, (L, len(g), len(key))
    print("[ok] singleton own-length fibre: grouping all DNA words by L-mer multiset gives exactly the rotation class, L<=8")


def noisy_round_trip(L, seed):
    t = 3.0
    n = int(14000 * L * (t + log(L))) + 1
    rng = random.Random(seed)
    S = tuple((3 * x + 1) % 4 for x in range(L))
    assert primitive(S)
    counts = Counter()
    for _ in range(n):
        r = rng.randrange(L)
        read = []
        for i in range(L):
            clean = S[(i + r) % L]
            if rng.randrange(20) == 0:
                read.append(rng.choice([c for c in range(4) if c != clean]))
            else:
                read.append(clean)
        counts.update(kmers(read, L))
    inv = tensor_inverse(counts, L)
    den = n * 56 ** L
    rounded = {}
    for c in product(range(4), repeat=L):
        val = inv.get(c, 0)
        q, rr = divmod(val, den)
        if 2 * rr >= den:
            q += 1
        if q:
            rounded[c] = q
    recovered = {canon(c) for c in rounded}
    assert recovered == {canon(S)}, (L, recovered)
    return n


def check_noisy_end_to_end():
    for L in (2, 3, 4, 5):
        noisy_round_trip(L, 20261211 + L)
    print("[ok] noisy end-to-end: rounded inverse-channel L-mer counts recover [S] at n=14000L(t+lnL), L=2..5 (fixed seeds)")


# ---------------------------------------------------------------------------
# (B) Block family
# ---------------------------------------------------------------------------

def block_words(k):
    S = [0] * k + [1] + [0] * k + [2] + [0] * k + [3]
    S2 = [0] * k + [1] + [0] * k + [3] + [0] * k + [2]
    return tuple(S), tuple(S2)


def pair_counter(w):
    L = len(w)
    return Counter((d, w[x], w[(x + d) % L])
                   for d in range(L) for x in range(L))


def check_block_family():
    for k in range(1, 13):
        L = 3 * k + 3
        S, S2 = block_words(k)
        assert primitive(S) and primitive(S2)
        assert canon(S) != canon(S2)
        assert kmers(S, k) == kmers(S2, k)
        # exactly three A^k windows; every other k-mer multiplicity one
        spec = kmers(S, k)
        assert spec[(0,) * k] == 3, (k, spec[(0,) * k])
        assert all(m == 1 for c, m in spec.items() if c != (0,) * k)
    # the named k=9, L=30 instance
    S, S2 = block_words(9)
    assert len(S) == 30 and primitive(S) and primitive(S2)
    assert canon(S) != canon(S2)
    assert kmers(S, 9) == kmers(S2, 9)
    assert pair_counter(S) != pair_counter(S2)
    print("[ok] block family k=1..12: primitive, distinct rotation classes, equal cyclic k-mer spectra (k=9,L=30 pair data differ)")


# ---------------------------------------------------------------------------
# Eulerian realization checks (rigid examples)
# ---------------------------------------------------------------------------

def euler_classes(counts, k, cap=200000):
    adj = defaultdict(Counter)
    for e, m in counts.items():
        adj[e[:-1]][e[1:]] += m
    start = min(v for v in adj if sum(adj[v].values()) > 0)
    total = sum(counts.values())
    seen = set()
    nodes = [0]

    def dfs(v, seq, left):
        nodes[0] += 1
        if nodes[0] > cap:
            raise RuntimeError("euler enumeration cap exceeded")
        if left == 0:
            if v == start:
                w = tuple(e[0] for e in seq)
                seen.add(canon(w))
            return
        for to in list(adj[v]):
            if adj[v][to] == 0:
                continue
            adj[v][to] -= 1
            dfs(to, seq + [v + (to[-1],)], left - 1)
            adj[v][to] += 1

    dfs(start, [], total)
    return seen, nodes[0]


def check_euler_rigidity():
    # k=9 examples from the audited note's finite claims
    w10 = (0, 1, 2, 3, 0, 1, 2, 3, 0, 1)
    classes, nodes = euler_classes(kmers(w10, 9), 9)
    assert classes == {canon(w10)}, (len(classes), nodes)
    # A^(L-1) C is 9-mer rigid for L = 10..12 (the audited note claims 10..15)
    for L in range(10, 13):
        w = tuple([0] * (L - 1) + [1])
        classes, nodes = euler_classes(kmers(w, 9), 9)
        assert classes == {canon(w)}, (L, len(classes), nodes)
    print("[ok] Eulerian enumeration: k=9 examples L=10 and A^(L-1)C, L=10..12, are rigid")


# ---------------------------------------------------------------------------
# (C) Fixed-placement pair statistics
# ---------------------------------------------------------------------------

def qval(c, u):
    return sum(K[u][y] * M[c][y] ** 2 for y in range(4))


def read_law(S):
    """All (read, multiplicity) pairs of the one-read law, exact."""
    L = len(S)
    out = Counter()
    for r in range(L):
        clean = tuple(S[(r + i) % L] for i in range(L))
        for err in product(range(4), repeat=L):
            p = Fraction(1)
            for i in range(L):
                p *= K[clean[i]][err[i]]
            if p:
                out[err] += p / L
    return out


def check_pair_statistic():
    # exact second moment at d != 0: Var = q_au q_bv - 1[u=a]1[v=b]
    S = (0, 0, 0, 0, 0)  # all-A truth, L=5
    law = read_law(S)
    L = len(S)
    d = 1
    for a in range(4):
        for b in range(4):
            EX = Fraction(0)
            EX2 = Fraction(0)
            for Y, p in law.items():
                X = M[a][Y[0]] * M[b][Y[d]]
                EX += p * X
                EX2 += p * X * X
            Q = Fraction(sum(1 for x in range(L)
                             if S[x] == a and S[(x + d) % L] == b), L)
            assert EX == Q, (a, b, EX, Q)
            assert EX2 - EX * EX == qval(a, 0) * qval(b, 0) - (1 if a == 0 and b == 0 else 0)
    # d = 0: the same statistic is biased for Q_0
    a, b = 0, 2  # (A, C) at the all-A truth
    EX = Fraction(0)
    for Y, p in law.items():
        EX += p * M[a][Y[0]] * M[b][Y[0]]
    Q0 = Fraction(sum(1 for x in range(L) if S[x] == a and S[x] == b), L)
    assert Q0 == 0
    assert EX == Fraction(-57, 3136), EX  # biased: Q_0(A,C)/L = 0
    print("[ok] fixed-placement pair statistic: unbiased and exact variance for d!=0; d=0 is biased (E=-57/3136 vs Q_0/L=0)")


def check_pair_union_bound():
    alpha = 59 / 56
    for L in (2, 10, 10 ** 6):
        for t in (3, 5):
            n = 8 * alpha ** 4 * L ** 2 * (t + log2(32 * L))
            total = 16 * L * 2 * exp(-n / (8 * alpha ** 4 * L ** 2))
            assert total <= 2 ** (-t), (L, t, total)
    print("[ok] pair union bound: n=8 alpha^4 L^2 (t+log2(32L)) makes all 16L queries exact with failure <= 2^-t (numeric)")


def check_sharp_stderr():
    var = Fraction(1101753, 9834496)  # Var(M(A,Y_0) M(A,Y_d)), d != 0, all-A truth
    L = 10 ** 6
    # ln(10^6) < 14 because e^14 > 10^6 (numeric)
    assert exp(14) > L
    lower = Fraction(L * L) * var / (14000 * L * (3 + 14))  # upper bound on n
    upper = Fraction(L * L) * var / (14000 * L * 4)          # lower bound on n
    assert lower > Fraction(1, 4) and upper > Fraction(1, 4)
    print(f"[ok] sharp-count Q stderr^2 at L=10^6 lies in [{float(lower):.3f},{float(upper):.3f}] > 1/4 "
          f"(the shipped 2.001 is the upper end from n>=4*14000L, not the exact value)")


def check_fft_correlations():
    # numeric sanity check: the 16 cyclic cross-correlations of the four
    # indicator sequences are the inverse DFTs of conj(F_a) F_b.
    L = 8
    w = [0, 1, 2, 3, 0, 1, 2, 3]
    ind = [[1 if w[x] == a else 0 for x in range(L)] for a in range(4)]
    F = []
    for a in range(4):
        F.append([sum(ind[a][x] * cmath.exp(-2j * cmath.pi * k * x / L)
                      for x in range(L)) for k in range(L)])
    for a in range(4):
        for b in range(4):
            conv = [sum(F[a][k].conjugate() * F[b][k]
                        * cmath.exp(2j * cmath.pi * k * d / L) for k in range(L)) / L
                    for d in range(L)]
            direct = [sum(ind[a][x] * ind[b][(x + d) % L] for x in range(L))
                      for d in range(L)]
            assert max(abs(conv[d] - direct[d]) for d in range(L)) < 1e-9
    print("[ok] pair front end: inverse DFT of conj(F_a)F_b equals the 16 cyclic indicator correlations (numeric, L=8)")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    check_constants()
    check_sliding_window()
    check_inverse_channel()
    check_singleton_fibre()
    check_noisy_end_to_end()
    check_block_family()
    check_euler_rigidity()
    check_pair_statistic()
    check_pair_union_bound()
    check_sharp_stderr()
    check_fft_correlations()
    print("OK: all bd3audit checks passed")


if __name__ == "__main__":
    main()
