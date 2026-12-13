#!/usr/bin/env python3
"""Exact finite checks for the R2 trie obstruction note (r2-trie-506.md).

Standard library only; exact integers, exact combinatorics and exact
fractions.Fraction probabilities; no floating point in any decision; no
randomness.  The universal statements (the exact lower bound
V >= sum_{p<=D1} p_S(p), the C_506 membership of de Bruijn truths, and the
R2 membership arithmetic) are argued in the note; this script checks their
finite instances and the exact arithmetic at L = 400.

Run: python3 docs/research/verify_506_r2_trie.py
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction

CHECKS = 0


def check(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


def de_bruijn_binary(n: int) -> list[int]:
    """FKM de Bruijn sequence of order n over {0,1}, length 2^n."""
    a = [0] * (2 * n + 1)
    seq: list[int] = []

    def db(t: int, p: int) -> None:
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return seq


def period(s: list[int]) -> int:
    h = len(s)
    for d in range(1, h + 1):
        if h % d == 0 and all(s[i] == s[i % d] for i in range(h)):
            return d
    return h


def factor_set(s: list[int], k: int) -> set[tuple[int, ...]]:
    h = len(s)
    return {tuple(s[(i + j) % h] for j in range(k)) for i in range(h)}


def factor_multiset(s: list[int], k: int) -> tuple[tuple[int, ...], ...]:
    h = len(s)
    return tuple(sorted(tuple(s[(i + j) % h] for j in range(k)) for i in range(h)))


def rotations(s: list[int]) -> set[tuple[int, ...]]:
    h = len(s)
    return {tuple(s[(r + i) % h] for i in range(h)) for r in range(h)}


def ceil_log2_ratio(num: int, den: int) -> int:
    """Least m >= 0 with 2^m >= num/den (num, den positive integers)."""
    m = 0
    while (1 << m) * den < num:
        m += 1
    return m


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def params(L: int) -> tuple[int, int, int]:
    """tau, D1, D3 as integers by their definitions (tau is a rational)."""
    # tau = 8L/25 - 1; D1 = floor((tau-1)/2); D3 = D1 - 2.
    # (tau-1)/2 = 4L/25 - 1, so D1 = floor(4L/25) - 1.
    tau_num = 8 * L - 25  # tau = tau_num / 25
    D1 = (4 * L) // 25 - 1
    check(D1 == (tau_num // 25 - 1) // 2, f"D1 formula L={L}")
    return tau_num // 25 if tau_num % 25 == 0 else tau_num, D1, D1 - 2


def m_of_L(L: int) -> int:
    return ceil_log2_ratio(6 * L, 5) + ceil_div(L, 100)


# ---------------------------------------------------------------- [A]
# De Bruijn basics: length, all m-mers once, primitive.
SEQS: dict[int, list[int]] = {}
for m in range(1, 14):
    s = de_bruijn_binary(m)
    SEQS[m] = s
    check(len(s) == 2 ** m, f"de Bruijn length m={m}")
    check(len(factor_set(s, m)) == 2 ** m, f"de Bruijn m-mers m={m}")
    check(period(s) == 2 ** m, f"de Bruijn primitive m={m}")

# ---------------------------------------------------------------- [B]
# Factor complexity p(k) = min(2^k, 2^m) for k <= L.
for m in (1, 2, 3, 4, 5):
    s = SEQS[m]
    h = 2 ** m
    for L in range(m + 1, min(h, 9) + 1):
        for k in range(0, L + 1):
            check(len(factor_set(s, k)) == min(2 ** k, h),
                  f"p(k) m={m} L={L} k={k}")

# ---------------------------------------------------------------- [C]
# Singleton own-length L-spectrum fibre, exhaustively, on small instances:
# among all binary circular words of length h with the same L-spectrum,
# exactly the h rotations of the de Bruijn truth occur.
for (m, L) in ((3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6)):
    s = SEQS[m]
    h = 2 ** m
    spec = factor_multiset(s, L)
    rots = rotations(s)
    matches = 0
    for w in itertools.product((0, 1), repeat=h):
        if factor_multiset(list(w), L) == spec:
            matches += 1
            check(tuple(w) in rots, f"fibre non-rotation m={m} L={L} w={w}")
    check(matches == h, f"fibre count m={m} L={L}")

# ---------------------------------------------------------------- [D]
# Small trie DFS: on a read with no window within D (no terminal), the
# early-terminating bounded DFS cannot stop and visits exactly all trie
# nodes within budget, in particular all nodes at depth <= D; hence it
# visits at least sum_{p<=D} p(p).  On reads with a terminal the analogous
# per-read statement is FALSE (a shallow node of a later branch can be
# skipped); the script exhibits that too, so the scope is explicit.
def trie_children(windows: list[tuple[int, ...]]) -> dict:
    root: dict = {}
    for w in windows:
        node = root
        for c in w:
            node = node.setdefault(c, {})
    return root


def dfs_count(root: dict, read: tuple[int, ...], D: int) -> tuple[int, list[int]]:
    visited_at_depth = [0] * (len(read) + 1)
    total = 0
    stack = [(root, 0, D)]
    while stack:
        node, depth, budget = stack.pop()
        total += 1
        visited_at_depth[depth] += 1
        if depth == len(read):
            return total, visited_at_depth  # first terminal
        for c, child in node.items():
            if c == read[depth]:
                stack.append((child, depth + 1, budget))
            elif budget >= 1:
                stack.append((child, depth + 1, budget - 1))
    return total, visited_at_depth


for (m, L, D) in ((3, 10, 2), (4, 10, 2)):
    s = SEQS[m]
    h = 2 ** m
    windows = [tuple(s[(i + j) % h] for j in range(L)) for i in range(h)]
    check(len(set(windows)) == h, f"windows distinct m={m} L={L}")
    root = trie_children(windows)
    depth_sizes = [len({w[:p] for w in windows}) for p in range(L + 1)]
    empty_reads = 0
    skipped = 0
    for read in itertools.product((0, 1), repeat=L):
        has_near = any(
            sum(1 for x, y in zip(read, w) if x != y) <= D for w in windows)
        total, at_depth = dfs_count(root, read, D)
        if not has_near:
            empty_reads += 1
            for p in range(D + 1):
                check(at_depth[p] == depth_sizes[p],
                      f"all nodes at depth<=D visited m={m} L={L} D={D} p={p}")
            check(total >= sum(depth_sizes[:D + 1]),
                  f"lower bound m={m} L={L} D={D}")
        else:
            if any(at_depth[p] < depth_sizes[p] for p in range(D + 1)):
                skipped += 1
    check(empty_reads > 0, f"no empty read m={m} L={L} D={D}")
    check(skipped > 0, f"no skipped shallow node m={m} L={L} D={D}")

# ---------------------------------------------------------------- [E]
# R2 arithmetic: m(L) = ceil(log2(6L/5)) + ceil(L/100); h = 2^m satisfies
# 6L/5 <= h < K, m <= D1 and m < L, for L in a range (and by the argument
# in the note for all L >= 400).
pow3136 = 3136 ** 400
pow3307 = 3307 ** 400
for L in range(400, 701):
    if L > 400:
        pow3136 *= 3136
        pow3307 *= 3307
    m = m_of_L(L)
    h = 2 ** m
    _, D1, _ = params(L)
    check(5 * h >= 6 * L, f"R2 lower L={L}")
    check(h * h * pow3136 < L * L * pow3307, f"R2 upper L={L}")
    check(m <= D1, f"m<=D1 L={L}")
    check(m < L, f"m<L L={L}")
    check(h >= L, f"h>=L L={L}")

L0 = 400
m0 = m_of_L(L0)
h0 = 2 ** m0
_, D10, _ = params(L0)
count0 = (D10 - m0 + 2) * h0 - 1
check((m0, h0, D10, count0) == (13, 8192, 63, 425983), "L=400 parameters")
check(2 * count0 > L0 * L0, "count superlinear at L=400")

# The exact integer inequality used for h < K at every L >= 85:
# V^250 = (3307/3136)^250 > 2^19.
check(3307 ** 250 > (2 ** 19) * 3136 ** 250, "V^250 > 2^19")
# log2(24/5) < 19/8, used with the same inequality.
check(24 ** 8 < (2 ** 19) * 5 ** 8, "log2(24/5) < 19/8")
# The Hamming ball at L=400, D1=63: fewer than 2^353 words, so
# h * ball < 2^366 < 2^800 = 4^L (a no-terminal read exists).
ball = sum(math.comb(400, i) * 3 ** i for i in range(D10 + 1))
check(ball < 2 ** 353, "ball < 2^353 at L=400")
check(h0 * ball < 4 ** L0, "h * ball < 4^L at L=400")

# ---------------------------------------------------------------- [F]
# The R2-scale instance: FKM de Bruijn m=13, L=400.  All 399-prefixes
# (vertices) are distinct, i.e. the L-spectrum graph is a single cycle;
# p(k) = min(2^k, 8192) for k <= 63; and for the read Y = A^400 the
# early-terminating DFS visits exactly 1004559 nodes.
s13 = SEQS[13]
h13 = 2 ** 13
L0 = 400
windows13 = [tuple(s13[(i + j) % h13] for j in range(L0)) for i in range(h13)]
check(len(set(windows13)) == h13, "L=400 windows distinct")
check(len({w[:-1] for w in windows13}) == h13, "L=400 vertices distinct")
for k in range(0, D10 + 1):
    check(len(factor_set(s13, k)) == min(2 ** k, h13), f"L=400 p(k) k={k}")

non_a = [1 if c else 0 for c in s13]  # letter A is 0
pref = [0]
for i in range(2 * h13):
    pref.append(pref[-1] + non_a[i % h13])
total = sum(len(factor_set(s13, k)) for k in range(0, D10 + 1))
for p in range(D10 + 1, L0):
    total += sum(1 for i in range(h13) if pref[i + p] - pref[i] <= D10)
n_L = sum(1 for i in range(h13) if pref[i + L0] - pref[i] <= D10)
check(n_L == 0, "no terminal for Y=A^L at L=400")
check(total == 1004559, "exact DFS count for Y=A^L at L=400")
check(total >= count0, "exact count dominates lower bound")

# ---------------------------------------------------------------- [G]
# The read model: a uniform window, then 1/20 substitution per position (a
# substituted letter uniform over the other three).  Every length-L word
# has positive probability; a read with at most D substitutions has a
# terminal (its own window), so P(no terminal) <= P(Bin(L,1/20) > D).
def bin_tail(L: int, threshold: int) -> Fraction:
    return Fraction(
        sum(math.comb(L, s) * 19 ** (L - s) for s in range(threshold, L + 1)),
        20 ** L)


DNA = "ACGT"
for m in (2, 3):
    s = SEQS[m]
    h = 2 ** m
    for L in (m + 1, m + 2):
        ws = [tuple(s[(i + j) % h] for j in range(L)) for i in range(h)]
        D = 1
        p_no = Fraction(0)
        total = Fraction(0)
        for Y in itertools.product(DNA, repeat=L):
            pY = Fraction(0)
            for w in ws:
                p = Fraction(1, h)
                for x, y in zip(Y, w):
                    p *= Fraction(19, 20) if x == "AC"[y] else Fraction(1, 60)
                pY += p
            check(pY > 0, f"read has positive probability m={m} L={L}")
            total += pY
            if not any(sum(1 for x, y in zip(Y, w) if x != "AC"[y]) <= D
                       for w in ws):
                p_no += pY
        check(total == 1, f"read law normalised m={m} L={L}")
        check(p_no > 0, f"no-terminal read exists m={m} L={L}")
        check(p_no <= bin_tail(L, D + 1),
              f"no-terminal probability bound m={m} L={L}")

L0 = 400
D10 = (4 * L0) // 25 - 1
p400 = bin_tail(L0, D10 + 1)
check(Fraction(3159, 10 ** 19) < p400 < Fraction(316, 10 ** 18),
      "P(no terminal) bracket at L=400")
check(p400 * 425983 < Fraction(2, 10 ** 10),
      "lower bound x probability < 2e-10")
check(p400 * (8192 * 401) < Fraction(2, 10 ** 9),
      "max visited x probability < 2e-9")

print(f"all checks passed: {CHECKS}")
