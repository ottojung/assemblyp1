#!/usr/bin/env python3
"""Independent exact checks for full-read-bl-anchor-audit-506.md.

Audits the packet full-read-bl-anchor-506.md / verify_506_full_read_bl_anchor.py
at 5e29ba4 of origin/research/506-s49-x10anchor-20261212.

Standard library only.  Exact Fraction/integer arithmetic; no Monte Carlo and
no floating point in any decision.  This file does not import the audited
verifier: the window routines, the R1 predicate, the (H) statistic and the
witness searches below are re-implemented from the definitions.

Bounded computations are evidence for the finite instances only.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial


def check(name, cond):
    assert cond, "FAILED: %s" % name
    print("[ok] %s" % name)


def windows(s, k):
    """The len(s) cyclic length-k windows of s, in start order."""
    L = len(s)
    for i in range(L):
        yield s[i:i + k] if i + k <= L else s[i:] + s[:i + k - L]


def is_primitive(s):
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s == s[:d] * (L // d):
            return False
    return True


def false_weight(s, a, k=9):
    """W(a) = sum over cyclic k-windows w != a of 60^{-d(w,a)}."""
    total = Fraction(0)
    for w in windows(s, k):
        if w == a:
            continue
        d = sum(x != y for x, y in zip(w, a))
        total += Fraction(1, 60 ** d)
    return total


def unique_kmers(s, k=9):
    c = Counter(windows(s, k))
    return sorted(w for w, m in c.items() if m == 1)


def is_R1(s, k=9):
    """Every k_s-de Bruijn vertex has at most one non-loop out-edge,
    counted with multiplicity."""
    out = {}
    L = len(s)
    for i in range(L):
        v = s[i:i + k - 1] if i + k - 1 <= L else s[i:] + s[:i + k - 1 - L]
        e = s[(i + k - 1) % L]
        out.setdefault(v, Counter())[e] += 1
    for v, exits in out.items():
        nonloop = sum(m for e, m in exits.items() if v[1:] + e != v)
        if nonloop > 1:
            return False
    return True


def W_shift(s, d, ka, beta=Fraction(29, 813)):
    L = len(s)
    total = Fraction(0)
    for x in range(L):
        h = sum(s[(x + i) % L] != s[(x + d + i) % L] for i in range(ka))
        total += beta ** h
    return total


def fold_stats(s, h):
    """Return (every residue class has a strict majority, total defects)."""
    L = len(s)
    strict = True
    total = 0
    for c in range(h):
        cls = [s[(c + j * h) % L] for j in range(L // h)]
        cnt = Counter(cls)
        top = max(cnt.values())
        winners = [a for a in cnt if cnt[a] == top]
        if len(winners) != 1:
            strict = False
        maj = winners[0]
        total += sum(1 for x in cls if x != maj)
    return strict, total


# ---------------------------------------------------------------- numerals
A9 = "A" * 9

# q3, by exhaustive enumeration over all 4^9 windows (independent of the
# closed form used by the audited verifier).
close = sum(1 for w in product("ACGT", repeat=9)
            if sum(x != y for x, y in zip(w, A9)) <= 2)
q3 = Fraction(close, 4 ** 9)
check("q3 = 11/8192 by exhaustive 4^9 enumeration", q3 == Fraction(11, 8192))
check("q3 = sum_{j>=7} C(9,j)(1/4)^j(3/4)^(9-j)",
      sum(Fraction(comb(9, j) * 3 ** (9 - j), 4 ** 9) for j in (7, 8, 9)) == q3)

# per-read true copy and plurality gap
pT = Fraction(19, 20) ** 9
check("pT = (19/20)^9 >= 63/100", pT >= Fraction(63, 100))
check("pT*(19/20) - 1/20 >= 1097/2000",
      pT * Fraction(19, 20) - Fraction(1, 20) >= Fraction(1097, 2000))
pc = Fraction(63, 100) * Fraction(19, 20) - Fraction(1, 20)
gap = pc - Fraction(1, 15)
check("(63/100)(19/20)-1/20 = 1097/2000 and the gap is 2891/6000",
      pc == Fraction(1097, 2000) and gap == Fraction(2891, 6000))

# C0 arithmetic
check("14000*17*10^8 = 2.38e13 <= 3e13 (sample threshold via the 17 bound)",
      14000 * 17 * 10 ** 8 <= 3 * 10 ** 13)
check("3e5 = 3e13*1e-8 >= 2.38e5 (C0 N* dominates the threshold)",
      3 * 10 ** 13 * 10 ** -8 == 300000 and 300000 >= 14000 * 17)
check("2^45 >= 3e13 (error exponent with u = t+45)",
      2 ** 45 >= 3 * 10 ** 13)
# Sharper check: 5 < ln 400 <= ln L and t >= 3, so at L >= 400 even 1e13
# would dominate the threshold: 1e5 (t+ln L) >= 14000 (t+46+ln L).
check("1e13 is already enough at L>=400: 1e5*(3+5) >= 14000*(3+46+6)",
      10 ** 5 * 8 >= 14000 * 55 and 10 ** 13 <= 2 ** 45)

# Hoeffding room (independent of the audited slope check)
slope = Fraction(14000 * 400) * gap * gap / 2
check("Hoeffding slope 14000*400*gap^2/2 >= 650000", slope >= 650000)
check("needed union bound at u=3,L=400: slope*(4+5) >= (4+8)",
      slope * 9 >= 12)

# The Markov step of Proposition D: for a uniform word each comparison graph
# {(i, i+j mod L) : i=0..8} is a forest, so P[d(w_j,w_0)<=2] = q3 exactly.
def is_forest(L, j):
    parent = list(range(L))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(9):
        a, b = find(i), find((i + j) % L)
        if a == b:
            return False
        parent[a] = b
    return True


check("comparison graphs are forests for every j at L=400",
      all(is_forest(400, j) for j in range(1, 400)))
L0 = 400
dens = 1 - Fraction(L0 * 11, 2 * 8192) - Fraction(L0, 4 ** 9)
check("density arithmetic 1 - L q3/2 - L/4^9 >= 0.7",
      dens >= Fraction(7, 10))
check("primitivity loss <= 4^-199 keeps the density bound >= 0.7",
      dens - Fraction(1, 4 ** 199) >= Fraction(7, 10))

# ---------------------------------------------------------------- family F
for Lf in (400, 401, 4 ** 9):
    B = ("CGT" * ((Lf - 9) // 3 + 1))[:Lf - 9]
    s = A9 + B
    ws = Counter(windows(s, 9))
    check("family L=%d: primitive, A^9 unique, A^9 is the least unique 9-mer, W<=1/20" % Lf,
          len(s) == Lf and is_primitive(s) and ws[A9] == 1
          and unique_kmers(s)[0] == A9 and false_weight(s, A9) <= Fraction(1, 20))

# ---------------------------------------------------------------- U2 member
su = A9 + "C" * 190 + "G" + "C" * 99 + "G" + "C" * 100
check("U2 member: |S| = 400 and primitive", len(su) == 400 and is_primitive(su))
check("U2 member: A^9 unique, least unique, W(A^9) <= 1/20",
      Counter(windows(su, 9))[A9] == 1 and unique_kmers(su)[0] == A9
      and false_weight(su, A9) <= Fraction(1, 20))
check("U2 member: not R1 (C^8 has 3 non-loop out-edges: 2 G and 1 A)",
      not is_R1(su))
check("U2 member: no singleton (counts A,C,G,T = 9,389,2,0)",
      sorted(su.count(c) for c in "ACGT") == [0, 2, 9, 389])
check("U2 member: k_a = 6 (2718^6 > 400*1000^6 and 272^5 < 400*100^5)",
      2718 ** 6 > 400 * 1000 ** 6 and 272 ** 5 < 400 * 100 ** 5)
check("U2 member: W_1 > L/10, so not (H)", W_shift(su, 1, 6) > Fraction(400, 10))
for h in (1, 2, 4, 5, 8):
    strict, total = fold_stats(su, h)
    check("U2 member: fold h=%d strict majority and total defects 11 != 1" % h,
          strict and total == 11)
check("U2 member: H_ACAG is vacuous at L=400 (<1600); directly G-count 2 < 50",
      su.count("G") == 2 and 400 < 1600)
check("U2 member: NP1-home is vacuous at L=400 (<2000)", 400 < 2000)

# ---------------------------------------------------------------- reflection
for marks in ({0, 9, 19}, {0, 9, 20}):
    s = "".join("C" if i in marks else "A" for i in range(30))
    c = Counter(windows(s, 9))
    check("reflection mate L=30 %s: every 9-mer count >= 3" % sorted(marks),
          len(c) == len(set(windows(s, 9))) and min(c.values()) >= 3)

# ---------------------------------------------------------------- envelope
check("envelope: (n+L+1)L <= 3nL for all 2 <= L <= n (samples)",
      all((n + L0 + 1) * L0 <= 3 * n * L0
          for L0, n in ((2, 2), (3, 7), (400, 400), (400, 10 ** 6))))

# ------------------------------------------------- density proof-gap witness
# Found by an off-line search, checked exactly here.  At L=400 the window at 0
# is unique with W <= 1/20, but the least unique 9-mer has W > 1/20, so the
# audited proof step "the least-unique rule then admits the word" is false.
R = "GCTGCGTGC"
block = A9 + "C" + "A" * 8 + "C" + "A" * 8 + "C" + "A" * 8 + "C"
s = R + "CGT" * 59 + block + "CGT" * 59
ws = Counter(windows(s, 9))
uniq = unique_kmers(s)
w0 = false_weight(s, R)
wl = false_weight(s, uniq[0])
wmin = min(false_weight(s, a) for a in uniq)
check("density witness L=400: primitive, window 0 unique, W(0) <= 1/20",
      len(s) == 400 and is_primitive(s) and ws[R] == 1 and w0 <= Fraction(1, 20))
check("density witness L=400: least unique 9-mer is A^9 and W(A^9) > 1/20",
      uniq[0] == A9 and ws[A9] == 1 and wl > Fraction(1, 20))
check("density witness L=400: some unique 9-mer has W <= 1/20 (existence repair)",
      wmin <= Fraction(1, 20))
print("       witness: W(window 0) = %s ~ %.3e; W(A^9) = %s ~ %.6f"
      % (w0, float(w0), wl, float(wl)))

# ---------------------------------------------------------------- k_a bounds
s7 = sum(Fraction(1, factorial(k)) for k in range(8))
check("e in (2.718, 2.72) from partial sums", Fraction(2718, 1000) <= s7
      and s7 + Fraction(1, 40320) <= Fraction(272, 100))

print("OK: independent anchor audit checks passed")
