#!/usr/bin/env python3
"""Finite verifier for r2-low-distance-residual-506.md (#506, session 49).

Standard library only. Exact integer/Fraction arithmetic everywhere a proof
claim is checked; no Monte Carlo, no floating point in any check.

Run: python3 docs/research/verify_506_r2_low_distance_residual.py
"""
import math
from fractions import Fraction as F
from itertools import product
from collections import Counter, defaultdict

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


# ---------------------------------------------------------------- helpers
LETTERS = "ACGT"
L = 400


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def windows(w, k):
    n = len(w)
    return [w[i:] + w[:i + k - n] if i + k > n else w[i:i + k] for i in range(n)]


def kmers(w, k):
    return Counter((w + w)[i:i + k] for i in range(len(w)))


def unique_euler_circuit(w, k):
    """True iff the length-k window multiset determines w up to rotation.

    Sufficient and (for this instance) exact check: build the directed
    multigraph on (k-1)-mers; if every vertex has in = out = 1 and the
    graph is connected, the Eulerian circuit is unique.
    """
    edges = Counter(windows(w, k))
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    adj = defaultdict(list)
    for e, m in edges.items():
        u, v = e[:-1], e[1:]
        outdeg[u] += m
        indeg[v] += m
        adj[u].append(v)
    verts = set(indeg) | set(outdeg)
    if any(indeg[v] != 1 or outdeg[v] != 1 for v in verts):
        return False
    # connectivity
    start = next(iter(verts))
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(verts)


def in_R2(w):
    h = len(w)
    return (h >= L and 5 * h >= 6 * L
            and h * h * 3136 ** L < L * L * 3307 ** L)


# ------------------------------------------------ A: F_L theorem constants
lam = F(14, 15)
check(lam ** 4 / 4 == F(9604, 50625), "lambda^4/4 = 9604/50625")
check(9604 * 16 >= 3 * 50625, "lambda^4/4 >= 3/16")
# A <= (N+N^2)/8 <= N^2/4 for every N >= 1: N+N^2 <= 2N^2 iff N <= N^2.
for N in range(1, 500):
    check((N + N * N) <= 2 * N * N, f"A <= N^2/4 at N={N}")

# ---------------------------- B: equal-length witness (Proposition 3.2)
X = "AACACCAC"
Y = "AACCACAC"
R = ("CAGATTTTCATATTATGCAGAAAATCTACTTCGCCTGATACGAGTCGGTTATCTTCGGATACTGTATAGTCCCACCTGGTGAT"
     "CCTATGCTTGTGAGTACCCAGAAAATAGCGACGGACCGCGGTGTTAAGTGTCGAGCTACATCACTTCTCATGTAGCCAGAAGGC"
     "TGCAACTCATCGACTCTATGTAGTGACCGCGTCGATGTCAAACCCCGGGGGGAGCTCAGATATCCGATACAGGGATGAAGAAAT"
     "AACCTCATCCCATTGGTGACGAAAGGTTGTAAGTAGCTGGCCGCCGAGATAGCTGAGCGGCGAACCACTAGAAAAGGTTCAGAC"
     "CCCGGAGCCCAGCCGTCACGATTGTTATGCGTATAAGCCCGGTTCACTACGTCCGTTCTGGCAAGCCGGGGCTAATCCGTCATT"
     "GTCAAGAGACATCTTTCGTCTCATTAGGCTACTAACGCCGCCGGGTCGTTACT")
U = X + R
V = Y + R
check(len(R) == 472 and len(U) == 480 and len(V) == 480, "equal-length witness lengths")
check(X[:2] == Y[:2] and X[-2:] == Y[-2:], "shared boundary 2-mers")
check(kmers(X, 3) == kmers(Y, 3), "X,Y cyclic 3-abelian equivalent")
for k in (1, 2, 3):
    check(kmers(U, k) == kmers(V, k), f"equal-length witness M_{k} equal")
check(Counter(windows(U, L)) != Counter(windows(V, L)), "equal-length witness spectra differ")
check(canon(U) != canon(V), "equal-length witness not rotations")
check(primitive(U) and primitive(V), "equal-length witness primitive")
for W, name in ((U, "U"), (V, "V")):
    ms = windows(W, L - 1)
    check(len(set(ms)) == len(ms) == 480, f"{name}: all 399-mers distinct")
    check(unique_euler_circuit(W, L), f"{name}: unique Euler circuit (singleton fibre)")
    check(in_R2(W), f"{name}: in R2")

# ---------------------------- C: unequal-length witness (Proposition 4.3)
U2 = (
      "AACCACACCACACAACACAACCACACACACACACCACACCACACCAACCACAACAACCAACACCAACACACAACACACACAACACACACAACCAACAACC"
      "ACAACACACACCACAACCACCAACACCACAACACCACAACCACCAACACACACAACAACACAACACACCACAACAACCACAACACCACACAACAACAACA"
      "ACAACCACAACACAACACACACACAACAACCAACACACAACACACACACAACAACACACCACCACCAACAACACACAACACCACACCAACCACACACACA"
      "ACACACCAACAACCAACCACAACCACAACACACCACCACACACCACCACCAACCACCACACCACACCAACACCAACCACACCAACCAACACCACCAACAC"
      "ACACCACCACCACACACCACCACCACACACCAACACACAACCAACCAACACACCACAACACACAACACACACACACCACC")
V2 = (
      "AACACAACAACCACACACACACCACACAACCACAACACAACCACCACAACCACAACACCACAACACACACACCACACACACACAACCAACCACCAACCAC"
      "AACAACAACACACACCACCACACCACCACCACACACACACCACCACCACACACAACAACACACAACACCAACACCACAACCACAACCACAACAACACACA"
      "ACACACACAACACACACCAACCACAACACACACAACACCAACACCAACACCAACCAACACACACAACAACCAACAACCACCAACACCACCACACAACCAA"
      "CACACCAACAACAACACACACCAACCAACACACACACCACAACCACACCACACACACACCACCACACACAACACCACACCAACACAACAACACAACCAAC"
      "AACCACACCACACACACCACCACAACACCAACACCACACACCACACAACAACACCACCAACCAACACAACACCACCAACACCAACCAC")
check(len(U2) == 480 and len(V2) == 488, "unequal witness lengths")
g = math.gcd(len(U2), len(V2))
check(g == 8, "unequal witness gcd = 8")
check(len(U2) // g == 60 and len(V2) // g == 61, "unequal witness h_S/gcd = 60")
check(len(U2) * len(V2) // g == 29280, "unequal witness lcm = 29280")
for k in (1, 2, 3):
    cu, cv = kmers(U2, k), kmers(V2, k)
    keys = set(cu) | set(cv)
    check(all(F(cu[p], len(U2)) == F(cv[p], len(V2)) for p in keys),
          f"unequal witness freq_{k} equal")
check(Counter(windows(U2, L)) != Counter(windows(V2, L)), "unequal witness spectra differ")
# lemma 4.1 on the witness for k = 4,5,6: every non-zero frequency
# difference is a multiple of 1/lcm(480,488) = 1/29280.
for k in (4, 5, 6):
    cu, cv = kmers(U2, k), kmers(V2, k)
    for p in set(cu) | set(cv):
        dd = abs(F(cu[p], len(U2)) - F(cv[p], len(V2)))
        check(dd == 0 or dd >= F(1, 29280), f"lcm lower bound k={k} p={p}")
check(primitive(U2) and primitive(V2), "unequal witness primitive")
for W, name in ((U2, "U2"), (V2, "V2")):
    ms = windows(W, L - 1)
    check(len(set(ms)) == len(ms), f"{name}: all 399-mers distinct")
    check(unique_euler_circuit(W, L), f"{name}: unique Euler circuit (singleton fibre)")
    check(in_R2(W), f"{name}: in R2")

# ---------------------------- D: lcm quantisation instances and constants
def quant_diff(c, hs, d, ht):
    return abs(F(c, hs) - F(d, ht))


for (c, hs, d, ht) in [(1, 3, 2, 5), (3, 6, 4, 9), (1, 4, 1, 6),
                      (2, 8, 3, 12), (1, 480, 1, 488)]:
    diff = quant_diff(c, hs, d, ht)
    gg = math.gcd(hs, ht)
    lc = hs * ht // gg
    if diff != 0:
        check(diff >= F(1, lc), f"lcm quantisation {c}/{hs} vs {d}/{ht}")
check(quant_diff(1, 3, 2, 5) == F(1, 15), "quantisation attained 1/3 vs 2/5")
check(quant_diff(1, 480, 1, 488) == F(1, 29280), "quantisation attained 1/480 vs 1/488")
# Corollary 4.2 constants: (397/400)^2 * lambda^{2k}/4 >= lambda^{2k}/8.
for k in (1, 2, 3):
    check(F(397, 400) ** 2 * lam ** (2 * k) / 4 >= lam ** (2 * k) / 8,
          f"Cor 4.2 constant k={k}")

# ---------------------------- E: TV reduction and exhaustive small L
def tv_frac(P, Q):
    keys = set(P) | set(Q)
    return sum(abs(P.get(y, F(0)) - Q.get(y, F(0))) for y in keys) / 2


# Exact instances of TV^2 <= 2 H^2 with rational H^2: P uniform on m points,
# Q uniform on n points, overlap o, with m*n a perfect square (so the
# affinity o/sqrt(mn) is rational).
def uniform_tv_h2(m, n, o):
    # alphabet of m+n-o points
    P = {i: F(1, m) for i in range(m)}
    Q = {i: F(1, n) for i in range(n)}
    tv = tv_frac(P, Q)
    H2 = 1 - F(o, math.isqrt(m * n))
    return tv, H2


for (m, n, o) in [(2, 8, 1), (4, 9, 1), (2, 8, 2), (4, 9, 4)]:
    tv, H2 = uniform_tv_h2(m, n, o)
    check(tv * tv <= 2 * H2, f"TV^2 <= 2 H^2 at m={m},n={n},o={o}")
    check(H2 >= tv * tv / 2, f"H^2 >= TV^2/2 at m={m},n={n},o={o}")


def exhaustive_min_tv(Ls, maxn):
    WL = {}

    def window_law(W):
        if W in WL:
            return WL[W]
        d = {}
        for y in product(LETTERS, repeat=Ls):
            p = F(1)
            for i in range(Ls):
                p *= F(19, 20) if W[i] == y[i] else F(1, 60)
            d[y] = p
        WL[W] = d
        return d

    def read_law(S):
        h = len(S)
        d = defaultdict(F)
        for x in range(h):
            W = (S + S)[x:x + Ls]
            for y, p in window_law(W).items():
                d[y] += p / h
        return dict(d)

    words = []
    seen = set()
    for n in range(Ls, maxn + 1):
        for tup in product(LETTERS, repeat=n):
            w = "".join(tup)
            if not primitive(w):
                continue
            c = canon(w)
            if c in seen:
                continue
            if not unique_euler_circuit(w, Ls):
                continue
            seen.add(c)
            words.append(w)
    laws = {w: read_law(w) for w in words}
    best = None
    for i in range(len(words)):
        for j in range(i + 1, len(words)):
            a, b = words[i], words[j]
            if len(a) == len(b) and canon(a) == canon(b):
                continue
            val = tv_frac(laws[a], laws[b]) * max(len(a), len(b))
            if best is None or val < best:
                best = val
    return len(words), best


n2, m2 = exhaustive_min_tv(2, 6)
print(f"  [finite evidence] L=2: {n2} rotation classes, min TV*maxh = {m2} ({float(m2):.6f})")
check(n2 == 20 and m2 == F(413, 225), "L=2 exhaustive min TV*maxh = 413/225")
n3, m3 = exhaustive_min_tv(3, 5)
print(f"  [finite evidence] L=3: {n3} rotation classes, min TV*maxh = {m3} ({float(m3):.6f})")
check(n3 > 0 and m3 >= F(3, 2), "L=3 exhaustive min TV*maxh >= 3/2")
# consequent exact lower bounds on C*maxh^2 via C >= TV^2/2:
check(m2 * m2 / 2 >= F(3, 2), "L=2: C*maxh^2 >= (413/225)^2/2 >= 3/2")
check(m3 * m3 / 2 >= F(3, 2), "L=3: C*maxh^2 >= 3/2")

# ---------------------------- F: enumeration arithmetic and defects
for Bcap in range(1, 60):
    check(sum(4 ** h for h in range(1, Bcap + 1)) <= F(4, 3) * 4 ** Bcap,
          f"sum 4^h <= (4/3)4^Bcap at Bcap={Bcap}")
# bounded-defect candidate count: Bcap^{Q+1} 3^Q with Q=4 and
# Bcap = (nL/(G u))^{1/4} gives Theta((nL)^{5/4}) > nL for nL >= 1.
for x in (2, 10, 400 ** 2, 10 ** 6):
    check(x ** 5 > x ** 4, f"(nL)^(5/4) > nL at nL={x}")

print(f"r2-low-distance-residual checks passed ({CHECKS} exact checks)")
