#!/usr/bin/env python3
"""Independent finite verifier for r2-low-distance-residual-audit-506.md.

Standard library only. Exact integer/Fraction arithmetic for every check.
It imports neither the audited verifier nor any shipped verifier, and
reimplements the definitions from the note text:

  C_506(L) = primitive circular words w with |w| >= L whose own-length
             L-spectrum fibre is a singleton, i.e. the multiset of the h
             length-L windows determines w up to rotation among ALL circular
             words of length h = |w| (composition3-promise-506.md Sec. 1.1);
  R2(L)    = {S in C_506 : ceil(6L/5) <= |S| < ceil(L sqrt(V^L))},
             V = 3307/3136;
  q_S      = read law of one uniform-start oriented read of length L,
             K(a,a) = 19/20, K(a,b) = 1/60 (a != b).

Run: python3 docs/research/verify_506_r2_low_distance_residual_audit.py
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


LETTERS = "ACGT"


def circ(w, k):
    """Cyclic length-k factors of w, one per start position."""
    return [(w + w)[i:i + k] for i in range(len(w))]


def kmers(w, k):
    return Counter(circ(w, k))


def least_period(w):
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w == w[:p] * (n // p):
            return p
    return n


def primitive(w):
    return least_period(w) == len(w)


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def in_R2(w, L):
    h = len(w)
    return (h >= L and 5 * h >= 6 * L
            and h * h * 3136 ** L < L * L * 3307 ** L)


def singleton_fibre_sufficient(w, k):
    """Sufficient test used by the audited notes: the (k-1)-mer graph has
    in = out = 1 everywhere and is connected, so it is a single directed
    cycle and the k-spectrum has a unique Euler circuit up to rotation."""
    edges = Counter(circ(w, k))
    indeg, outdeg, adj = defaultdict(int), defaultdict(int), defaultdict(list)
    for e, m in edges.items():
        u, v = e[:-1], e[1:]
        outdeg[u] += m
        indeg[v] += m
        adj[u].append(v)
    verts = set(indeg) | set(outdeg)
    if any(indeg[v] != 1 or outdeg[v] != 1 for v in verts):
        return False
    seen = {next(iter(verts))}
    stack = list(seen)
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(verts)


# =====================================================================
# A. Proposition 3.2: equal-length pair at L = 400 with M_k equal, k <= 3
# =====================================================================
L = 400
X = "AACACCAC"
Y = "AACCACAC"
R = ("CAGATTTTCATATTATGCAGAAAATCTACTTCGCCTGATACGAGTCGGTTATCTTCGGATACTGTATAGTCCCACCTGGTGAT"
     "CCTATGCTTGTGAGTACCCAGAAAATAGCGACGGACCGCGGTGTTAAGTGTCGAGCTACATCACTTCTCATGTAGCCAGAAGGC"
     "TGCAACTCATCGACTCTATGTAGTGACCGCGTCGATGTCAAACCCCGGGGGGAGCTCAGATATCCGATACAGGGATGAAGAAAT"
     "AACCTCATCCCATTGGTGACGAAAGGTTGTAAGTAGCTGGCCGCCGAGATAGCTGAGCGGCGAACCACTAGAAAAGGTTCAGAC"
     "CCCGGAGCCCAGCCGTCACGATTGTTATGCGTATAAGCCCGGTTCACTACGTCCGTTCTGGCAAGCCGGGGCTAATCCGTCATT"
     "GTCAAGAGACATCTTTCGTCTCATTAGGCTACTAACGCCGCCGGGTCGTTACT")
U, V = X + R, Y + R
check(len(R) == 472 and len(U) == 480 and len(V) == 480, "A: lengths 472/480/480")
check(X[:2] == Y[:2] and X[-2:] == Y[-2:], "A: shared boundary 2-mers")
check(kmers(X, 3) == kmers(Y, 3), "A: X,Y cyclic 3-abelian equivalent")
for k in (1, 2, 3):
    check(kmers(U, k) == kmers(V, k), f"A: M_{k}(U) = M_{k}(V)")
check(kmers(U, L) != kmers(V, L), "A: 400-spectra differ")
check(canon(U) != canon(V), "A: V is not a rotation of U")
check(primitive(U) and primitive(V), "A: U,V primitive")
for W, name in ((U, "U"), (V, "V")):
    ms = circ(W, L - 1)
    check(len(set(ms)) == len(ms) == 480, f"A: {name} has 480 distinct 399-mers")
    check(singleton_fibre_sufficient(W, L), f"A: {name} singleton fibre")
    check(in_R2(W, L), f"A: {name} in R2")

# =====================================================================
# B. Proposition 4.3: unequal-length pair 480/488, h_S/gcd = 60
# =====================================================================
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
check(len(U2) == 480 and len(V2) == 488, "B: lengths 480/488")
g = math.gcd(len(U2), len(V2))
check(g == 8, "B: gcd(480,488) = 8")
check(len(U2) // g == 60 and len(V2) // g == 61, "B: h_S/gcd = 60, h_T/gcd = 61")
check(len(U2) * len(V2) // g == 29280, "B: lcm(480,488) = 29280")
for k in (1, 2, 3):
    cu, cv = kmers(U2, k), kmers(V2, k)
    check(all(F(cu[p], len(U2)) == F(cv[p], len(V2)) for p in set(cu) | set(cv)),
          f"B: freq_{k}(U2) = freq_{k}(V2)")
W8 = "AACACCAC"
cW = kmers(W8, 3)
cu3, cv3 = kmers(U2, 3), kmers(V2, 3)
check(all(cu3[p] == 60 * cW.get(p, 0) for p in set(cu3) | set(cW)),
      "B: U2 3-mers = 60 copies of W's")
check(all(cv3[p] == 61 * cW.get(p, 0) for p in set(cv3) | set(cW)),
      "B: V2 3-mers = 61 copies of W's")
check(sum(cW.values()) == 8, "B: W has 8 cyclic 3-mers")
check(primitive(U2) and primitive(V2), "B: U2,V2 primitive")
for Wd, name in ((U2, "U2"), (V2, "V2")):
    ms = circ(Wd, L - 1)
    check(len(set(ms)) == len(ms), f"B: {name} all 399-mers distinct")
    check(singleton_fibre_sufficient(Wd, L), f"B: {name} singleton fibre")
    check(in_R2(Wd, L), f"B: {name} in R2")
for k in (4, 5, 6):
    cu, cv = kmers(U2, k), kmers(V2, k)
    for p in set(cu) | set(cv):
        dd = abs(F(cu[p], len(U2)) - F(cv[p], len(V2)))
        check(dd == 0 or dd >= F(1, 29280), f"B: lcm quantisation k={k} p={p}")

# =====================================================================
# C. Lemma 4.1 (lcm quantisation) and Corollary 4.2 constants
# =====================================================================
def quant_diff(c, hs, d, ht):
    return abs(F(c, hs) - F(d, ht))


for (c, hs, d, ht) in [(1, 3, 2, 5), (3, 6, 4, 9), (1, 4, 1, 6),
                      (2, 8, 3, 12), (1, 480, 1, 488), (101, 480, 51, 244)]:
    diff = quant_diff(c, hs, d, ht)
    gg = math.gcd(hs, ht)
    lc = hs * ht // gg
    num = c * ht - d * hs
    check(num == 0 or num % gg == 0, f"C: numerator divisible by gcd {c}/{hs} vs {d}/{ht}")
    check(diff == 0 or diff >= F(1, lc), f"C: lcm lower bound {c}/{hs} vs {d}/{ht}")
check(quant_diff(1, 3, 2, 5) == F(1, 15), "C: quantisation attained 1/3 vs 2/5")
check(quant_diff(1, 480, 1, 488) == F(1, 29280), "C: quantisation attained 1/480 vs 1/488")
lam = F(14, 15)
for k in (1, 2, 3):
    check(F(397, 400) ** 2 * lam ** (2 * k) / 4 >= lam ** (2 * k) / 8,
          f"C: Corollary 4.2 constant k={k}")

# =====================================================================
# D. Theorem 4.5 constants and the first-difference remark
# =====================================================================
check(lam ** 4 / 4 == F(9604, 50625), "D: lambda^4/4 = 9604/50625")
check(9604 * 16 >= 3 * 50625, "D: lambda^4/4 >= 3/16")
# F_L letter counts (2L-4, 2, 1, 1); equality of letter frequencies forces
# h = 2Lm: freq_G = 1/(2L), so h = 2L * count_G.
for Lc in (6, 27, 50, 400):
    counts = (2 * Lc - 4, 2, 1, 1)
    check(sum(counts) == 2 * Lc, f"D: F_L length 2L at L={Lc}")
    check(F(counts[2], 2 * Lc) == F(1, 2 * Lc), f"D: F_L freq_G = 1/(2L) at L={Lc}")
# The residual note says the first possibly differing pattern size of the
# 480/488 pair is >= 4.  In the all-offset sense it is 2: lag-3 pairs differ
# while all letters agree.
hU, hV = len(U2), len(V2)
first_diff = None
for d in range(1, L):
    cu = Counter((U2[i], U2[(i + d) % hU]) for i in range(hU))
    cv = Counter((V2[i], V2[(i + d) % hV]) for i in range(hV))
    for p in set(cu) | set(cv):
        if F(cu[p], hU) != F(cv[p], hV):
            first_diff = (d, p, F(cu[p], hU), F(cv[p], hV))
            break
    if first_diff:
        break
check(first_diff is not None and first_diff[0] == 3,
      "D: first differing pattern size is 2 (lag 3), not >= 4")
check(all(F(kmers(U2, 1)[p], hU) == F(kmers(V2, 1)[p], hV)
          for p in set(kmers(U2, 1)) | set(kmers(V2, 1))),
      "D: letter frequencies of the 480/488 pair agree")
# Corollary 4.2 at k=2 for that pair.
k2 = 2
check(lam ** (2 * k2) / 8 / F(29280) ** 2 < F(1, 488 ** 2),
      "D: size-2 lcm bound is far below 1/h_T^2")

# =====================================================================
# E. TV evidence: audited enumeration vs the defined C_506
# =====================================================================
def read_law_integer(S, Ls, cache):
    """N_S(y) = h * 60^L * q_S(y) as integers (see module docstring)."""
    h = len(S)
    d = defaultdict(int)
    for x in range(h):
        Wnd = (S + S)[x:x + Ls]
        if Wnd not in cache:
            wl = {}
            for y in product(LETTERS, repeat=Ls):
                nmatch = sum(1 for i in range(Ls) if Wnd[i] == y[i])
                wl[y] = 57 ** nmatch
            cache[Wnd] = wl
        for y, p in cache[Wnd].items():
            d[y] += p
    return dict(d)


def tv_times_maxh(NS, hS, NT, hT, Ls):
    """Exact TV(q_S,q_T) * max(hS,hT) from integer numerators."""
    keys = set(NS) | set(NT)
    tot = sum(abs(NS.get(y, 0) * hT - NT.get(y, 0) * hS) for y in keys)
    return F(tot * max(hS, hT), 2 * hS * hT * 60 ** Ls)


def exhaustive_min(Ls, maxn, mode):
    """mode 'audited': primitive AND in=out=1 graph.
       mode 'definition': primitive AND singleton fibre over ALL words.
       mode 'primitive': primitive AND singleton fibre among PRIMITIVE words."""
    reps = []
    for n in range(Ls, maxn + 1):
        if mode in ("definition", "primitive"):
            groups = defaultdict(set)
            for tup in product(LETTERS, repeat=n):
                w = "".join(tup)
                if mode == "primitive" and not primitive(w):
                    continue
                spec = tuple(sorted(kmers(w, Ls).items()))
                groups[spec].add(canon(w))
            for spec, cls in groups.items():
                if len(cls) == 1:
                    r = next(iter(cls))
                    if primitive(r):
                        reps.append(r)
        else:
            seen = set()
            for tup in product(LETTERS, repeat=n):
                w = "".join(tup)
                if not primitive(w):
                    continue
                c = canon(w)
                if c in seen:
                    continue
                if singleton_fibre_sufficient(w, Ls):
                    seen.add(c)
                    reps.append(w)
    cache = {}
    laws = {w: read_law_integer(w, Ls, cache) for w in reps}
    best, arg = None, None
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            a, b = reps[i], reps[j]
            if len(a) == len(b) and canon(a) == canon(b):
                continue
            val = tv_times_maxh(laws[a], len(a), laws[b], len(b), Ls)
            if best is None or val < best:
                best, arg = val, (a, b, len(a), len(b))
    return len(reps), best, arg


n2a, m2a, arg2a = exhaustive_min(2, 6, "audited")
check(n2a == 20 and m2a == F(413, 225), "E: audited L=2 enumeration reproduces 20 classes, 413/225")
n3a, m3a, arg3a = exhaustive_min(3, 5, "audited")
check(n3a == 188 and m3a == F(24241, 13500), "E: audited L=3 enumeration reproduces 188 classes, 24241/13500")

n2d, m2d, arg2d = exhaustive_min(2, 6, "definition")
check(n2d == 640, "E: defined C_506 has 640 classes at L=2, |S| <= 6")
check(m2d == F(413, 1125), "E: defined C_506 L=2 min TV*maxh = 413/1125")
n3d, m3d, arg3d = exhaustive_min(3, 5, "definition")
check(n3d == 284, "E: defined C_506 has 284 classes at L=3, |S| <= 5")
check(m3d == F(24367, 36000), "E: defined C_506 L=3 min TV*maxh = 24367/36000")
# The audited values are minima over a strict subset under the definition.
check(m2d < m2a and m3d < m3a, "E: audited minima are not the C_506 minima")
# The claimed consequence C*maxh^2 >= 3/2 fails at the true minima.
check(m2d * m2d / 2 < F(3, 2), "E: L=2 true min does not give C*maxh^2 >= 3/2")
check(24367 * 24367 < 36000 * 36000 * 3, "E: L=3 true min does not give C*maxh^2 >= 3/2")
n2p, m2p, arg2p = exhaustive_min(2, 6, "primitive")
check(n2p == 652 and m2p == 0, "E: primitive-fibre reading has L=2 min 0 (AAC vs AAACAC)")
# Under the primitive-only reading of the fibre, AAACAC is in the class and
# has the same read law as AAC (its 2-spectrum is twice AAC's).
def same_read_law(a, b, Ls):
    ca = read_law_integer(a, Ls, {})
    cb = read_law_integer(b, Ls, {})
    ha, hb = len(a), len(b)
    return all(ca.get(y, 0) * hb == cb.get(y, 0) * ha for y in set(ca) | set(cb))

check(same_read_law("AAC", "AAACAC", 2), "E: AAC and AAACAC have equal read laws at L=2")
# ... but AAACAC's fibre over ALL words contains AACAAC, so it is not in C_506
# under the stated definition.
groups2 = defaultdict(set)
for tup in product(LETTERS, repeat=6):
    w = "".join(tup)
    groups2[tuple(sorted(kmers(w, 2).items()))].add(canon(w))
check(len(groups2[tuple(sorted(kmers("AAACAC", 2).items()))]) == 2,
      "E: AAACAC's 2-spectrum fibre over all words has two classes")

# =====================================================================
# F. Repair arithmetic
# =====================================================================
check(400 ** 10 <= 3 ** 5 * 2 ** 371, "F: exact endpoint 400^10 <= 3^5 2^371")
# equivalence with the displayed exponent form
# 5*(2 log2 400 + 6 + 8/5 - log2 3) <= 5*81.8  <=>  400^10 <= 3^5 2^371
check(400 ** 10 * 2 ** 38 <= 2 ** 409 * 3 ** 5, "F: endpoint in cleared form")
# old form is strictly weaker
check(F(2 ** 401, 20 ** 5) > 3 ** 5 * 2 ** 371, "F: old pre-seed form is weaker")
check((20 * 400 ** 2) ** 5 * 2 ** 8 <= 2 ** 409, "F: old pre-seed form is true")
# 6 + 8/5 - log2 3 in (6.014, 6.016), exact bracket by 2^1054 vs 3^665
lo, hi = F(6014, 1000), F(6016, 1000)
# log2 3 > 1054/665 iff 3^665 > 2^1054 ; log2 3 < 485/306 iff 3^306 < 2^485
check(3 ** 665 > 2 ** 1054, "F: log2 3 > 1054/665")
check(3 ** 306 < 2 ** 485, "F: log2 3 < 485/306")
val_lo = 6 + F(8, 5) - F(485, 306)
val_hi = 6 + F(8, 5) - F(1054, 665)
check(lo < val_lo <= val_hi < hi, "F: 6.014 < 6+8/5-log2 3 < 6.016")
# E #C = L/60 + 14/15 under F_L (letter frequencies (2L-4,2,1,1) over 2L)
for Lc in (6, 27, 50, 400):
    ex = F(Lc, 60) + F(14, 15)
    direct = Lc * (F(2 * Lc - 4, 2 * Lc) * F(1, 60) + F(2, 2 * Lc) * F(19, 20)
                   + F(1, 2 * Lc) * F(1, 60) + F(1, 2 * Lc) * F(1, 60))
    check(direct == ex, f"F: E #C = L/60+14/15 at L={Lc}")
# #C >= L/100 is a lower-tail constant (mean is above it)
for Lc in (400, 1000, 4000):
    check(F(Lc, 100) < F(Lc, 60) + F(14, 15), f"F: L/100 below the mean at L={Lc}")

# =====================================================================
# G. Enumeration / bounded-defect arithmetic
# =====================================================================
for Bcap in range(1, 80):
    check(sum(4 ** h for h in range(1, Bcap + 1)) <= F(4, 3) * 4 ** Bcap,
          f"G: sum 4^h <= (4/3)4^Bcap at Bcap={Bcap}")
# bounded-defect candidate count Theta(Bcap^{Q+1}), Q = 4, versus nL
# with Bcap^4 u <= nL/G: Bcap ~ (nL)^{1/4} gives (nL)^{5/4} > nL.
for x in (2, 10, 400 ** 2, 10 ** 6):
    check(x ** 5 > x ** 4, f"G: (nL)^(5/4) > nL at nL={x}")

print(f"r2-low-distance-residual audit checks passed ({CHECKS} exact checks)")
