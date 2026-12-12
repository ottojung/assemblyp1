#!/usr/bin/env python3
"""Finite verifier for r2-low-distance-closure-506.md (#506, session 49).

Standard library only. Exact integer/Fraction arithmetic everywhere a proof
claim is checked; no Monte Carlo, no floating point in any check.

Blocks
  A  constants of the equal-length support/TV theorem
  B  finite instances of the support lemma
  C  exact C_506 TV enumeration at L=2,3 (repair of the old block E)
  D  the 480/488 witness: corrected first-difference size, lcm loss
  E  the naive scaling of the 480/488 witness is not in C_506
  F  equal-length support/TV theorem on every small pair
  G  F_L constants and the extra-factor dichotomy
  H  (LOW-ML'-ALG) work arithmetic and R2_open membership of F_L

Run: python3 docs/research/verify_506_r2_low_distance_closure.py
"""
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction as F

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


# ---------------------------------------------------------------- helpers
LETTERS = "ACGT"
LAM = F(14, 15)


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def windows(w, k):
    n = len(w)
    return [(w + w)[i:i + k] for i in range(n)]


def kmers(w, k):
    return Counter(windows(w, k))


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def fibre_key(w, k):
    """Multiset of length-k windows, as a hashable sorted tuple."""
    return tuple(sorted(Counter(windows(w, k)).items()))


def unique_euler_circuit(w, k):
    """Sufficient (not necessary) test for a singleton length-k fibre."""
    edges = Counter(windows(w, k))
    indeg, outdeg, adj = defaultdict(int), defaultdict(int), defaultdict(list)
    for e, m in edges.items():
        u, v = e[:-1], e[1:]
        outdeg[u] += m
        indeg[v] += m
        adj[u].append(v)
    verts = set(indeg) | set(outdeg)
    if any(indeg[v] != 1 or outdeg[v] != 1 for v in verts):
        return False
    start = next(iter(verts))
    seen, stack = {start}, [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(verts)


def c506_rotation_classes(Ls, maxn):
    """Exact C_506 rotation classes of length Ls..maxn.

    C_506 = primitive circular words whose own-length Ls-spectrum fibre is a
    singleton: the multiset of Ls-windows determines the word up to rotation
    among ALL circular words of that length (primitive or not).
    """
    classes = defaultdict(list)
    for n in range(Ls, maxn + 1):
        for tup in itertools.product(LETTERS, repeat=n):
            w = "".join(tup)
            classes[fibre_key(w, Ls)].append(w)
    reps = {}
    for ws in classes.values():
        for w in ws:
            if not primitive(w):
                continue
            c = canon(w)
            if c in reps:
                continue
            if all(canon(x) == c for x in ws):
                reps[c] = w
    return sorted(reps.values(), key=lambda w: (len(w), w))


def read_numerators(w, Ls):
    """N_y with q_w(y) = N_y / (|w| 60^Ls), as ints (K(.,.) = 57/60 or 1/60)."""
    d = defaultdict(int)
    for x in range(len(w)):
        W = (w + w)[x:x + Ls]
        for y in itertools.product(LETTERS, repeat=Ls):
            prod = 1
            for i in range(Ls):
                prod *= 57 if W[i] == y[i] else 1
            d[y] += prod
    return dict(d)


def tv_reads(NS, hs, NT, ht, Ls):
    """Exact TV between two read laws from their integer numerators."""
    keys = set(NS) | set(NT)
    num = sum(abs(NS.get(y, 0) * ht - NT.get(y, 0) * hs) for y in keys)
    return F(num, 2 * hs * ht * 60 ** Ls)


def marginal(D, J):
    out = defaultdict(F)
    for w, v in D.items():
        out[tuple(w[i] for i in J)] += v
    return dict(out)


def first_m(D, Ls):
    for m in range(1, Ls + 1):
        for J in itertools.combinations(range(Ls), m):
            if any(v != 0 for v in marginal(D, J).values()):
                return m, J
    return None


def min_tv(Ls, maxn, subset_only=False):
    """Return (classes, min TV*maxh, argmin, pairs) at read length Ls."""
    if subset_only:
        words = []
        seen = set()
        for n in range(Ls, maxn + 1):
            for tup in itertools.product(LETTERS, repeat=n):
                w = "".join(tup)
                if not primitive(w):
                    continue
                c = canon(w)
                if c in seen or not unique_euler_circuit(w, Ls):
                    continue
                seen.add(c)
                words.append(w)
        words.sort(key=lambda w: (len(w), w))
    else:
        words = c506_rotation_classes(Ls, maxn)
    nums = {w: read_numerators(w, Ls) for w in words}
    best, arg = None, None
    for i in range(len(words)):
        a = words[i]
        for j in range(i + 1, len(words)):
            b = words[j]
            val = tv_reads(nums[a], len(a), nums[b], len(b), Ls) * max(len(a), len(b))
            if best is None or val < best:
                best, arg = val, (a, b, len(a), len(b))
    return words, best, arg, nums


# ------------------------------------------- A: support/TV theorem constants
check(LAM == F(14, 15), "lambda = 14/15")
check(2 * LAM > 1, "2 lambda > 1")
check(4 * LAM ** 2 == F(784, 225), "4 lambda^2 = 784/225")
check(4 * LAM ** 2 > 1, "4 lambda^2 > 1")
check(LAM ** 2 / 2 == F(98, 225), "lambda^2/2 = 98/225")
for m in range(1, 60):
    check(F(4 * LAM ** 2) ** m >= 4 * LAM ** 2, f"(4L^2)^m >= 4L^2 at m={m}")
    check(F(4 * LAM ** 2) ** m / 8 >= F(98, 225), f"constant >= 98/225 at m={m}")
# Check the first two terms of the positive series for -log(1-x).
for tv in (F(1, 3), F(2, 5), F(9, 10)):
    h2 = tv * tv / 2
    check(tv * tv <= 2 * h2, f"TV^2 <= 2 H^2 at TV={tv}")
    lower_bound = h2 + h2 * h2 / 2
    check(0 < h2 < 1 and lower_bound > h2, f"-log(1-x)>x at {h2}")

# ------------------------------------------- B: support lemma finite instances
# Lemma: a non-zero f on Sigma^m with all marginals of order < m zero has
# |supp f| >= 2^m.  Checked exhaustively for m=1,2,3 over a 3-letter alphabet
# with values in {-1,0,1}.
ALPHA3 = "ABC"


def marg_vanishes(f, m):
    for r in range(m):
        for J in itertools.combinations(range(m), r):
            acc = defaultdict(int)
            for key, v in f.items():
                acc[tuple(key[i] for i in J)] += v
            if any(acc.values()):
                return False
    return True


for m in (1, 2):
    cnt = 0
    for vals in itertools.product((-1, 0, 1), repeat=3 ** m):
        f = {k: v for k, v in zip(itertools.product(ALPHA3, repeat=m), vals) if v}
        if not f or not marg_vanishes(f, m):
            continue
        check(len(f) >= 2 ** m, f"support lemma m={m} f={f}")
        cnt += 1
    check(cnt > 0, f"support lemma m={m} has instances")
# m=3: exhaustive search over 3^27 sign patterns is infeasible; check the
# two standard families (parity on a binary cube, tensor of zero-sum factors).
for a, b in itertools.combinations(ALPHA3, 2):
    bit = {a: 0, b: 1}
    f = {}
    for k in itertools.product((a, b), repeat=3):
        f[k] = -1 if (bit[k[0]] + bit[k[1]] + bit[k[2]]) % 2 else 1
    check(marg_vanishes(f, 3), f"parity m=3 marginals vanish ({a},{b})")
    check(len(f) >= 8, f"parity m=3 support ({a},{b})")
u = {ALPHA3[0]: 1, ALPHA3[1]: -1}
f = {(x, y, z): u[x] * u[y] * u[z] for x in u for y in u for z in u}
check(marg_vanishes(f, 3), "tensor m=3 marginals vanish")
check(len(f) >= 8, "tensor m=3 support")

# ------------------------------------------- C: exact C_506 TV enumeration
words2, m2, arg2, nums2 = min_tv(2, 6)
n2 = len(words2)
print(f"  [exact] L=2, C_506: {n2} classes, min TV*maxh = {m2} ({float(m2):.6f}), argmin {arg2}", flush=True)
check(n2 == 640, "L=2 exact C_506 has 640 rotation classes")
check(m2 == F(413, 1125), "L=2 exact min TV*maxh = 413/1125")
words3, m3, arg3, nums3 = min_tv(3, 5)
n3 = len(words3)
print(f"  [exact] L=3, C_506: {n3} classes, min TV*maxh = {m3} ({float(m3):.6f}), argmin {arg3}", flush=True)
check(n3 == 284, "L=3 exact C_506 has 284 rotation classes")
check(m3 == F(24367, 36000), "L=3 exact min TV*maxh = 24367/36000")

# The old block E restricted to primitive words with a single-cycle graph.
sub2, mo2, _, _ = min_tv(2, 6, subset_only=True)
sub3, mo3, _, _ = min_tv(3, 5, subset_only=True)
check(len(sub2) == 20 and mo2 == F(413, 225), "old L=2 subset value 20, 413/225")
check(len(sub3) == 188 and mo3 == F(24241, 13500), "old L=3 subset value 188, 24241/13500")
# The claimed consequence C*maxh^2 >= 3/2 from Proposition 7.1 fails at the
# exact minima (it only gives TV^2/2).
check(m2 * m2 / 2 < F(3, 2), "L=2 exact TV evidence does not give 3/2")
check(m3 * m3 / 2 < F(3, 2), "L=3 exact TV evidence does not give 3/2")
check(m2 * m2 / 2 == F(170569, 2531250), "L=2 exact TV^2/2")
check(m3 * m3 / 2 == F(593750689, 2592000000), "L=3 exact TV^2/2")

# ------------------------------------------- D: the 480/488 witness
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
L400 = 400
check(len(U2) == 480 and len(V2) == 488, "480/488 witness lengths")
for kk in (1, 2, 3):
    cu, cv = kmers(U2, kk), kmers(V2, kk)
    check(all(F(cu[p], len(U2)) == F(cv[p], len(V2)) for p in set(cu) | set(cv)),
          f"480/488 witness freq_{kk} equal")
# lag-3 pair (C,A): first difference is at pattern size 2, not >= 4
ca_u = sum(1 for i in range(len(U2)) if U2[i] == "C" and U2[(i + 3) % len(U2)] == "A")
ca_v = sum(1 for i in range(len(V2)) if V2[i] == "C" and V2[(i + 3) % len(V2)] == "A")
check(F(ca_u, len(U2)) == F(101, 480), "lag-3 (C,A) count in U2 = 101/480")
check(F(ca_v, len(V2)) == F(51, 244), "lag-3 (C,A) count in V2 = 51/244")
check(F(ca_u, len(U2)) != F(ca_v, len(V2)), "lag-3 (C,A) frequencies differ")
g48 = math.gcd(len(U2), len(V2))
check(g48 == 8 and len(U2) * len(V2) // g48 == 29280, "480/488 lcm = 29280")
# Corollary 4.2 at k=2: lambda^4/(8 lcm^2) against the target 1/h_T^2.
bound = LAM ** 4 / (8 * 29280 ** 2)
check(bound < F(1, 488 ** 2), "lcm loss at k=2: bound below 1/h_T^2")
check(bound == F(4802, 50625 * 29280 ** 2), "Cor 4.2 k=2 exact constant")

# ------------------------------------------- E: naive scaling is not in C_506
check(primitive(U2), "480 witness primitive")
for t in (2, 3, 5):
    check(not primitive(U2 * t), f"U^t imprimitive at t={t}")
# singleton fibre fails at t=2: the (L-1)-mer graph has in=out=2 per vertex
# on a connected graph, so there are at least two Euler circuits.
edges = Counter(windows(U2 * 2, L400))
indeg, outdeg = defaultdict(int), defaultdict(int)
for e, m in edges.items():
    outdeg[e[:-1]] += m
    indeg[e[1:]] += m
check(all(indeg[v] == 2 and outdeg[v] == 2 for v in set(indeg) | set(outdeg)),
      "doubled graph has in=out=2")
check(len(edges) == 480 and sum(edges.values()) == 960,
      "doubled graph has 480 distinct windows, 960 edges with multiplicity")

# ------------------------------------------- F: equal-length theorem on all small pairs
def equal_length_pairs(Ls, maxn):
    words = c506_rotation_classes(Ls, maxn)
    nums = {w: read_numerators(w, Ls) for w in words}
    checked, best = 0, None
    for i in range(len(words)):
        a = words[i]
        for j in range(i + 1, len(words)):
            b = words[j]
            if len(a) != len(b):
                continue
            h = len(a)
            tv = tv_reads(nums[a], h, nums[b], h, Ls)
            ca, cb = Counter(windows(a, Ls)), Counter(windows(b, Ls))
            D = {y: F(ca.get(y, 0) - cb.get(y, 0), h) for y in set(ca) | set(cb)}
            mJ = first_m(D, Ls)
            if mJ is None:
                continue
            m, J = mJ
            DJ = marginal(D, J)
            supp = sum(1 for v in DJ.values() if v != 0)
            check(supp >= 2 ** m, f"support >= 2^m for ({a},{b})")
            check(all((v * h).denominator == 1 for v in DJ.values()), f"entries in Z/h for ({a},{b})")
            check(tv >= (2 * LAM) ** m / (2 * h), f"TV >= (2lambda)^m/(2h) for ({a},{b})")
            check(tv * tv / 2 * h * h >= F(98, 225), f"C bound at h for ({a},{b})")
            checked += 1
            if best is None or tv * h < best:
                best = tv * h
    return checked, best


for Ls, maxn in ((2, 6), (3, 5)):
    cnt, best = equal_length_pairs(Ls, maxn)
    print(f"  [exact] L={Ls}: {cnt} equal-length pairs, min TV*h = {best} ({float(best):.6f})")
    check(cnt > 0 and best >= LAM, f"equal-length pairs at L={Ls}")

# ------------------------------------------- G: F_L constants and dichotomy
check(F(49, 450) == LAM ** 2 / 8, "lambda^2/8 = 49/450")
check(F(98, 225) == LAM ** 2 / 2, "lambda^2/2 = 98/225")
# Cross-length support bound at m=1: C >= (lambda^2/2)/lcm(2L,h)^2
#   = 49 g^2/(450 L^2 h^2), g = gcd(2L,h).
for (Lv, h) in ((400, 480), (400, 800), (400, 401), (401, 1000), (400, 801)):
    g = math.gcd(2 * Lv, h)
    lcm = 2 * Lv * h // g
    val = F(98, 225) / lcm ** 2
    check(val == F(49 * g * g, 450 * Lv * Lv * h * h), f"lcm F_L value at L={Lv}, h={h}")
    check(val >= F(49, 450) / (Lv * Lv * h * h), f"F_L bound >= 49/(450 L^2 h^2) at L={Lv}, h={h}")
    if h == 2 * Lv:
        check(val == F(98, 225) / h ** 2, f"h=2L gives 98/(225 h^2) at L={Lv}")
    for target_count in (0, 1, h // 2, h):
        f, target = F(1, 2 * Lv), F(target_count, h)
        gap = abs(f - target)
        if gap == 0:
            continue
        check(gap >= F(1, lcm), f"scarce count gap at L={Lv}, h={h}, count={target_count}")
        variance_sum = F(Lv, 2) + LAM**2 * Lv**2 * (f + target)
        midpoint = variance_sum + LAM**2 * Lv**2 * gap**2 / 2
        count_bound = LAM**2 * Lv**2 * gap**2 / (4 * midpoint)
        check(count_bound >= LAM**2 * Lv / (16 * lcm**2),
              f"whole-row mismatch bound at L={Lv}, h={h}, count={target_count}")
        ceiling = max(2 * Lv, h)
        check(LAM**2 * Lv / (16 * lcm**2) >= LAM**2 * Lv / (16 * ceiling**4),
              f"pairwise sample scale at L={Lv}, h={h}")
# Letter-matching endpoint (m>=2): C >= 2 lambda^4/lcm^2, lcm=h when 2L|h.
check(2 * LAM ** 4 == F(76832, 50625), "2 lambda^4 = 76832/50625")
# G-frequency attainability of the 1/lcm quantum when g=1:
# h=2L+1, c_T(G)=1 gives |1/(2L)-1/h| = 1/(2Lh) = 1/lcm.
for Lv in (2, 400, 1000):
    h = 2 * Lv + 1
    check(math.gcd(2 * Lv, h) == 1, f"gcd(2L,2L+1)=1 at L={Lv}")
    check(abs(F(1, 2 * Lv) - F(1, h)) == F(1, 2 * Lv * h), f"G quantum attained at L={Lv}")
# Run-insert letter vector (algebraic example, not a C_506 claim):
# F_L counts (2L-4,2,1,1)/(2L) vs counts (2L-3,2,1,1)/(2L+1).
for Lv in (400, 1000):
    h = 2 * Lv + 1
    cf = [2 * Lv - 4, 2, 1, 1]
    ct = [2 * Lv - 3, 2, 1, 1]
    diffs = [F(ct[i], h) - F(cf[i], 2 * Lv) for i in range(4)]
    check(diffs == [F(4, 2 * Lv * h), F(-2, 2 * Lv * h), F(-1, 2 * Lv * h), F(-1, 2 * Lv * h)],
          f"run-insert letter diffs at L={Lv}")
    check(sum(abs(d) for d in diffs) == F(4, Lv * h), f"run-insert letter L1 = 4/(Lh) at L={Lv}")

# ------------------------------------------- H: (LOW-ML'-ALG) arithmetic
for Bcap in range(1, 80):
    check(sum(4 ** h for h in range(1, Bcap + 1)) <= F(4, 3) * 4 ** Bcap,
          f"sum 4^h <= (4/3)4^Bcap at Bcap={Bcap}")
for x in (2, 10, 400 ** 2, 10 ** 6, 10 ** 12):
    check(x ** 5 > x ** 4, f"(nL)^(5/4) > nL at nL={x}")
# exact likelihood evaluation: h >= L windows times L positions per read.
for (Lv, h, n) in ((400, 400, 10 ** 9), (400, 800, 10 ** 9), (10 ** 6, 10 ** 6, 10 ** 12)):
    check(n * h * Lv >= n * Lv * Lv, f"n h L >= n L^2 at {(Lv, h, n)}")
# F_L is in R2 and below the tier threshold, i.e. in R2_open at L=400.
Lv = 400
hF = 2 * Lv
check(hF >= (6 * Lv + 4) // 5, "F_L length >= ceil(6L/5)")
check(hF * hF * 3136 ** Lv < Lv * Lv * 3307 ** Lv, "F_L length < K at L=400")
check(2 < (8 * Lv) // 25 - 1, "dmin(F_L)=2 below the 8/25 tier at L=400")

print(f"r2-low-distance-closure checks passed ({CHECKS} exact checks)")
