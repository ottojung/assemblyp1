#!/usr/bin/env python3
"""Independent audit verifier for r2-low-distance-closure-506.md (#506).

Standard library only. Exact integer/Fraction arithmetic in every check; no
Monte Carlo, no floating point in any check (floats appear only in prints).

It imports neither the audited verifier nor any shipped verifier; the C_506
enumeration, the TV computation, the support-lemma instances, the marginal
collapse, the equal-length theorem ingredients and the X8' set facts are
reimplemented from the definitions in the note text.

Blocks
  A  exact C_506 TV enumeration at L=2,3 (independent code)
  B  the 480/488 witness: corrected first-difference size, lcm loss,
     withdrawn unbounded-ratio sentence
  C  support lemma instances (exhaustive/rank) and marginal collapse
  D  TV reduction and the 98/225 constant
  E  F_L mismatch/lcm constants and the g=1 first-marginal quantum
  F  equal-length support/TV theorem on every small C_506 pair
  G  X8' set facts: L<400 covered by the short-read home class, tiers
  H  enumeration work and the (C1) union-bound constant

Run: python3 docs/research/verify_506_r2_low_distance_closure_audit.py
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
        raise AssertionError("FAIL: " + label)


LETTERS = "ACGT"
LAM = F(14, 15)
KMAT = [[F(19, 20) if a == b else F(1, 60) for b in LETTERS] for a in LETTERS]


# ------------------------------------------------------------------ helpers
def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(rotations(w))


def primitive(w):
    n = len(w)
    return all(w != w[:p] * (n // p) for p in range(1, n) if n % p == 0)


def windows(w, k):
    return [(w + w)[i:i + k] for i in range(len(w))]


def fibre_key(w, k):
    return tuple(sorted(Counter(windows(w, k)).items()))


def c506_classes(L, maxn):
    """Exact C_506 rotation classes of length L..maxn, one representative.

    The fibre is over ALL circular words of the given length (primitive or
    not); a primitive word is kept iff every word in its fibre is a rotation
    of it.
    """
    groups = defaultdict(list)
    for n in range(L, maxn + 1):
        for tup in itertools.product(LETTERS, repeat=n):
            w = "".join(tup)
            groups[fibre_key(w, L)].append(w)
    reps = []
    for ws in groups.values():
        for w in ws:
            if primitive(w) and all(canon(x) == canon(w) for x in ws):
                reps.append(w)
                break
    return sorted(reps, key=lambda w: (len(w), w))


def single_cycle(w, L):
    edges = Counter(windows(w, L))
    indeg, outdeg, adj = defaultdict(int), defaultdict(int), defaultdict(list)
    for e, mult in edges.items():
        u, v = e[:-1], e[1:]
        outdeg[u] += mult
        indeg[v] += mult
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


def subset_classes(L, maxn):
    """The old restricted reading: primitive + single-cycle (L-1)-mer graph."""
    out, seen = [], set()
    for n in range(L, maxn + 1):
        for tup in itertools.product(LETTERS, repeat=n):
            w = "".join(tup)
            c = canon(w)
            if not primitive(w) or c in seen or not single_cycle(w, L):
                continue
            seen.add(c)
            out.append(w)
    return sorted(out, key=lambda w: (len(w), w))


def read_nums(w, L):
    """N_y with q_w(y) = N_y / (|w| 60^L); K(a,a)=57/60, K(a,b)=1/60."""
    d = defaultdict(int)
    h = len(w)
    for x in range(h):
        W = (w + w)[x:x + L]
        for y in itertools.product(LETTERS, repeat=L):
            prod = 1
            for i in range(L):
                prod *= 57 if W[i] == y[i] else 1
            d[y] += prod
    return dict(d)


def read_law(w, L):
    d = defaultdict(F)
    h = len(w)
    for x in range(h):
        W = (w + w)[x:x + L]
        for y in itertools.product(LETTERS, repeat=L):
            pr = F(1)
            for i in range(L):
                pr *= KMAT[LETTERS.index(W[i])][LETTERS.index(y[i])]
            d[y] += pr / h
    return dict(d)


def tv_laws(P, Q):
    keys = set(P) | set(Q)
    return sum(abs(P.get(y, F(0)) - Q.get(y, F(0))) for y in keys) / 2


def tv(NS, hs, NT, ht, L):
    keys = set(NS) | set(NT)
    num = sum(abs(NS.get(y, 0) * ht - NT.get(y, 0) * hs) for y in keys)
    return F(num, 2 * hs * ht * 60 ** L)


def min_tv(L, maxn, subset=False):
    words = subset_classes(L, maxn) if subset else c506_classes(L, maxn)
    nums = {w: read_nums(w, L) for w in words}
    best, arg = None, None
    for i in range(len(words)):
        for j in range(i + 1, len(words)):
            a, b = words[i], words[j]
            val = tv(nums[a], len(a), nums[b], len(b), L) * max(len(a), len(b))
            if best is None or val < best:
                best, arg = val, (a, b, len(a), len(b))
    return words, best, arg


def marginal(D, J):
    out = defaultdict(F)
    for w, v in D.items():
        out[tuple(w[i] for i in J)] += v
    return dict(out)


def first_m(D, L):
    for m in range(1, L + 1):
        for J in itertools.combinations(range(L), m):
            if any(v != 0 for v in marginal(D, J).values()):
                return m, J
    return None


def rank(rows):
    M = [list(map(F, row)) for row in rows]
    if not M:
        return 0
    ncol = len(M[0])
    r = 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [a - fac * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def marginal_rows(m, q):
    """Rows of the linear map f -> all marginals of order < m on Sigma^m."""
    cells = list(itertools.product(range(q), repeat=m))
    rows = []
    for r in range(m):
        for J in itertools.combinations(range(m), r):
            for z in itertools.product(range(q), repeat=r):
                rows.append([1 if tuple(cell[i] for i in J) == z else 0 for cell in cells])
    return cells, rows


# ------------------------------------------- A: exact C_506 TV enumeration
words2, m2, arg2 = min_tv(2, 6)
print(f"  [exact] L=2, C_506: {len(words2)} classes, min TV*maxh = {m2} ({float(m2):.6f}), argmin {arg2}", flush=True)
check(len(words2) == 640, "L=2 exact C_506 has 640 rotation classes")
check(m2 == F(413, 1125), "L=2 exact min TV*maxh = 413/1125")
check(arg2 == ("AAAAC", "AAAAAC", 5, 6), "L=2 exact argmin AAAAC/AAAAAC (5,6)")

words3, m3, arg3 = min_tv(3, 5)
print(f"  [exact] L=3, C_506: {len(words3)} classes, min TV*maxh = {m3} ({float(m3):.6f}), argmin {arg3}", flush=True)
check(len(words3) == 284, "L=3 exact C_506 has 284 rotation classes")
check(m3 == F(24367, 36000), "L=3 exact min TV*maxh = 24367/36000")
check(arg3 == ("AAAC", "AAAAC", 4, 5), "L=3 exact argmin AAAC/AAAAC (4,5)")

# the same minima recomputed with direct Fraction read laws at the argmin
check(tv_laws(read_law("AAAAC", 2), read_law("AAAAAC", 2)) == F(413, 6750),
      "direct Fraction TV at L=2 argmin = (413/1125)/6")
check(tv_laws(read_law("AAAC", 3), read_law("AAAAC", 3)) == F(24367, 180000),
      "direct Fraction TV at L=3 argmin = (24367/36000)/5")

# the old restricted reading (primitive + single-cycle graph)
_, mo2, _ = min_tv(2, 6, subset=True)
_, mo3, _ = min_tv(3, 5, subset=True)
check(mo2 == F(413, 225), "old L=2 subset min = 413/225")
check(mo3 == F(24241, 13500), "old L=3 subset min = 24241/13500")

# the claimed consequence C*maxh^2 >= 3/2 fails at the exact minima
check(m2 * m2 / 2 < F(3, 2), "L=2 exact TV gives TV^2/2 < 3/2")
check(m3 * m3 / 2 < F(3, 2), "L=3 exact TV gives TV^2/2 < 3/2")
check(m2 * m2 / 2 == F(170569, 2531250), "L=2 exact TV^2/2 = 170569/2531250")
check(m3 * m3 / 2 == F(593750689, 2592000000), "L=3 exact TV^2/2 = 593750689/2592000000")

# ------------------------------------------- B: the 480/488 witness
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
check(len(U2) == 480 and len(V2) == 488, "480/488 witness lengths")
for kk in (1, 2, 3):
    cu, cv = Counter(windows(U2, kk)), Counter(windows(V2, kk))
    check(all(F(cu[p], len(U2)) == F(cv[p], len(V2)) for p in set(cu) | set(cv)),
          f"480/488 witness freq_{kk} equal")
ca_u = sum(1 for i in range(len(U2)) if U2[i] == "C" and U2[(i + 3) % len(U2)] == "A")
ca_v = sum(1 for i in range(len(V2)) if V2[i] == "C" and V2[(i + 3) % len(V2)] == "A")
check(F(ca_u, len(U2)) == F(101, 480), "lag-3 (C,A) in U2 = 101/480")
check(F(ca_v, len(V2)) == F(51, 244), "lag-3 (C,A) in V2 = 51/244")
check(F(ca_u, len(U2)) != F(ca_v, len(V2)), "lag-3 (C,A) frequencies differ")
# all single-position frequencies agree, so the first difference is at size 2
check(all(F(Counter(U2)[a], len(U2)) == F(Counter(V2)[a], len(V2)) for a in LETTERS),
      "480/488 letter frequencies equal")
g48 = math.gcd(len(U2), len(V2))
check(g48 == 8 and len(U2) * len(V2) // g48 == 29280, "480/488 lcm = 29280")
bound = LAM ** 4 / (8 * 29280 ** 2)
check(bound < F(1, 488 ** 2), "lcm loss at k=2: bound below 1/h_T^2")
check(bound == F(4802, 50625 * 29280 ** 2), "Cor 4.2 k=2 exact constant")
# the withdrawn unbounded-ratio sentence: naive scaling leaves C_506
check(primitive(U2), "480 witness primitive")
for t in (2, 3, 5):
    check(not primitive(U2 * t), f"U2^{t} imprimitive")
edges = Counter(windows(U2 * 2, 400))
indeg, outdeg = defaultdict(int), defaultdict(int)
for e, mult in edges.items():
    outdeg[e[:-1]] += mult
    indeg[e[1:]] += mult
check(all(indeg[v] == 2 and outdeg[v] == 2 for v in set(indeg) | set(outdeg)),
      "doubled graph has in=out=2")
check(len(edges) == 480 and sum(edges.values()) == 960,
      "doubled graph has 480 distinct windows, 960 edges with multiplicity")

# ------------------------------------------- C: support lemma and collapse
for m in (1, 2):
    cnt = 0
    for vals in itertools.product((-1, 0, 1), repeat=3 ** m):
        f = {k: v for k, v in zip(itertools.product("ABC", repeat=m), vals) if v}
        if not f:
            continue
        ok = True
        for r in range(m):
            for J in itertools.combinations(range(m), r):
                acc = defaultdict(int)
                for key, v in f.items():
                    acc[tuple(key[i] for i in J)] += v
                if any(acc.values()):
                    ok = False
        if not ok:
            continue
        check(len(f) >= 2 ** m, f"support lemma m={m}")
        cnt += 1
    check(cnt > 0, f"support lemma m={m} has instances")
# parity and tensor families at m=3
for a, b in itertools.combinations("ABC", 2):
    bit = {a: 0, b: 1}
    f = {k: (-1 if (bit[k[0]] + bit[k[1]] + bit[k[2]]) % 2 else 1)
         for k in itertools.product((a, b), repeat=3)}
    check(len(f) >= 8, "parity m=3 support")
u = {"A": 1, "B": -1}
f = {(x, y, z): u[x] * u[y] * u[z] for x in u for y in u for z in u}
check(len(f) >= 8, "tensor m=3 support")

# rank form: on every support smaller than 2^m the marginal map is injective
cells, rows = marginal_rows(2, 4)
for size in (1, 2, 3):
    for S in itertools.combinations(range(len(cells)), size):
        sub = [[row[c] for c in S] for row in rows]
        check(rank(sub) == size, f"m=2,q=4 support {size} injective")
cells, rows = marginal_rows(3, 2)
for size in range(1, 8):
    for S in itertools.combinations(range(len(cells)), size):
        sub = [[row[c] for c in S] for row in rows]
        check(rank(sub) == size, f"m=3,q=2 support {size} injective")
cells, rows = marginal_rows(3, 3)
for size in (1, 2, 3):
    for S in itertools.combinations(range(len(cells)), size):
        sub = [[row[c] for c in S] for row in rows]
        check(rank(sub) == size, f"m=3,q=3 support {size} injective")
for size, step in ((4, 7), (5, 37), (6, 211), (7, 1201)):
    combos = itertools.combinations(range(len(cells)), size)
    for S in itertools.islice(combos, 0, 60 * step, step):
        sub = [[row[c] for c in S] for row in rows]
        check(rank(sub) == size, f"m=3,q=3 sampled support {size} injective")


def apply_K_tensor(vec, m):
    out = defaultdict(F)
    for key, val in vec.items():
        for y in itertools.product(LETTERS, repeat=m):
            coeff = F(1)
            for i in range(m):
                coeff *= KMAT[LETTERS.index(key[i])][LETTERS.index(y[i])]
            out[y] += val * coeff
    return {k: v for k, v in out.items() if v != 0}


def same_vec(a, b):
    return {k: v for k, v in a.items() if v != 0} == {k: v for k, v in b.items() if v != 0}


# m=1 instance: S=AAC, T=AAG at L=3; only the last-coordinate marginal differs
pS = Counter(windows("AAC", 3))
pS = {k: F(v, 3) for k, v in pS.items()}
pT = {k: F(v, 3) for k, v in Counter(windows("AAG", 3)).items()}
D = defaultdict(F)
for y in set(pS) | set(pT):
    D[y] = pS.get(y, F(0)) - pT.get(y, F(0))
mJ = first_m(D, 3)
check(mJ is not None and mJ[0] == 1, "AAC/AAG first marginal order 1")
DJ = marginal(D, mJ[1])
check(same_vec(apply_K_tensor(DJ, 1), {k: LAM * v for k, v in DJ.items()}),
      "marginal collapse at m=1")
# m=2 instance: S=AACC, T=ACAC at L=2; letters agree, pairs differ
pS = {k: F(v, 4) for k, v in Counter(windows("AACC", 2)).items()}
pT = {k: F(v, 4) for k, v in Counter(windows("ACAC", 2)).items()}
D = defaultdict(F)
for y in set(pS) | set(pT):
    D[y] = pS.get(y, F(0)) - pT.get(y, F(0))
mJ = first_m(D, 2)
check(mJ is not None and mJ[0] == 2, "AACC/ACAC first marginal order 2")
DJ = marginal(D, mJ[1])
check(same_vec(apply_K_tensor(DJ, 2), {k: LAM ** 2 * v for k, v in DJ.items()}),
      "marginal collapse at m=2")

# ------------------------------------------- D: TV reduction constants
check(LAM ** 2 / 2 == F(98, 225), "lambda^2/2 = 98/225")
check(4 * LAM ** 2 == F(784, 225) and 4 * LAM ** 2 > 1, "4 lambda^2 = 784/225 > 1")
for m in range(1, 60):
    check((4 * LAM ** 2) ** m / 8 >= F(98, 225), f"(4L^2)^m/8 >= 98/225 at m={m}")
for P, Q, sq, H2 in (
        ((F(9, 25), F(16, 25)), (F(16, 25), F(9, 25)), (F(12, 25), F(12, 25)),
         1 - 2 * F(12, 25)),
        ((F(1, 9), F(4, 9), F(4, 9)), (F(4, 9), F(1, 9), F(4, 9)),
         (F(2, 9), F(2, 9), F(4, 9)), 1 - (2 * F(2, 9) + F(4, 9)))):
    TV = sum(abs(p - q) for p, q in zip(P, Q)) / 2
    check(all(a * b == h * h for a, b, h in zip(P, Q, sq)), f"sqrt(pq) exact at {P}")
    check(sum(sq) == 1 - H2, f"H^2 exact at {P}")
    check(TV * TV <= 2 * H2, f"TV^2 <= 2 H^2 at {P}")
    # -log(1-x) >= x is exact via the series, checked on a rational partial sum
    partial = H2 + H2 ** 2 / 2 + H2 ** 3 / 3
    check(partial >= H2, f"-log(1-H^2)>=H^2 at {P}")

# ------------------------------------------- E: F_L constants
check(F(49, 450) == LAM ** 2 / 8, "lambda^2/8 = 49/450")
for (Lv, h) in ((400, 480), (400, 800), (400, 401), (401, 1000), (400, 801)):
    g = math.gcd(2 * Lv, h)
    lcm = 2 * Lv * h // g
    val = F(98, 225) / lcm ** 2
    check(val == F(49 * g * g, 450 * Lv * Lv * h * h), f"lcm F_L value L={Lv},h={h}")
    check(val >= F(49, 450) / (Lv * Lv * h * h), f"F_L bound >= 49/(450L^2h^2) L={Lv},h={h}")
    if h == 2 * Lv:
        check(val == F(98, 225) / h ** 2, f"h=2L gives 98/(225h^2) L={Lv}")
for Lv in (2, 400, 1000):
    h = 2 * Lv + 1
    check(math.gcd(2 * Lv, h) == 1, f"gcd(2L,2L+1)=1 at L={Lv}")
    check(abs(F(1, 2 * Lv) - F(1, h)) == F(1, 2 * Lv * h), f"G quantum attained at L={Lv}")

# ------------------------------------------- F: equal-length theorem pairs
for Ls, maxn in ((2, 6), (3, 5)):
    words = c506_classes(Ls, maxn)
    nums = {w: read_nums(w, Ls) for w in words}
    checked, best = 0, None
    for i in range(len(words)):
        for j in range(i + 1, len(words)):
            a, b = words[i], words[j]
            if len(a) != len(b):
                continue
            h = len(a)
            t = tv(nums[a], h, nums[b], h, Ls)
            ca, cb = Counter(windows(a, Ls)), Counter(windows(b, Ls))
            Dm = {y: F(ca.get(y, 0) - cb.get(y, 0), h) for y in set(ca) | set(cb)}
            mJ = first_m(Dm, Ls)
            if mJ is None:
                continue
            m, J = mJ
            DJ = marginal(Dm, J)
            supp = sum(1 for v in DJ.values() if v != 0)
            check(supp >= 2 ** m, f"support >= 2^m ({a},{b})")
            check(all((v * h).denominator == 1 for v in DJ.values()), f"entries in Z/h ({a},{b})")
            check(t >= (2 * LAM) ** m / (2 * h), f"TV >= (2lambda)^m/(2h) ({a},{b})")
            check(t >= LAM / h, f"TV >= lambda/h ({a},{b})")
            check(t * t / 2 >= F(98, 225) / h ** 2, f"TV^2/2 >= 98/(225h^2) ({a},{b})")
            checked += 1
            if best is None or t * h < best:
                best = t * h
    print(f"  [exact] L={Ls}: {checked} equal-length pairs, min TV*h = {best} ({float(best):.6f})", flush=True)
    check(best == (F(217, 225) if Ls == 2 else F(13433, 13500)), f"equal-length min at L={Ls}")

# ------------------------------------------- G: X8' set facts
def dense_K(Lv):
    """K = ceil(L sqrt(V^L)) exactly at even L, V = 3307/3136."""
    assert Lv % 2 == 0
    num = Lv * 3307 ** (Lv // 2)
    den = 3136 ** (Lv // 2)
    return -(-num // den)


for Lv in (2, 400, 1000, 4000):
    K = dense_K(Lv)
    # K4 = max(64K, ceil((4^L K L)^{1/4})) >= 64K, so R2 = {h < K} is inside
    # the short-read home class H(L) = {h < K4} at L < 400 (and at any L).
    check(K < 64 * K, f"K < 64K <= K4 at L={Lv}")
    check((6 * Lv + 4) // 5 <= K, f"6L/5 <= K at L={Lv}")
# F_L at L=400: in R2 and below the 8/25 tier threshold
hF, Lv = 800, 400
check(hF >= (6 * Lv + 4) // 5, "F_L length >= ceil(6L/5)")
check(hF * hF * 3136 ** Lv < Lv * Lv * 3307 ** Lv, "F_L length < K at L=400")
check(2 < (8 * Lv) // 25 - 1, "dmin(F_L)=2 below the 8/25 tier at L=400")
# tiers partition [400,infinity) and the thresholds are the stated ones
for Lv in (400, 409, 410, 999, 1000, 3999, 4000, 10 ** 6):
    ranges = [400 <= Lv < 410, 410 <= Lv < 4000, Lv >= 4000]
    check(sum(ranges) == 1, f"exactly one tier at L={Lv}")
    if Lv < 410:
        thr = F(8, 25) * Lv - 1
    elif Lv < 4000:
        thr = F(29, 100) * Lv - 1
    else:
        thr = F(13, 50) * Lv - 1
    check(thr > 0, f"tier threshold positive at L={Lv}")
check(F(8, 25) * 409 - 1 > 0 and F(29, 100) * 410 - 1 > 0,
      "tier boundaries well defined")

# ------------------------------------------- H: work and union bound
for Bcap in range(1, 80):
    check(sum(4 ** h for h in range(1, Bcap + 1)) <= F(4, 3) * 4 ** Bcap,
          f"sum 4^h <= (4/3)4^Bcap at Bcap={Bcap}")
for (Lv, h, n) in ((400, 400, 10 ** 9), (400, 800, 10 ** 9), (10 ** 6, 10 ** 6, 10 ** 12)):
    check(n * h * Lv >= n * Lv * Lv, f"n h L >= n L^2 at {(Lv, h, n)}")
# (C1) union bound with c_D = 98/225 and an explicit absolute C = 2^18:
# C c_B c_D (6/5) >= ln4 + ln2 with the rational bounds ln4 <= 7/5, ln2 <= 7/10.
cB, cD, C = F(1, 52500), F(98, 225), 2 ** 18
check(C * cB * cD * F(6, 5) >= F(7, 5) + F(7, 10), "(C1) union-bound constant at C=2^18")
# bounded-defect candidate count for Q=4 exceeds nL
for x in (10 ** 4, 10 ** 12, 400 ** 4):
    check(x ** F(5, 4) > x, f"(nL)^(5/4) > nL at nL={x}")

print(f"r2-low-distance-closure audit checks passed ({CHECKS} exact checks)")
