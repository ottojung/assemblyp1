#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o1-s401-506.md (#506, milestone 2, leaf O1).

Standard library only. Every decision is an exact equality on integers,
Counters or Fractions; there is no floating point in any decision and no
substring test as a decision. A failing check raises immediately (block
failures are fatal) and the total number of checks is pinned at the end, so a
deleted or skipped block cannot pass silently.

Blocks:
  [A] constants at L = 400: alpha, V, C', K with minimality, K4, D, N_7 at
      C_eff = C' (pinned big integer, N_7 >= 4D, N_7 <= c_eff N*), the exact
      boundary 560 V3max L <= C', and the guard algebra 560 -> 60 -> 1/15;
  [B] the witness S_401: exact words, primitivity, bouquet structure, window
      multiset, pair balance at every lag, h, gcd, R3, (D);
  [C] the triple-arm product weight at CCC (0,1,3): e = 0, d = 1, N = 401,
      the exact Var_P and threshold, A3_ann membership;
  [D] the vertex-arm obstruction on S_401 and the two-petal vertex-count
      lemma (Theorem 5.1) on S_401 and exhaustively on B(2,3), B(2,4);
  [E] semantic mutations: each mutated datum must be rejected by the same
      predicate that accepts the true datum.
"""

import math
from collections import Counter
from fractions import Fraction

CHECKS = 0
CHECKS_PINNED = 100  # exact total; asserted at the end


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise SystemExit("FAIL: " + label)


def check_eq(got, want, label):
    check(got == want, "%s: got %r, want %r" % (label, got, want))


# ---------------------------------------------------------------- words ----


def pair_matrix(x, t):
    """M_t(x)(a,b) = #{i : x_i = a, x_{i+t} = b} for a circular word x."""
    n = len(x)
    out = {}
    for i in range(n):
        key = (x[i], x[(i + t) % n])
        out[key] = out.get(key, 0) + 1
    return out


def pattern_count(x, offsets, letters):
    n = len(x)
    return sum(
        1
        for i in range(n)
        if all(x[(i + o) % n] == a for o, a in zip(offsets, letters))
    )


def pattern_multiset(x, offsets):
    n = len(x)
    out = {}
    for i in range(n):
        key = "".join(x[(i + o) % n] for o in offsets)
        out[key] = out.get(key, 0) + 1
    return out


def vertex_multiset(x, read_len):
    """Multiset of (read_len-1)-mer vertices of a circular word, as a Counter."""
    k = read_len - 1
    if k <= 0:
        return {"": len(x)}
    doubled = x + x
    return Counter(doubled[i:i + k] for i in range(len(x)))


def vertex_balanced(S, C, read_len):
    """True iff the (read_len-1)-mer vertex marginals of S and C agree after
    normalization: T(S)(u)/|S| = T(C)(u)/|C| for every vertex u."""
    vs = vertex_multiset(S, read_len)
    vc = vertex_multiset(C, read_len)
    hs, hc = len(S), len(C)
    for u in set(vs) | set(vc):
        if vs.get(u, 0) * hc != vc.get(u, 0) * hs:
            return False
    return True


def windows(x, L):
    """Multiset of length-L circular windows of x, as a dict."""
    n = len(x)
    out = {}
    for i in range(n):
        w = "".join(x[(i + j) % n] for j in range(L))
        out[w] = out.get(w, 0) + 1
    return out


def scaled(d, k):
    return {key: k * value for key, value in d.items()}


def add_multisets(a, b):
    out = dict(a)
    for key, value in b.items():
        out[key] = out.get(key, 0) + value
    return out


def marginal_matches(x, y, r, read_length):
    """True iff x/|x| and y/|y| have equal degree-r marginals at every offset set
    A subset of [0, read_length-1] with |A| = r."""
    from itertools import combinations

    nx, ny = len(x), len(y)
    for offs in combinations(range(read_length), r):
        dx = pattern_multiset(x, offs)
        dy = pattern_multiset(y, offs)
        for key in set(dx) | set(dy):
            if dx.get(key, 0) * ny != dy.get(key, 0) * nx:
                return False
    return True


# ------------------------------------------------------------ constants ----

L = 400
CPRIME = 1252698796  # C' of the audited branch assembly
ALPHA = Fraction(59, 56)
V = Fraction(3307, 3136)
D4 = 4 ** L


def exact_ceil_sqrt_fraction(fr):
    num, den = fr.numerator, fr.denominator
    k = math.isqrt(num // den)
    while k * k * den < num:
        k += 1
    return k


def exact_ceil_fourth_root(n):
    k = math.isqrt(math.isqrt(n))
    while k ** 4 < n:
        k += 1
    while (k - 1) ** 4 >= n:
        k -= 1
    return k


K400 = exact_ceil_sqrt_fraction(L * L * V ** L)
K4_400 = max(64 * K400, exact_ceil_fourth_root(D4 * K400 * L))

C401 = "A" * 397 + "C" + "A" + "C" + "C"
W401 = "A" * 397 + "C" + "C" + "A" + "C"
M401 = 17921310237374902377966781967607865937338905871278056212439
H401 = (M401 + 1) * 401
P401 = 401

N7_C = -(-CPRIME * H401 ** 4 * 3 // L)  # N_7 at C_eff = C', B = h, u = 3

V3MAX = 9 * ALPHA ** 6 + Fraction(1, 4)


def var_triple():
    return 9 * ALPHA ** 6 / (L - 3) + Fraction(1, 4)


# ========================================================================
# [A] constants
# ========================================================================
def block_A():
    check_eq(ALPHA, Fraction(59, 56), "A1 alpha")
    check_eq(V, Fraction(3307, 3136), "A2 V")
    check_eq(K400, 16356417, "A3 K(400)")
    check_eq(
        K4_400,
        457021018860390896653427120938196211334293993428018143940742737,
        "A4 K4(400)",
    )
    check_eq(D4, 4 ** 400, "A5 D = 4^400")
    check(K400 >= 400 * V ** 200, "A6 K >= L V^{L/2}")
    check(K400 - 1 < 400 * V ** 200, "A7 K minimal")

    check_eq(
        N7_C,
        25059040955337648785385853038284890842266552964228354252530121931938311452112013309441937322243607913552692087261780210958725481345781714958756008700320184690425775057100049499479407030879788897714106086209787088297271118293589023710974720035731891200,
        "A8 N_7 at C_eff = C', B = h, u = 3",
    )
    check(N7_C * L >= CPRIME * H401 ** 4 * 3, "A9 N_7 is the ceiling")
    check((N7_C - 1) * L < CPRIME * H401 ** 4 * 3, "A10 N_7 minimal")
    check(N7_C >= 4 * D4, "A11 N_7 >= 4D")
    # c_eff N* >= 105000 C' (c_B B^4 u / L) = 2 C' B^4 u / L >= N_7
    check(Fraction(N7_C) <= Fraction(105000 * CPRIME, 52500) * H401 ** 4 * 3 / L,
          "A12 N_7 <= c_eff N*")

    # exact boundary of 560 V3max L <= C'
    check(560 * V3MAX * 178114 <= CPRIME, "A13 boundary at 178114")
    check(560 * V3MAX * 178115 > CPRIME, "A14 boundary fails at 178115")
    check(560 * V3MAX * L < CPRIME, "A15 in particular at L = 400")

    # guard algebra of the triple arm
    check_eq(Fraction(4, 60), Fraction(1, 15), "A16 per-group failure")
    check_eq(Fraction(112, 3 * 560), Fraction(1, 15), "A17 absorption algebra")
    check(Fraction(56, 225) < Fraction(1, 4), "A18 majority fraction")
    check(Fraction(1, 2 ** 10) + Fraction(1, 2 ** 7) < Fraction(1, 2 ** 3),
          "A19 soundness sum at u = 3")


# ========================================================================
# [B] the witness
# ========================================================================
def pair_balanced(C, W, lags=L):
    """M_t(C^m W) = (m+1) M_t(C) for m = 1, 2, 3 at every lag t < lags."""
    for m in (1, 2, 3):
        S = C * m + W
        for t in range(lags):
            ms = pair_matrix(S, t)
            mc = pair_matrix(C, t)
            for key in set(ms) | set(mc):
                if ms.get(key, 0) != (m + 1) * mc.get(key, 0):
                    return False
    return True


def block_B():
    check_eq(len(C401), 401, "B1 |C|")
    check_eq(len(W401), 401, "B2 |W|")
    check_eq(C401, "A" * 397 + "C" + "A" + "C" + "C", "B3 C letters")
    check_eq(W401, "A" * 397 + "C" + "C" + "A" + "C", "B4 W letters")
    check(all(C401[i:] + C401[:i] != C401 for i in range(1, 401)), "B5 C primitive")
    check(all(W401[i:] + W401[:i] != W401 for i in range(1, 401)), "B6 W primitive")
    check(all(W401 != C401[i:] + C401[:i] for i in range(401)),
          "B7 W not a rotation of C")

    S1 = C401 + W401
    check_eq(len(S1), 802, "B8 |CW|")
    check(pair_balanced(C401, W401), "B9 pair balance at every lag, m = 1, 2, 3")

    wm = windows(S1, L)
    check_eq(len(wm), 802, "B10 all 802 windows distinct at m = 1")
    check(all(v == 1 for v in wm.values()), "B11 window multiplicities one")
    vertices = {}
    for w in wm:
        pre, suf = w[:-1], w[1:]
        vertices.setdefault(pre, [0, 0])
        vertices[pre][1] += 1  # in
        vertices.setdefault(suf, [0, 0])
        vertices[suf][0] += 1  # out
    check_eq(len(vertices), 801, "B12 801 vertices")
    deg2 = [v for v, (o, i) in vertices.items() if (o, i) == (2, 2)]
    check_eq(len(deg2), 1, "B13 exactly one branching vertex")
    check(all(vertices[v] == [1, 1] for v in vertices if v != deg2[0]),
          "B14 all other degrees one")
    check(all(o == i for o, i in vertices.values()), "B15 in = out everywhere")

    cw = windows(C401, L)
    yw = {}
    for w, k in wm.items():
        rest = k - cw.get(w, 0)
        if rest:
            yw[w] = rest
    check_eq(len(cw), 401, "B16 C windows")
    check_eq(len(yw), 401, "B17 Y windows")
    vx = set(w[:-1] for w in cw) | set(w[1:] for w in cw)
    vy = set(w[:-1] for w in yw) | set(w[1:] for w in yw)
    check_eq(len(vx), 401, "B18 V(X) size")
    check_eq(len(vy), 401, "B19 V(Y) size")
    check_eq(len(vx & vy), 1, "B20 X, Y share exactly one vertex")
    check_eq(vx & vy, set(deg2), "B21 shared vertex is the branching one")

    for m in (2, 3):
        sm = C401 * m + W401
        wsm = windows(sm, L)
        want = add_multisets(scaled(cw, m), yw)
        check_eq(wsm, want, "B22 window multiset at m=%d" % m)
        check_eq(sum(wsm.values()), (m + 1) * 401, "B23 mass at m=%d" % m)

    check_eq(H401 % 401, 0, "B24 h multiple of p")
    check_eq((M401 + 1) * 401, H401, "B25 explicit h")
    check(H401 >= K400, "B26 h >= K")
    check(H401 < K4_400, "B27 h < K4")
    check(H401 ** 4 >= L * D4, "B28 h^4 >= L D")
    check_eq(math.gcd(401, H401 - M401 * 401), 401, "B29 gcd(p,h-mp) = 401")


# ========================================================================
# [C] the triple-arm product weight
# ========================================================================
OFFS = (0, 1, 3)
LETTERS = "CCC"


def block_C():
    e = pattern_count(C401, OFFS, LETTERS)
    check_eq(e, 0, "C1 e(CCC) = 0")
    d1 = pattern_count(C401 + W401, OFFS, LETTERS)
    check_eq(d1, 1, "C2 d^(1) = 1 in CW")
    for m in (1, 2, 3):
        S = C401 * m + W401
        d = pattern_count(S, OFFS, LETTERS)
        check_eq(d, d1 + (m - 1) * e, "C3 insertion identity at m=%d" % m)
        check_eq(d, 1, "C4 d = 1 at m=%d" % m)
        check_eq(abs(401 * d - e * len(S)), 401, "C5 N_P = 401 at m=%d" % m)

    var_p = var_triple()
    check_eq(var_p, Fraction(3440592013777, 12243868844032), "C6 exact Var_P")
    threshold = 560 * var_p * L / CPRIME
    check_eq(
        threshold,
        Fraction(430074001722125, 8559084687109820416),
        "C7 exact threshold",
    )
    check(threshold < 1, "C8 threshold < 1")
    check(Fraction(401 ** 2) >= threshold, "C9 N_P^2 >= threshold")
    check(e == 0 and d1 >= 1 and Fraction(401 ** 2) >= threshold,
          "C10 S_401 in A3_ann")


# ========================================================================
# [D] the vertex arm on S_401 and the two-petal vertex-count lemma
# ========================================================================
def vertex_numerators(S, C, read_len):
    """N_u = |p d_h(u) - e h| for the vertex patterns u of C."""
    p = len(C)
    h = len(S)
    vc = vertex_multiset(C, read_len)
    vs = vertex_multiset(S, read_len)
    return {u: abs(p * vs.get(u, 0) - e * h) for u, e in vc.items()}


def simple_cycles(K, maxlen):
    """All simple cycles of the binary de Bruijn graph B(2,K) of length <= maxlen,
    as vertex tuples in cyclic order, one per rotation."""
    seen = set()
    out = []
    for n in range(1, maxlen + 1):
        for x in range(2 ** n):
            word = "".join(str((x >> (n - 1 - i)) & 1) for i in range(n))
            vs = tuple("".join(word[(i + j) % n] for j in range(K)) for i in range(n))
            if len(set(vs)) != n:
                continue  # repeated vertex: not simple
            # canonical rotation: all vertices are distinct, anchor the minimum
            idx = vs.index(min(vs))
            rot = vs[idx:] + vs[:idx]
            if rot in seen:
                continue
            seen.add(rot)
            out.append(rot)
    return out


def cycle_word(vertices):
    return "".join(v[0] for v in vertices)


def rotate_to(vertices, target):
    n = len(vertices)
    for i in range(n):
        if vertices[i] == target:
            return vertices[i:] + vertices[:i]
    return None


def two_petal_check(m, m2, xv, yv, read_len):
    """Build the two-petal Euler circuit at a shared vertex and test balance at
    degree read_len-1. Returns (built, balanced)."""
    shared = set(xv) & set(yv)
    if not shared:
        return False, None
    u = min(shared)
    xs = rotate_to(list(xv), u)
    ys = rotate_to(list(yv), u)
    seq = xs * m + ys * m2
    S = "".join(v[0] for v in seq)
    want = {}
    for v in seq:
        want[v] = want.get(v, 0) + 1
    if vertex_multiset(S, read_len) != want:
        raise SystemExit("FAIL: D construction of the two-petal word")
    return True, vertex_balanced(S, cycle_word(xv), read_len)


def block_D():
    # --- the vertex arm on S_401 ------------------------------------------
    S3 = C401 * 3 + W401
    nums = vertex_numerators(S3, C401, L)
    check_eq(len(nums), 401, "D1 401 vertex patterns")
    check_eq(sorted(set(nums.values())), [0, 401], "D2 vertex numerators 0/401")
    check_eq(sum(1 for v in nums.values() if v == 0), 1, "D3 one zero (shared)")
    check_eq(sum(1 for v in nums.values() if v == 401), 400, "D4 400 private at 401")
    var_vertex = (L - 1) ** 2 * ALPHA ** (2 * (L - 1)) / 2 + Fraction(1, 4)
    threshold = 560 * var_vertex * L / CPRIME
    need = math.isqrt(threshold.numerator // threshold.denominator)
    while need * need * threshold.denominator < threshold.numerator:
        need += 1
    check_eq(need, 4164745301, "D5 vertex threshold needs N >= 4164745301")
    check(max(nums.values()) < need, "D6 vertex numerators below the boundary")

    # --- S_401 is two-petal and r0 = 3 ------------------------------------
    cw = windows(C401, L)
    wm = windows(C401 + W401, L)
    yw = {w: k - cw.get(w, 0) for w, k in wm.items() if k - cw.get(w, 0)}
    vx = set(w[:-1] for w in cw) | set(w[1:] for w in cw)
    vy = set(w[:-1] for w in yw) | set(w[1:] for w in yw)
    extra = vy - vx
    check_eq(len(extra), 400, "D7 400 Y-only vertices")
    vm = vertex_multiset(C401 + W401, L)
    check(all(vm[u] == 1 for u in extra), "D8 Y-only vertex count 1 in S")
    check(all(vertex_multiset(C401, L).get(u, 0) == 0 for u in extra),
          "D9 Y-only vertex count 0 in C")
    # (L-1)-balance is the single vertex offset set; degree 2 is pair balance
    # (A = (0,t) is M_t); degree 3 is separated by the CCC triple.
    check(not vertex_balanced(C401 + W401, C401, L),
          "D10 S_401 not (L-1)-balanced")
    check(pair_balanced(C401, W401), "D11 S_401 pair-balanced")
    e_tri = pattern_count(C401, OFFS, LETTERS)
    d_tri = pattern_count(C401 + W401, OFFS, LETTERS)
    check(d_tri * 401 != e_tri * 802, "D12 CCC triple separates")
    r0 = 3 if (pair_balanced(C401, W401) and d_tri * 401 != e_tri * 802) else None
    check_eq(r0, 3, "D13 r0(S_401) = 3 <= L-1")

    # --- exhaustive two-petal checks on B(2,3) (L=4) and B(2,4) (L=5) -----
    expected_cycles = {4: 19, 5: 179}
    for LL, K, maxlen in ((4, 3, 2 ** 3), (5, 4, 2 ** 4)):
        cycles = simple_cycles(K, maxlen)
        check_eq(len(cycles), expected_cycles[LL],
                 "D14 simple cycles of B(2,%d) at L=%d" % (K, LL))
        vsets = [set(c) for c in cycles]
        checked = 0
        balanced = 0
        for i in range(len(cycles)):
            for j in range(len(cycles)):
                if i == j or not (vsets[i] & vsets[j]):
                    continue
                xv, yv = cycles[i], cycles[j]
                if vsets[j] <= vsets[i]:
                    continue
                for m, m2 in ((1, 1), (2, 1), (1, 2)):
                    built, bal = two_petal_check(m, m2, xv, yv, LL)
                    if built:
                        checked += 1
                        if bal:
                            balanced += 1
        check_eq(checked, {4: 555, 5: 67467}[LL],
                 "D15 exact checked pairs at L=%d" % LL)
        check_eq(balanced, 0, "D16 no balanced two-petal pair at L=%d" % LL)


# ========================================================================
# [E] semantic mutations
# ========================================================================
def mutate_word(word, position, letter):
    return word[:position] + letter + word[position + 1:]


def block_E():
    # E1: one mutated letter of C breaks pair balance
    bad = mutate_word(C401, 397, "A")
    check(bad != C401, "E1a mutation changes the word")
    check(pair_balanced(C401, W401), "E1b true datum accepted")
    check(not pair_balanced(bad, W401), "E1c mutated C rejected by pair balance")

    # E2: a mutated triple offset breaks the (e, d) certificate
    def certificate(offsets):
        e = pattern_count(C401, offsets, LETTERS)
        d = pattern_count(C401 + W401, offsets, LETTERS)
        return e == 0 and d == 1 and abs(401 * d - e * 802) == 401

    check(certificate(OFFS), "E2a true triple accepted")
    check(not certificate((0, 1, 2)), "E2b mutated offset (0,1,2) rejected")

    # E3: a mutated letter pattern is not the annihilating certificate
    e_aac = pattern_count(C401, OFFS, "AAC")
    d_aac = pattern_count(C401 + W401, OFFS, "AAC")
    check(not (e_aac == 0 and d_aac == 1 and abs(401 * d_aac - e_aac * 802) == 401),
          "E3 mutated pattern AAC rejected")

    # E4: a mutated vertex set changes the shared-vertex count
    cw = windows(C401, L)
    yw = {w: k - cw.get(w, 0) for w, k in windows(C401 + W401, L).items()
          if k - cw.get(w, 0)}
    vx = set(w[:-1] for w in cw) | set(w[1:] for w in cw)
    vy = set(w[:-1] for w in yw) | set(w[1:] for w in yw)
    check_eq(len(vx & vy), 1, "E4a true shared count is one")
    vx_bad = set(vx)
    vx_bad.add(min(vy - vx))
    check(len(vx_bad & vy) != 1, "E4b mutated vertex set rejected")

    # E5: a mutated vertex count breaks the separation certificate
    u = min(vy - vx)
    vm = vertex_multiset(C401 + W401, L)
    vc = vertex_multiset(C401, L)

    def separates(vm_, vc_, u_):
        return vm_.get(u_, 0) > 0 and vc_.get(u_, 0) == 0

    check(separates(vm, vc, u), "E5a true counts separate")
    vm_bad = dict(vm)
    vm_bad[u] = 0
    check(not separates(vm_bad, vc, u), "E5b mutated count rejected")

    # E6: the V3max boundary is exact
    def boundary_ok(x):
        return 560 * V3MAX * x <= CPRIME

    check(boundary_ok(178114), "E6a true boundary accepted")
    check(not boundary_ok(178115), "E6b mutated boundary rejected")

    # E7: the worst-span threshold at the exact V3max boundary
    check(Fraction(1) >= 560 * V3MAX * 178114 / CPRIME,
          "E7a at 178114 even the smallest nonzero numerator passes")
    check(Fraction(1) < 560 * V3MAX * 178115 / CPRIME,
          "E7b at 178115 the smallest nonzero numerator is rejected")


# ========================================================================
def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    check_eq(CHECKS + 1, CHECKS_PINNED, "pinned check total")
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
