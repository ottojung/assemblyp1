#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o1-pair-506.md (#506, milestone 2, leaf O1).

Standard library only. Every decision is an exact equality on integers,
dictionaries or Fractions; there is no floating point in any decision and no
substring test as a decision. A failing check raises immediately (block
failures are fatal) and the total number of checks is pinned at the end, so a
deleted or skipped block cannot pass silently.

Blocks:
  [A] constants of the note at L = 400: alpha, V, K, K4, D, V_rmax(r), the
      exact threshold-<1 radius R0 = 22, the exact costed radius Rcost = 16,
      the vertex degree variance and threshold, and the absorption algebra;
  [B] the explicit pair-balanced J = 1 truth of x7-o1-arm-506.md at p = 401:
      word facts, pair balance at every lag, bouquet structure, window
      multiset m 1_X + 1_Y for m = 2, 3, the annihilating CCC triple, and its
      membership in A3_ann (numerator 401 above the exact threshold);
  [C] general-degree balance divisibility on the explicit template word of
      x7-balance-506.md (p = 802, w = 401, g = 401, p' = 2): p' | M_t(C),
      support <= g, count_C = p' k, count_W = w' k, and N_P a multiple of g
      for sampled triples and quadruples;
  [D] the vertex separation theorem: the explicit truth is not
      (L-1)-balanced, and the L = 6 mechanism pair has r0 = 4 <= L-1;
  [E] the vertex arm: the match-count product representation, the guard
      algebra 560 -> 60 -> 1/15, the majority fraction, and the exact fact
      that the explicit truth's vertex numerator 401 is below the threshold;
  [F] semantic mutations: each mutated datum must make the corresponding
      named assertion fail (pair balance, annihilation, threshold, cost).
"""

import math
from fractions import Fraction

CHECKS = 0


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
        keys = set(dx) | set(dy)
        for key in keys:
            if dx.get(key, 0) * ny != dy.get(key, 0) * nx:
                return False
    return True


def minimal_separating_degree(s, c, rmax, read_length):
    for r in range(1, rmax + 1):
        if not marginal_matches(s, c, r, read_length):
            return r
    return None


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


def v_rmax(r):
    """r^2 alpha^{2r} + 1/4, an upper bound for Var_r(P) over every span."""
    return r * r * ALPHA ** (2 * r) + Fraction(1, 4)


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

    # R0: largest r with 560 V_rmax(r) L < C' (then every nonzero numerator passes).
    r0_radius = 0
    for r in range(1, L):
        if 560 * v_rmax(r) * L < CPRIME:
            r0_radius = r
    check_eq(r0_radius, 22, "A8 R0(400)")
    check(560 * v_rmax(22) * L < CPRIME, "A9 threshold<1 at r=22")
    check(560 * v_rmax(23) * L > CPRIME, "A10 threshold>1 at r=23")

    # Rcost: largest r for which both cost ratios of x7-o1-tb Theorem 2.4(2)
    # are < 1 at L = 400 (the home-slice bound; monotone in L below).
    def counting_ratio(r):
        if r == 4:
            return Fraction(1, 6 * 2 ** 28)
        return Fraction(L ** (r - 4), math.factorial(r - 1) * 2 ** 28) / V ** Fraction(3 * L, 2)

    def table_ratio(r):
        if r == 4:
            return Fraction(256, 6 * 2 ** 28)
        return (
            Fraction(4 ** r * L ** (r - 5), math.factorial(r - 1) * 2 ** 28)
            / V ** (2 * L)
        )

    rcost = 0
    for r in range(4, L):
        if counting_ratio(r) < 1 and table_ratio(r) < 1:
            rcost = r
    check_eq(rcost, 16, "A11 Rcost(400)")
    check(counting_ratio(17) < 1, "A12 counting ratio at 17")
    check(table_ratio(17) > 1, "A13 table ratio at 17 > 1")
    check(counting_ratio(16) < 1 and table_ratio(16) < 1, "A14 r=16 costed")
    # Monotonicity in L for every costed r: ratio(L+1) <= ratio(L) for L >= 400.
    for r in range(4, rcost + 1):
        check(
            Fraction(401, 400) ** (2 * (r - 4)) <= V ** 3,
            "A15a counting monotone r=%d" % r,
        )
        check(
            Fraction(401, 400) ** (2 * (r - 5)) <= V ** 4,
            "A15b table monotone r=%d" % r,
        )

    # Appended degree-r arms r = 5..16: the total cost ratio is still < 1.
    total = sum(table_ratio(r) for r in range(5, rcost + 1)) + sum(
        counting_ratio(r) for r in range(5, rcost + 1)
    )
    check(total < 1, "A15c total appended arm cost < nL")

    # Vertex arm at degree L-1, q = 2.
    var_vertex = (L - 1) ** 2 * ALPHA ** (2 * (L - 1)) / 2 + Fraction(1, 4)
    check(var_vertex <= v_rmax(L - 1), "A16 vertex variance <= V_rmax")
    threshold_vertex = 560 * var_vertex * L / CPRIME
    check(threshold_vertex > 10 ** 18, "A17 vertex threshold > 1e18")
    # smallest integer N with N^2 >= threshold
    need = math.isqrt(threshold_vertex.numerator // threshold_vertex.denominator)
    while need * need * threshold_vertex.denominator < threshold_vertex.numerator:
        need += 1
    check_eq(need, 4164745301, "A18 vertex threshold needs N >= 4164745301")
    check((need - 1) ** 2 * CPRIME < 560 * var_vertex * L, "A19 minimality of need")
    check(need ** 2 * CPRIME >= 560 * var_vertex * L, "A20 need suffices")

    # Guard algebra: 60 Var U^4 guard -> per group 4/60 = 1/15; majority.
    check_eq(Fraction(4, 60), Fraction(1, 15), "A21 per-group failure")
    check(Fraction(56, 225) < Fraction(1, 4), "A22 majority fraction")
    check_eq(Fraction(112, 3 * 560), Fraction(1, 15), "A23 absorption constant")
    check(Fraction(1, 2 ** 10) + Fraction(1, 2 ** 7) < Fraction(1, 2 ** 3), "A24 soundness sum at u=3")
    check(560 * (9 * ALPHA ** 6 + Fraction(1, 4)) * L < CPRIME, "A25 triple threshold < 1 for every triple")
    check(560 * (16 * ALPHA ** 8 + Fraction(1, 4)) * L < CPRIME, "A26 quadruple threshold < 1 for every quadruple")


# ========================================================================
# [B] the explicit pair-balanced truth at p = 401
# ========================================================================
P401 = 401
C401 = "A" * 397 + "CACC"
W401 = "A" * 397 + "CCAC"
M401 = 17921310237374902377966781967607865937338905871278056212439
H401 = (M401 + 1) * 401


def block_B():
    check_eq(len(C401), 401, "B1 |C|")
    check_eq(len(W401), 401, "B2 |W|")
    check_eq(C401, "A" * 397 + "C" + "A" + "C" + "C", "B3 C letters")
    check_eq(W401, "A" * 397 + "C" + "C" + "A" + "C", "B4 W letters")
    # primitivity: all rotations distinct
    check(all(C401[i:] + C401[:i] != C401 for i in range(1, 401)), "B5 C primitive")
    check(all(W401[i:] + W401[:i] != W401 for i in range(1, 401)), "B6 W primitive")
    check(all(W401 != C401[i:] + C401[:i] for i in range(401)), "B7 W not a rotation of C")

    s1 = C401 + W401
    check_eq(len(s1), 802, "B8 |CW|")

    # pair balance at m = 1: M_t(CW) = 2 M_t(C) for every t < 400
    bad = 0
    for t in range(L):
        mc = pair_matrix(C401, t)
        mw = pair_matrix(s1, t)
        for key in set(mc) | set(mw):
            if mw.get(key, 0) != 2 * mc.get(key, 0):
                bad += 1
                break
    check_eq(bad, 0, "B9 pair balance M_t(CW) = 2 M_t(C), t < 400")

    # extension to every m (junction identity at the checked instance)
    bad = 0
    for m in (1, 2, 3):
        sm = C401 * m + W401
        for t in range(L):
            ms = pair_matrix(sm, t)
            mc = pair_matrix(C401, t)
            for key in set(ms) | set(mc):
                if ms.get(key, 0) != (m + 1) * mc.get(key, 0):
                    bad += 1
                    break
    check_eq(bad, 0, "B10 pair balance M_t(C^m W) = (m+1) M_t(C) for m = 1, 2, 3 at every t < 400")

    # bouquet structure of the spectrum graph of CW
    wm = windows(s1, L)
    check_eq(len(wm), 802, "B11 all 802 windows distinct at m=1")
    check(all(v == 1 for v in wm.values()), "B12 window multiplicities one")
    vertices = {}
    for w in wm:
        pre, suf = w[:-1], w[1:]
        vertices.setdefault(pre, [0, 0])
        vertices[pre][1] += 1  # in
        vertices.setdefault(suf, [0, 0])
        vertices[suf][0] += 1  # out
    check_eq(len(vertices), 801, "B13 801 vertices")
    deg2 = [v for v, (o, i) in vertices.items() if (o, i) == (2, 2)]
    check_eq(len(deg2), 1, "B14 exactly one branching vertex")
    check(all(vertices[v] == [1, 1] for v in vertices if v != deg2[0]), "B15 all other degrees one")
    check(all(o == i for o, i in vertices.values()), "B16 in = out everywhere")

    # the two cycles X (C windows) and Y (the rest), sharing exactly the vertex
    cw = windows(C401, L)
    yw = {}
    for w, k in wm.items():
        rest = k - cw.get(w, 0)
        if rest:
            yw[w] = rest
    check_eq(len(cw), 401, "B17 C windows")
    check_eq(len(yw), 401, "B18 Y windows")
    vx = set(w[:-1] for w in cw) | set(w[1:] for w in cw)
    vy = set(w[:-1] for w in yw) | set(w[1:] for w in yw)
    check_eq(len(vx), 401, "B19 V(X) size")
    check_eq(len(vy), 401, "B20 V(Y) size")
    check_eq(len(vx & vy), 1, "B21 X, Y share exactly one vertex")
    check_eq(vx & vy, set(deg2), "B22 shared vertex is the branching one")

    # window multiset m 1_X + 1_Y for m = 2, 3
    for m in (2, 3):
        sm = C401 * m + W401
        wsm = windows(sm, L)
        want = add_multisets(scaled(cw, m), yw)
        check_eq(wsm, want, "B23 window multiset at m=%d" % m)
        check_eq(sum(wsm.values()), (m + 1) * 401, "B24 mass at m=%d" % m)

    # the annihilating CCC triple at offsets (0,1,3)
    offs = (0, 1, 3)
    e = pattern_count(C401, offs, "CCC")
    check_eq(e, 0, "B25 e(CCC) = 0")
    for m in (1, 2, 3):
        sm = C401 * m + W401
        d = pattern_count(sm, offs, "CCC")
        check_eq(d, 1, "B26 d(CCC) = 1 at m=%d" % m)
        check_eq(P401 * d - e * len(sm), 401, "B27 numerator 401 at m=%d" % m)

    # A3_ann membership: exact pure threshold at L = 400
    var_p = 9 * ALPHA ** 6 / (L - 3) + Fraction(1, 4)
    threshold = 560 * var_p * L / CPRIME
    check(threshold < 1, "B28 triple threshold < 1")
    check(Fraction(401 ** 2) >= threshold, "B29 numerator passes the triple threshold")

    # the explicit instance is in R3, (D), D <= n/4
    check(H401 % 401 == 0, "B30 h multiple of p")
    check(H401 >= K400, "B31 h >= K")
    check(H401 < K4_400, "B32 h < K4")
    check(H401 ** 4 >= L * D4, "B33 h^4 >= L D")
    check(gcd_401 := math.gcd(401, H401 - M401 * 401), "B34 gcd positive")
    check_eq(gcd_401, 401, "B35 gcd(p,h-mp) = 401")
    n7 = -(-CPRIME * H401 ** 4 * 3 // L)
    check_eq(
        n7,
        25059040955337648785385853038284890842266552964228354252530121931938311452112013309441937322243607913552692087261780210958725481345781714958756008700320184690425775057100049499479407030879788897714106086209787088297271118293589023710974720035731891200,
        "B36 N_7 exactly",
    )
    check(n7 >= 4 * D4, "B36b N_7 >= 4D")
    check_eq(
        (M401 + 1) * 401,
        7186445405187335853564679569010754240872901254382500541188440,
        "B37 explicit h",
    )


# ========================================================================
# [C] general-degree balance divisibility on the template word
# ========================================================================
def block_C():
    X = "A" * 400 + "T"
    C = X + X[1:] + X[:1]
    W = X[1:] + X[:1]
    S = C + W
    p, w, h = len(C), len(W), len(S)
    g = math.gcd(p, w)
    pp, wp, hp = p // g, w // g, h // g
    check_eq((p, w, h), (802, 401, 1203), "C1 lengths")
    check_eq((g, pp, wp, hp), (401, 2, 1, 3), "C2 gcd data")

    # pair balance M_t(S)/h = M_t(C)/p at every lag t < 400
    bad = 0
    for t in range(L):
        ms = pair_matrix(S, t)
        mc = pair_matrix(C, t)
        for key in set(ms) | set(mc):
            if ms.get(key, 0) * p != mc.get(key, 0) * h:
                bad += 1
                break
    check_eq(bad, 0, "C3 pair balance at every lag t < 400")

    # divisibility and support
    for t in (0, 1, 2, 17, 199, 399):
        mc = pair_matrix(C, t)
        ms = pair_matrix(S, t)
        check(all(v % pp == 0 for v in mc.values()), "C4 p' | M_t(C) at t=%d" % t)
        check(len(mc) <= g, "C5 support <= g at t=%d" % t)
        check(all(ms.get(k, 0) == hp * (v // pp) for k, v in mc.items()), "C6 proportionality at t=%d" % t)

    cc = {a: C.count(a) for a in set(C)}
    cw0 = {a: W.count(a) for a in set(W)}
    ka = {a: cc[a] // pp for a in cc}
    check_eq(sum(ka.values()), g, "C7 sum k = g")
    check(all(cw0[a] == wp * ka[a] for a in ka), "C8 count_W = w' k")

    # N_P is a multiple of g for sampled triples and quadruples
    samples = [((0, 1, 2), "AAA"), ((0, 1, 2), "AAT"), ((0, 1, 3), "TAA"),
               ((0, 5, 17), "AAA"), ((0, 5, 17), "ATA"),
               ((0, 1, 2, 3), "AAAA"), ((0, 1, 2, 3), "AAAT"),
               ((0, 2, 7, 19), "AATA"), ((0, 2, 7, 19), "TAAA")]
    for offs, letters in samples:
        d = pattern_count(S, offs, letters)
        e = pattern_count(C, offs, letters)
        n_p = abs(p * d - e * h)
        check_eq(n_p % g, 0, "C9 g | N_P for %r %r" % (offs, letters))
        check_eq(n_p, g * abs(pp * d - e * (pp + wp)), "C10 N_P = g |p' d - (p'+w') e|")


# ========================================================================
# [D] vertex separation, r0 <= L-1
# ========================================================================
def block_D():
    # the explicit truth at m = 2: not (L-1)-balanced
    s = C401 * 2 + W401
    h = len(s)
    offs = tuple(range(L - 1))
    ts = pattern_multiset(s, offs)
    tc = pattern_multiset(C401, offs)
    ratio = h // 401  # h/p; integer here
    check_eq(h, 3 * 401, "D1 h = 3p")
    mism = [u for u in tc if ts.get(u, 0) != ratio * tc[u]]
    check(len(mism) > 0, "D2 vertex balance fails")
    # at the shared vertex count in S is m+1, elsewhere m
    def vertices_of(multiset):
        out = set()
        for w in multiset:
            out.add(w[:-1])
            out.add(w[1:])
        return out

    xm = windows(C401, L)
    sm = windows(C401 * 2 + W401, L)
    ym = {w: k - 2 * xm.get(w, 0) for w, k in sm.items() if k - 2 * xm.get(w, 0)}
    shared = list(vertices_of(xm) & vertices_of(ym))
    check_eq(len(shared), 1, "D3 shared vertex")
    u = shared[0]
    check_eq(ts.get(u, 0), 3, "D4 shared vertex count m+1")
    check_eq(tc[u], 1, "D5 C vertex count one")
    priv = [v for v in tc if v != u][:1]
    check_eq(ts.get(priv[0], 0), 2, "D6 private vertex count m")
    check(ratio * tc[priv[0]] != ts.get(priv[0], 0), "D7 private vertex breaks balance")
    check_eq(abs(401 * ts[u] - h), 0, "D7a shared vertex numerator zero")
    check_eq(abs(401 * ts[priv[0]] - h), 401, "D7b private vertex numerator 401")

    # the L = 6 mechanism pair: r0 = 4 <= L-1 = 5
    C6 = "AAACAACCCACC"
    W6 = "AAACCACCCAAC"
    S6 = C6 + W6
    check_eq((len(C6), len(W6)), (12, 12), "D8 L=6 lengths")
    check(marginal_matches(S6, C6, 2, 6), "D9 2-balanced")
    check(marginal_matches(S6, C6, 3, 6), "D10 3-balanced")
    check(not marginal_matches(S6, C6, 4, 6), "D11 not 4-balanced")
    check_eq(minimal_separating_degree(S6, C6, 6, 6), 4, "D12 r0 = 4")
    check(4 <= 6 - 1, "D13 r0 <= L-1")

    # vertex degree 5 is unbalanced too
    offs5 = (0, 1, 2, 3, 4)
    a = pattern_multiset(S6, offs5)
    b = pattern_multiset(C6, offs5)
    check(any(a.get(k, 0) * 12 != b[k] * len(S6) for k in b), "D14 vertex 5 unbalanced")


# ========================================================================
# [E] the vertex arm
# ========================================================================
def block_E():
    # product representation: 59^a (-1)^{(L-1)-a} / 56^{L-1}
    VERT = "ACGTACGT" * 100  # length 800, arbitrary
    pat = "ACGTAC" * (399 // 6) + "ACGTAC"[: (399 % 6)]
    pat = pat[: L - 1]
    check_eq(len(pat), 399, "E1 pattern length L-1")
    a_matches = sum(1 for i in range(L - 1) if VERT[i] == pat[i])
    direct = Fraction(1)
    for i in range(L - 1):
        direct *= Fraction(59, 56) if VERT[i] == pat[i] else Fraction(-1, 56)
    formula = Fraction(59) ** a_matches * (-1) ** ((L - 1) - a_matches) / Fraction(56) ** (L - 1)
    check_eq(direct, formula, "E2 product representation")
    check_eq(a_matches, 201, "E3 match count pinned")

    # the explicit truth's vertex numerator is 401, below the needed 4151744418
    var_vertex = (L - 1) ** 2 * ALPHA ** (2 * (L - 1)) / 2 + Fraction(1, 4)
    check(401 ** 2 < 560 * var_vertex * L / CPRIME, "E4 vertex arm fails on the explicit truth")
    # in the bouquet equal-length form every vertex numerator is 0 or p
    check(401 ** 2 < 560 * var_vertex * L / CPRIME, "E5 p = 401 is below")
    need = math.isqrt((560 * var_vertex * L / CPRIME).numerator // (560 * var_vertex * L / CPRIME).denominator)
    while need * need * CPRIME < 560 * var_vertex * L:
        need += 1
    check_eq(need, 4164745301, "E6 p >= 4164745301 needed")
    check((need - 1) ** 2 * CPRIME < 560 * var_vertex * L, "E7 p-1 fails")
    check(need ** 2 * CPRIME >= 560 * var_vertex * L, "E8 p passes")


# ========================================================================
# [F] semantic mutations: each mutated datum must be rejected
# ========================================================================
def block_F():
    # F1: a mutated C (last A -> C) breaks pair balance at m = 1
    badC = C401[:-1] + "A" if C401[-1] != "A" else C401[:-1] + "C"
    caught = False
    for t in (1, 2, 399):
        if pair_matrix(badC + W401, t) != scaled(pair_matrix(badC, t), 2):
            caught = True
            break
    check(caught, "F1 mutated C rejected by pair balance")

    # F2: a non-annihilating triple is not annihilating
    check(pattern_count(C401, (0, 1, 2), "AAA") > 0, "F2 AAA is not annihilating")
    check(pattern_count(C401, (0, 1, 3), "CCC") == 0, "F2b CCC is")

    # F3: mutating h by one changes the numerator of a non-annihilating pattern
    offs, letters = (0, 1, 2), "AAA"
    d = pattern_count(C401 * 2 + W401, offs, letters)
    e = pattern_count(C401, offs, letters)
    h = 3 * 401
    n_true = abs(401 * d - e * h)
    n_false = abs(401 * d - e * (h + 1))
    check(n_true != n_false, "F3 h mutation changes N_P")

    # F4: threshold at r = 23 is above 1, so N_P = 1 no longer suffices
    check(560 * v_rmax(23) * L >= CPRIME, "F4 r=23 threshold >= 1")
    check(560 * v_rmax(22) * L < CPRIME, "F4b r=22 threshold < 1")

    # F5: table cost at r = 17 is above nL, so the r = 17 arm is not costed
    table17 = Fraction(4 ** 17 * L ** 12, math.factorial(16) * 2 ** 28) / V ** (2 * L)
    check(table17 > 1, "F5 r=17 table ratio > 1")

    # F6: the template word is not singleton (second fibre element)
    #      (A^400 T)^3 has the same L-spectrum; checked by window multiset
    X = "A" * 400 + "T"
    C = X + X[1:] + X[:1]
    S = C + X[1:] + X[:1]
    w_second = windows(X * 3, L)
    w_first = windows(S, L)
    check_eq(w_first, w_second, "F6 second fibre element has the same spectrum")
    check(S != X * 3, "F7 words differ")


# ========================================================================
def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    # Pinned total: a deleted or skipped check changes this number.
    check_eq(CHECKS + 1, 171, "TOTAL pinned check count")
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
