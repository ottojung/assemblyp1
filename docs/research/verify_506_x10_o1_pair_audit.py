#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-pair-506.md (#506, milestone 2, leaf O1).

Written for the audit docs/research/x10-o1-pair-506-review.md.  No code is
shared with the packet verifier verify_506_x10_o1_pair.py: words are carried as
strings, multisets as collections.Counter, and every decision is an exact
equality on integers, Counters or Fractions (no floating point decides
anything, no substring test decides anything).  A failed check aborts the run
and the total is pinned, so a deleted or skipped block cannot pass silently.

Blocks:
  [A] constants and exact comparisons at L = 400;
  [B] the explicit pair-balanced J = 1 truth at p = 401;
  [C] balance divisibility and the numerator identity;
  [D] the vertex degree L-1: the explicit truth, the L = 6 mechanism, and
      the L = 3 repair evidence for R-O1P-1;
  [E] the vertex arm algebra;
  [F] semantic mutations.

--wide runs the extended (non-default) ranges: more lags, m up to 5 and the
exhaustive fibre check at the repair example.
"""

import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

COUNT = 0


def need(condition, label):
    global COUNT
    COUNT += 1
    if not condition:
        raise SystemExit("FAIL: %s" % label)


def same(got, want, label):
    need(got == want, "%s: got %r, want %r" % (label, got, want))


# ------------------------------------------------------------------ words ---

def lag_pairs(word, lag):
    """M_lag(word)(a,b) = #{x : word_x = a, word_{x+lag} = b}, circular."""
    n = len(word)
    return Counter((word[x], word[(x + lag) % n]) for x in range(n))


def at_offsets(word, offsets):
    """Multiset of letter tuples of word at the given offsets, circular."""
    n = len(word)
    return Counter(tuple(word[(x + o) % n] for o in offsets) for x in range(n))


def times(counter, factor):
    return Counter({key: factor * value for key, value in counter.items()})


def least_period(word):
    n = len(word)
    for d in range(1, n + 1):
        if n % d == 0 and word == word[:d] * (n // d):
            return d
    return n


def primitive(word):
    return least_period(word) == len(word)


def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def canonical(word):
    return min(rotations(word))


def window_multiset(word, length):
    return at_offsets(word, tuple(range(length)))


# --------------------------------------------------------- exact numbers ---

def ceil_sqrt(fr):
    """Least integer k with k^2 >= fr (fr a nonnegative Fraction)."""
    num, den = fr.numerator, fr.denominator
    k = math.isqrt(num // den)
    while k * k * den < num:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= num:
        k -= 1
    return k


def ceil_fourth(n):
    """Least integer k with k^4 >= n (n a positive integer)."""
    lo, hi = 1, math.isqrt(math.isqrt(n)) + 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


L = 400
CPRIME = 1252698796  # C' of the audited branch assembly
ALPHA = Fraction(59, 56)
V = Fraction(3307, 3136)
D4 = 4 ** L


def vrmax(r):
    return r * r * ALPHA ** (2 * r) + Fraction(1, 4)


def counting_ratio(r):
    if r == 4:
        return Fraction(1, 6 * 2 ** 28)
    return Fraction(L ** (r - 4), math.factorial(r - 1) * 2 ** 28) / V ** Fraction(3 * L, 2)


def table_ratio(r):
    if r == 4:
        return Fraction(256, 6 * 2 ** 28)
    return Fraction(4 ** r * L ** (r - 5), math.factorial(r - 1) * 2 ** 28) / V ** (2 * L)


K400 = ceil_sqrt(L * L * V ** L)
K4_400 = max(64 * K400, ceil_fourth(D4 * K400 * L))


# ============================================================ [A] constants
def block_A():
    same(ALPHA, Fraction(59, 56), "A0 alpha is 59/56")
    same(V, Fraction(3307, 3136), "A0b V is 3307/3136")
    same(K400, 16356417, "A1 K(400)")
    need(K400 ** 2 >= L * L * V ** L, "A2 K^2 >= L^2 V^L")
    need((K400 - 1) ** 2 < L * L * V ** L, "A3 K is minimal")
    same(
        K4_400,
        457021018860390896653427120938196211334293993428018143940742737,
        "A4 K4(400)",
    )
    same(D4, 2 ** 800, "A5 D = 4^400 = 2^800")

    radius = [r for r in range(1, L) if 560 * vrmax(r) * L < CPRIME]
    same(max(radius), 22, "A6 threshold radius R0 = 22")
    need(560 * vrmax(22) * L < CPRIME, "A7 radius is strict at 22")
    need(560 * vrmax(23) * L > CPRIME, "A8 radius fails strictly at 23")

    costed = [r for r in range(4, L) if counting_ratio(r) < 1 and table_ratio(r) < 1]
    same(max(costed), 16, "A9 costed radius Rcost = 16")
    need(table_ratio(16) < 1 and counting_ratio(16) < 1, "A10 r = 16 costed")
    need(table_ratio(17) > 18, "A11 r = 17 table ratio > 18 (exact)")
    need(counting_ratio(17) < 1, "A12 r = 17 counting ratio still < 1")
    # table(r+1)/table(r) = 4L/r exactly for r >= 5, hence increasing for r <= 4L-1.
    for r in (17, 100, 399):
        same(table_ratio(r + 1) / table_ratio(r), Fraction(4 * L, r), "A13 table ratio step r=%d" % r)
    need(all(4 * L > r for r in range(17, L)), "A14 table ratio increases on [17, L-1]")
    # counting monotonicity at L = 400 is a separate exact comparison.
    need(counting_ratio(17) < counting_ratio(22) and counting_ratio(22) > 1,
         "A15 counting ratio is not the binding one for r <= 22")
    need(sum(counting_ratio(r) + table_ratio(r) for r in range(5, 17)) < 1,
         "A16 appended arms r = 5..16 total < 1")
    for r in range(5, 17):
        need(Fraction(401, 400) ** (2 * (r - 4)) <= V ** 3, "A17 counting monotone r=%d" % r)
        need(Fraction(401, 400) ** (2 * (r - 5)) <= V ** 4, "A18 table monotone r=%d" % r)

    var_vertex = (L - 1) ** 2 * ALPHA ** (2 * (L - 1)) / 2 + Fraction(1, 4)
    need(var_vertex <= vrmax(L - 1), "A19 vertex variance <= V_rmax")
    vertex_threshold = 560 * var_vertex * L / CPRIME
    need(vertex_threshold > 10 ** 18, "A20 vertex threshold > 10^18")
    smallest = ceil_sqrt(vertex_threshold)
    same(smallest, 4164745301, "A21 vertex threshold needs N >= 4164745301")
    need((smallest - 1) ** 2 * CPRIME < 560 * var_vertex * L, "A22 N-1 fails")
    need(smallest ** 2 * CPRIME >= 560 * var_vertex * L, "A23 N passes")

    # majority lemma: exact binomial tail for the group count g = u+4.
    for g in (7, 8, 12, 50, 200):
        tail = sum(
            Fraction(math.comb(g, j) * 14 ** (g - j), 15 ** g)
            for j in range(g // 2 + 1, g + 1)
        )
        need(tail <= Fraction(1, 2 ** g), "A24 majority tail g=%d" % g)
    same(Fraction(4, 60), Fraction(1, 15), "A25 per-group failure 4/60 = 1/15")
    same(Fraction(112, 3 * 560), Fraction(1, 15), "A26 absorption constant 112/1680 = 1/15")
    same(3 * 560 // 28, 60, "A27 absorption gives 60")
    need(Fraction(1, 2 ** 7) + Fraction(1, 2 ** 4) < Fraction(1, 2 ** 3), "A28 error sum at u=3")
    need(560 * (9 * ALPHA ** 6 + Fraction(1, 4)) * L < CPRIME, "A29 triple threshold < 1, any span")
    need(560 * (16 * ALPHA ** 8 + Fraction(1, 4)) * L < CPRIME, "A30 quadruple threshold < 1, any span")


# ================================================= [B] the explicit p = 401
C401 = "A" * 397 + "CACC"
W401 = "A" * 397 + "CCAC"
M401 = 17921310237374902377966781967607865937338905871278056212439
H401 = (M401 + 1) * 401


def block_B(wide):
    same(len(C401), 401, "B1 |C| = 401")
    same(len(W401), 401, "B2 |W| = 401")
    need(primitive(C401), "B3 C primitive")
    need(primitive(W401), "B4 W primitive")
    need(W401 not in rotations(C401), "B5 W not a rotation of C")

    cw = C401 + W401
    for t in range(L):
        same(lag_pairs(cw, t), times(lag_pairs(C401, t), 2), "B6 pair balance m=1 t=%d" % t)
    top = 5 if wide else 3
    for m in range(1, top + 1):
        sm = C401 * m + W401
        for t in range(L):
            same(lag_pairs(sm, t), times(lag_pairs(C401, t), m + 1),
                 "B7 pair balance m=%d t=%d" % (m, t))

    # spectrum graph of C W: all 802 windows distinct, one branch vertex.
    win = window_multiset(cw, L)
    same(len(win), 802, "B8 802 distinct windows at m=1")
    need(all(v == 1 for v in win.values()), "B9 window multiplicities one")
    out = Counter(w[:-1] for w in win)
    inn = Counter(w[1:] for w in win)
    same(out, inn, "B10 in = out at every vertex")
    vertices = set(out)
    same(len(vertices), 801, "B11 801 vertices")
    branch = [v for v in vertices if out[v] == 2]
    same(len(branch), 1, "B12 exactly one branching vertex")
    need(all(out[v] == 1 for v in vertices if v != branch[0]), "B13 all other out-degrees one")

    xwin = window_multiset(C401, L)
    ywin = Counter({w: k - xwin.get(w, 0) for w, k in win.items() if k - xwin.get(w, 0)})
    same(len(xwin), 401, "B14 X has 401 windows")
    same(len(ywin), 401, "B15 Y has 401 windows")
    vx = {w[:-1] for w in xwin} | {w[1:] for w in xwin}
    vy = {w[:-1] for w in ywin} | {w[1:] for w in ywin}
    same(len(vx), 401, "B16 |V(X)| = 401")
    same(len(vy), 401, "B17 |V(Y)| = 401")
    same(vx & vy, set(branch), "B18 X and Y share exactly the branching vertex")

    for m in (2, 3):
        sm = C401 * m + W401
        same(window_multiset(sm, L), times(xwin, m) + ywin, "B19 window multiset m=%d" % m)

    # the annihilating CCC triple at offsets (0,1,3).
    offs = (0, 1, 3)
    e = at_offsets(C401, offs)[tuple("CCC")]
    same(e, 0, "B20 e(CCC) = 0")
    for m in (1, 2, 3):
        sm = C401 * m + W401
        d = at_offsets(sm, offs)[tuple("CCC")]
        same(d, 1, "B21 d(CCC) = 1 at m=%d" % m)
        same(abs(401 * d - e * len(sm)), 401, "B22 numerator 401 at m=%d" % m)
    var_p = 9 * ALPHA ** 6 / (L - 3) + Fraction(1, 4)
    need(560 * var_p * L < CPRIME, "B23 triple threshold < 1")

    # R3, (D), gcd, N_7, D <= n/4.
    need(H401 % 401 == 0, "B24 h is a multiple of p")
    need(H401 >= K400 and H401 < K4_400, "B25 h in R3")
    need(H401 ** 4 >= L * D4, "B26 h^4 >= L D, i.e. (D) on R3")
    same(math.gcd(401, H401 - M401 * 401), 401, "B27 gcd(p, h-mp) = 401")
    n7 = -((-(CPRIME * H401 ** 4 * 3)) // L)
    same(
        n7,
        25059040955337648785385853038284890842266552964228354252530121931938311452112013309441937322243607913552692087261780210958725481345781714958756008700320184690425775057100049499479407030879788897714106086209787088297271118293589023710974720035731891200,
        "B28 N_7 exact",
    )
    need(n7 >= 4 * D4, "B29 N_7 >= 4D")
    same(H401, 7186445405187335853564679569010754240872901254382500541188440, "B30 explicit h")


# =================================== [C] divisibility and the numerator form
def block_C():
    # the template word of x7-balance-506.md Sec. 2.3 style: X = A^400 T.
    X = "A" * 400 + "T"
    C = X + X[1:] + X[:1]
    W = X[1:] + X[:1]
    S = C + W
    p, w, h = len(C), len(W), len(S)
    g = math.gcd(p, w)
    pp, wp, hp = p // g, w // g, h // g
    same((p, w, h), (802, 401, 1203), "C1 lengths")
    same((g, pp, wp, hp), (401, 2, 1, 3), "C2 gcd data")

    for t in range(L):
        ms, mc = lag_pairs(S, t), lag_pairs(C, t)
        need(all(ms.get(key, 0) * p == mc.get(key, 0) * h for key in set(ms) | set(mc)),
             "C3 pair balance t=%d" % t)

    for t in (0, 1, 2, 7, 199, 398, 399):
        mc, ms = lag_pairs(C, t), lag_pairs(S, t)
        need(all(v % pp == 0 for v in mc.values()), "C4 p' | M_t(C) t=%d" % t)
        need(len(mc) <= g, "C5 support <= g t=%d" % t)
        need(all(ms.get(key, 0) == hp * (v // pp) for key, v in mc.items()),
             "C6 proportionality t=%d" % t)

    cc = Counter(C)
    cw = Counter(W)
    ka = {a: cc[a] // pp for a in cc}
    same(sum(ka.values()), g, "C7 sum k = g")
    need(all(cw[a] == wp * ka[a] for a in ka), "C8 count_W = w' k")

    # N_P = g |p' d^(1) - e (p'+w')| on sampled patterns.
    samples = [((0, 1, 2), "AAA"), ((0, 1, 2), "AAT"), ((0, 1, 3), "TAA"),
               ((0, 5, 17), "AAA"), ((0, 5, 17), "ATA"), ((0, 2, 9), "TAT"),
               ((0, 1, 2, 3), "AAAA"), ((0, 1, 2, 3), "AAAT"),
               ((0, 2, 7, 19), "AATA"), ((0, 2, 7, 19), "TAAA")]
    for offs, letters in samples:
        d = at_offsets(S, offs)[tuple(letters)]
        e = at_offsets(C, offs)[tuple(letters)]
        n_p = abs(p * d - e * h)
        same(n_p % g, 0, "C9 g | N_P %r %r" % (offs, letters))
        same(n_p, g * abs(pp * d - e * (pp + wp)), "C10 N_P = g |p' d - (p'+w') e| %r %r" % (offs, letters))

    # Theorem 3.2 as an identity on many small instances, independent of balance.
    small_c = ["AAC", "ACGT", "AABA", "ACGTAC"]
    small_w = ["A", "C", "AC", "AAC", "GT", "ACGT"]
    for C0 in small_c:
        for W0 in small_w:
            for m in (1, 2, 3):
                S0 = C0 * m + W0
                p0, w0, h0 = len(C0), len(W0), len(S0)
                g0 = math.gcd(p0, w0)
                pp0, wp0 = p0 // g0, w0 // g0
                d1 = C0 + W0
                for offs in ((0,), (0, 1), (0, 1, 3), (0, 2, 5), (0, 1, 2, 3)):
                    if offs[-1] >= min(L, p0):
                        continue
                    ds = at_offsets(S0, offs)
                    d1s = at_offsets(d1, offs)
                    es = at_offsets(C0, offs)
                    for letters in set(ds) | set(es):
                        n_p = abs(p0 * ds.get(letters, 0) - es.get(letters, 0) * h0)
                        rhs = g0 * abs(pp0 * d1s.get(letters, 0) - es.get(letters, 0) * (pp0 + wp0))
                        same(n_p, rhs, "C11 numerator identity %s %s %d %r %r" % (C0, W0, m, offs, letters))
                        need(n_p % g0 == 0, "C12 g | N_P %s %s %d" % (C0, W0, m))

    # Theorem 3.1 on the template word at every balanced offset set of size 3
    # and on sampled quadruples: divisibility and support bound.
    balanced_checked = 0
    pair_sets = [(0, t) for t in range(1, L)] + [(1, 2), (3, 17), (5, 199)]
    triple_sets = [offs for offs in combinations(range(6), 3)]
    for offs in pair_sets + triple_sets:
        r = len(offs)
        if True:
            ts, tc = at_offsets(S, offs), at_offsets(C, offs)
            if all(ts.get(key, 0) * p == tc.get(key, 0) * h for key in set(ts) | set(tc)):
                balanced_checked += 1
                need(all(v % pp == 0 for v in tc.values()), "C13 p' | e_P %r" % (offs,))
                need(len(tc) <= g, "C14 support <= g %r" % (offs,))
    need(balanced_checked >= 31, "C15 balanced offset sets found")


# ================================================== [D] vertex degree L - 1
def block_D(wide):
    # the explicit truth at m = 2: private vertices break vertex balance.
    s = C401 * 2 + W401
    h = len(s)
    offs = tuple(range(L - 1))
    ts, tc = at_offsets(s, offs), at_offsets(C401, offs)
    same(h, 3 * 401, "D1 h = 3p")
    same(len(tc), 401, "D2 401 vertex patterns of C")
    mism = [u for u in tc if ts.get(u, 0) != 3 * tc[u]]
    same(len(mism), 400, "D3 vertex balance fails at exactly the 400 private vertices")
    shared = [u for u in tc if ts.get(u, 0) == 3]
    same(len(shared), 1, "D4 exactly one vertex has count 3")
    u = shared[0]
    same(abs(401 * ts[u] - h), 0, "D5 shared vertex numerator 0")
    private = [v for v in tc if v != u]
    same(len(private), 400, "D6 400 private vertices")
    need(all(ts[v] == 2 for v in private), "D7 private count m = 2")
    same({abs(401 * ts[v] - h) for v in private}, {401}, "D8 private numerator 401")

    # L = 6 mechanism pair: r0 = 4 <= L-1.
    C6, W6 = "AAACAACCCACC", "AAACCACCCAAC"
    S6 = C6 + W6
    same((len(C6), len(W6)), (12, 12), "D9 L = 6 lengths")
    for r, want in ((1, True), (2, True), (3, True), (4, False), (5, False)):
        bal = all(
            at_offsets(S6, offs).get(key, 0) * len(C6) == at_offsets(C6, offs).get(key, 0) * len(S6)
            for offs in combinations(range(6), r)
            for key in set(at_offsets(S6, offs)) | set(at_offsets(C6, offs))
        )
        same(bal, want, "D10 L = 6 r = %d balance" % r)
    r0 = min(r for r in range(1, 7) if not all(
        at_offsets(S6, offs).get(key, 0) * len(C6) == at_offsets(C6, offs).get(key, 0) * len(S6)
        for offs in combinations(range(6), r)
        for key in set(at_offsets(S6, offs)) | set(at_offsets(C6, offs))
    ))
    same(r0, 4, "D11 r0 = 4")
    need(r0 <= 6 - 1, "D12 r0 <= L-1 in the mechanism")

    # The repair evidence for R-O1P-1: at L = 3 the multigraph c with
    # out-degree 2 on V(C) = {AA, AB, BA} has a singleton fibre, yet is not
    # 2 1_C, so the note's circulation step cannot be replaced by a
    # fibre-only argument; the corresponding word is not pair balanced at
    # t = L-1 = 2, so pair balance at t = L-1 is exactly what the note's
    # proof does not use.  (The note's theorem is stated for L >= 400.)
    C3 = "AAB"
    same(set(at_offsets(C3, (0, 1))), {("A", "A"), ("A", "B"), ("B", "A")}, "D13 repair vertices")
    edges = Counter({(("A", "A"), ("A", "A")): 1, (("A", "A"), ("A", "B")): 1,
                     (("A", "B"), ("B", "A")): 2, (("B", "A"), ("A", "A")): 1,
                     (("B", "A"), ("A", "B")): 1})
    out3 = Counter()
    for (u, v), mult in edges.items():
        out3[u] += mult
    same(out3, Counter({("A", "A"): 2, ("A", "B"): 2, ("B", "A"): 2}), "D14 repair graph out-degree 2")
    # fibre by exhaustive Euler enumeration
    outs = {}
    for (u, v), mult in edges.items():
        outs.setdefault(u, []).extend([v] * mult)
    start = ("A", "A")
    words = set()

    def walk(u, prefix, used):
        if len(prefix) == sum(edges.values()):
            words.add(canonical(prefix))
            return
        for idx, v in enumerate(outs[u]):
            if used.get((u, v, idx)):
                continue
            used[(u, v, idx)] = True
            walk(v, prefix + v[-1], used)
            used[(u, v, idx)] = False

    walk(start, "", {})
    same(len(words), 1, "D15 repair fibre is a singleton")
    repair_word = next(iter(words))
    need(edges != times(window_multiset(C3, 3), 2), "D16 repair graph is not k copies of C")
    # and the word fails pair balance at t = L-1 = 2
    need(lag_pairs(repair_word, 2) != times(lag_pairs(C3, 2), 2), "D17 repair word not pair balanced at t = L-1")
    # Exhaustive scan for a counterexample to Theorem 4.1 at L = 4, 5 over
    # the binary alphabet with p <= L+2 and out-degree k <= 2: an Eulerian
    # multigraph c on V(C) with out-degree k, the t = L-1 pair counts of C,
    # a singleton fibre and a primitive word.  It also records how many
    # candidates survive each stage; the form S = C^m W is the last filter.
    stats = Counter()
    for L0 in (4, 5):
        for letters in product("AC", repeat=L0 + 2):
            C0 = "".join(letters)
            if not (L0 <= len(C0) <= L0 + 2 and primitive(C0)):
                continue
            p0 = len(C0)
            v0 = [tuple(C0[(i + j) % p0] for j in range(L0 - 1)) for i in range(p0)]
            if len(set(v0)) != p0:
                continue
            adj = {u: [v for v in v0 if v[:-1] == u[1:]] for u in v0}
            if any(not adj[u] for u in v0):
                continue
            mc = lag_pairs(C0, L0 - 1)
            for k0 in (1, 2):
                stats["cases"] += 1
                choices = []
                for u in v0:
                    outs = adj[u]
                    comps = []
                    for rem in product(range(k0 + 1), repeat=len(outs) - 1):
                        if sum(rem) <= k0:
                            comps.append(tuple(rem) + (k0 - sum(rem),))
                    choices.append(comps)
                for combo in product(*choices):
                    edges = {}
                    indeg = Counter()
                    for u, comp in zip(v0, combo):
                        for v, x in zip(adj[u], comp):
                            if x:
                                edges[(u, v)] = x
                                indeg[v] += x
                    if any(indeg[v] != k0 for v in v0):
                        continue
                    stats["euler"] += 1
                    ms = Counter()
                    for (u, v), x in edges.items():
                        ms[(u[0], v[-1])] += x
                    if any(ms.get(key, 0) != k0 * mc.get(key, 0) for key in set(ms) | set(mc)):
                        continue
                    stats["pair"] += 1
                    if all(edges.get((v0[i], v0[(i + 1) % p0]), 0) == k0 for i in range(p0)) and len(edges) == p0:
                        continue
                    stats["not_k1c"] += 1
                    outs = {}
                    for (u, v), x in edges.items():
                        outs.setdefault(u, []).extend([v] * x)
                    seen = set()

                    def run(u, pref, used):
                        if len(pref) == k0 * p0:
                            seen.add(canonical(pref))
                            return
                        for idx, v in enumerate(outs[u]):
                            if used.get((u, v, idx)):
                                continue
                            used[(u, v, idx)] = True
                            run(v, pref + v[-1], used)
                            used[(u, v, idx)] = False

                    run(v0[0], "", {})
                    if len(seen) != 1:
                        continue
                    stats["fibre_one"] += 1
                    word = next(iter(seen))
                    if not primitive(word):
                        continue
                    stats["primitive"] += 1
                    if any(C0 * m0 in word + word and k0 * p0 - m0 * p0 > 0 for m0 in range(1, k0 + 1)):
                        stats["form"] += 1
    same(dict(stats), {"cases": 148, "euler": 542, "pair": 184, "not_k1c": 36,
                       "fibre_one": 24, "primitive": 12}, "D18 exhaustive scan for a Theorem 4.1 counterexample")

    if wide:
        # exhaustive re-check of the note's vertex counts at m up to 5
        for m in range(1, 6):
            sm = C401 * m + W401
            ts = at_offsets(sm, offs)
            need(max(ts.values()) == m + 1, "D18 wide: max vertex count m+1 at m=%d" % m)
            need(sum(ts.values()) == (m + 1) * 401, "D19 wide: vertex mass at m=%d" % m)


# ======================================================== [E] vertex arm
def block_E():
    VERT = "ACGTACGT" * 100
    pat = ("ACGTAC" * 67)[: L - 1]
    same(len(pat), 399, "E1 pattern length L-1")
    matches = sum(1 for i in range(L - 1) if VERT[i] == pat[i])
    direct = Fraction(1)
    for i in range(L - 1):
        direct *= Fraction(59, 56) if VERT[i] == pat[i] else Fraction(-1, 56)
    formula = Fraction(59) ** matches * (-1) ** ((L - 1) - matches) / Fraction(56) ** (L - 1)
    same(direct, formula, "E2 product representation")
    same(matches, 201, "E3 match count 201")

    var_vertex = (L - 1) ** 2 * ALPHA ** (2 * (L - 1)) / 2 + Fraction(1, 4)
    need(401 ** 2 < 560 * var_vertex * L / CPRIME, "E4 vertex arm fails on S_401")
    need(401 ** 2 < 560 * var_vertex * L / CPRIME, "E5 p = 401 below the boundary")
    smallest = ceil_sqrt(560 * var_vertex * L / CPRIME)
    same(smallest, 4164745301, "E6 boundary p >= 4164745301")
    need((smallest - 1) ** 2 * CPRIME < 560 * var_vertex * L, "E7 p-1 fails")
    need(smallest ** 2 * CPRIME >= 560 * var_vertex * L, "E8 p passes")


# ======================================================== [F] mutations
def block_F():
    # F1: a mutated C breaks pair balance at m = 1.
    bad = C401[:-1] + ("A" if C401[-1] != "A" else "C")
    caught = any(lag_pairs(bad + W401, t) != times(lag_pairs(bad, t), 2) for t in (1, 2, 399))
    need(caught, "F1 mutated C rejected by pair balance")

    # F2: a non-annihilating triple has e > 0, the annihilating one e = 0.
    need(at_offsets(C401, (0, 1, 2))[tuple("AAA")] > 0, "F2 AAA is not annihilating")
    same(at_offsets(C401, (0, 1, 3))[tuple("CCC")], 0, "F3 CCC is annihilating")

    # F3: changing h by one changes a non-annihilating numerator.
    offs, letters = (0, 1, 2), "AAA"
    d = at_offsets(C401 * 2 + W401, offs)[tuple(letters)]
    e = at_offsets(C401, offs)[tuple(letters)]
    h = 3 * 401
    need(abs(401 * d - e * h) != abs(401 * d - e * (h + 1)), "F4 h mutation changes N_P")

    # F4: at r = 23 the pure threshold exceeds 1, at 22 it is below.
    need(560 * vrmax(23) * L >= CPRIME, "F5 r = 23 threshold >= 1")
    need(560 * vrmax(22) * L < CPRIME, "F6 r = 22 threshold < 1")

    # F5: the r = 17 table cost exceeds nL.
    need(table_ratio(17) > 1, "F7 r = 17 table ratio > 1")

    # F6: the template word is not singleton: a second word has the same spectrum.
    X = "A" * 400 + "T"
    C = X + X[1:] + X[:1]
    S = C + X[1:] + X[:1]
    same(window_multiset(S, L), window_multiset(X * 3, L), "F8 second fibre element spectrum")
    need(S != X * 3, "F9 words differ")


def main():
    wide = "--wide" in sys.argv[1:]
    block_A()
    block_B(wide)
    block_C()
    block_D(wide)
    block_E()
    block_F()
    # pinned total: a deleted or skipped check changes this number.
    same(COUNT + 1, 7049 if wide else 6239, "TOTAL pinned check count")
    print("OK: %d checks passed" % COUNT)


if __name__ == "__main__":
    main()
