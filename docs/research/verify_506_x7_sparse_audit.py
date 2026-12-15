#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x7-sparse-506.md
(#506 milestone 2, gap-map leaf O1, part (iv); exactly epsilon = 1/20).

Written from the definitions, not from the author's verifier: every block
below reconstructs its own objects (own integer binary search for K, own
de Bruijn word by the FKM/Lyndon construction, own BEST-theorem fibre
count, own truncation tail). Standard library only; exact integers and
Fractions; no floating point in any decision.

Run: python3 docs/research/verify_506_x7_sparse_audit.py

Blocks (one per audited item):
[A] Family constants: V, K(L), l'(L), p, h, s, R3, not-(D), part-(iv)
    range, C_Q(2), C'; exact at L = 400 and propagated in L.
[B] Family structure: de Bruijn property, window partition and
    multiplicities, (L-1)-mer vertices, degrees, forced light path,
    primitivity, singleton fibre (BEST theorem / matrix-tree).
[C] Truncation: exact identity on the constant read multiset, the
    three-case bound, the final-comparison repair, subset counts.
[D] Sketch guard and entropy ingredients; corrected endpoint counts.
[E] Cost numbers and ratios.
[F] Status/interface bookkeeping that is exact arithmetic: n1 >= n/3,
    interface tolerance vs support separation, C' >= 147456.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


V = Fraction(3307, 3136)
CPRIME = 1252698796


# ---------------------------------------------------------------- [A]
def K_of(L):
    """Least k >= 1 with k^2 >= L^2 V^L, exact integer binary search."""
    target = L * L * pow(3307, L)          # compare k^2 * 3136^L >= target
    scale = pow(3136, L)
    lo, hi = 0, 1
    while hi * hi * scale < target:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * scale >= target:
            hi = mid
        else:
            lo = mid
    return hi


def lp_of(K, L):
    """Least j >= 1 with 2^{j+1} >= K - L + 1."""
    j = 1
    while 2 ** (j + 1) < K - L + 1:
        j += 1
    return j


def C_Q(Q):
    """Least C with 12 C - 56 * 2^14 * K_Q >= 7, K_Q = 8 Q^2 16^Q + 2."""
    KQ = 8 * Q * Q * 16 ** Q + 2
    need = 56 * 2 ** 14 * KQ + 7
    C = -(-need // 12)
    check(12 * C - 56 * 2 ** 14 * KQ >= 7 and 12 * (C - 1) - 56 * 2 ** 14 * KQ < 7,
          f"[A] C_Q({Q}) minimality")
    return C


def C_prime():
    """Least C with 12 C - 56 * 2^14 * 2^14 >= 7 (audit: recomputed)."""
    need = 56 * 2 ** 14 * 2 ** 14 + 7
    C = -(-need // 12)
    check(12 * C - 56 * 2 ** 14 * 2 ** 14 >= 7 and 12 * (C - 1) - 56 * 2 ** 14 * 2 ** 14 < 7,
          "[A] C' minimality")
    return C


def N7(h, L, u, Ceff):
    return -(-Ceff * h ** 4 * u // L)


def block_A():
    # q2 = V: per-position second moment of M^{-1} under one substitution.
    q2 = Fraction(59, 56) ** 2 * Fraction(19, 20) + 3 * Fraction(1, 56) ** 2 * Fraction(1, 60)
    check(q2 == V, "[A] q2 = V")
    check(V > Fraction(21, 20), "[A] V > 21/20")
    check(Fraction(4 * 3136, 3307) > Fraction(361, 100), "[A] 4/V > 361/100")
    check(Fraction(4 * 3136 ** 2, 3307 ** 2) == Fraction(39337984, 10936249), "[A] 4/V^2")

    L = 400
    K = K_of(L)
    check(K == 16356417, "[A] K(400) = 16356417")
    # K is the least: verify both sides by exact integers.
    check(K * K * 3136 ** L >= L * L * 3307 ** L, "[A] K(400)^2 >= L^2 V^L")
    check((K - 1) * (K - 1) * 3136 ** L < L * L * 3307 ** L, "[A] (K-1)^2 < L^2 V^L")

    lp = lp_of(K, L)
    p = 2 ** lp
    h = 2 * p + L - 1
    check(lp == 23, "[A] l'(400) = 23")
    check(p == 8388608, "[A] p = 2^23")
    check(h == 16777615, "[A] h = 2p+L-1 = 16777615")
    check(2 * p >= K - L + 1, "[A] 2p >= K-L+1")
    check(p < K - L + 1, "[A] p < K-L+1 (minimality)")
    check(K <= h < 2 * K - L + 1, "[A] K <= h < 2K-L+1")
    check(h < 64 * K, "[A] h < 64K <= K4 (R3)")
    check(lp <= L - 1, "[A] l' <= L-1")
    check(h >= L, "[A] h >= L")
    # propagation ingredients of l' <= L-1: 2/V^{1/2} > 19/10, (19/10)^400 > 402,
    # and (19/10)(L+2)/(L+3) > 1 (ratio of (19/10)^L/(L+2) increasing).
    check(19 ** 400 > 402 * 10 ** 400, "[A] (19/10)^400 > 402")
    check(19 * (400 + 2) > 10 * (400 + 3), "[A] (19/10)(L+2)/(L+3) > 1 at 400")
    check(19 * (401 + 2) > 10 * (401 + 3), "[A] and at 401 (monotone base)")

    # not-(D) on R3: h^4 < L 4^L.
    check(h ** 4 < L * 4 ** L, "[A] not-(D): h^4 < L 4^L at L=400")

    # Part-(iv) range: N_7(h,L,7) <= n < 4^{L+1} = 4D at C' scale.
    N = N7(h, L, 7, CPRIME)
    check(N < 4 ** (L + 1), "[A] N_7(h,400,7) < 4^401")
    check(4 ** L > N // 4, "[A] D > N_7/4 (guard fails at n = N_7)")

    # Propagation in L: (4/V^2) (L/(L+1))^3 > 1 at L=400 and increasing.
    r = Fraction(4 * 3136 ** 2, 3307 ** 2)
    check(r * Fraction(400, 401) ** 3 > 1, "[A] (4/V^2)(400/401)^3 > 1")
    check(Fraction(400, 401) ** 3 < Fraction(401, 402) ** 3, "[A] (L/(L+1))^3 increasing")
    check(r ** 400 > 256 * 400 ** 3, "[A] (4/V^2)^400 > 256*400^3 (not-(D) all L)")
    # exact sufficient condition for the range: (4/V^2)^L > 448 C' L^3 + L^3/4
    check(r ** 400 > 448 * CPRIME * 400 ** 3 + Fraction(400 ** 3, 4),
          "[A] (4/V^2)^400 > 448 C' 400^3 + 400^3/4 (range all L)")
    # the author's stronger displayed condition also holds:
    check(r ** 400 > 3136 * CPRIME * 400 ** 3, "[A] (4/V^2)^400 > 3136 C' 400^3")

    # Constants C_Q and C'.
    check(C_Q(2) == 626502316, "[A] C_Q(2) = 626502316")
    check(C_Q(1) == 9939628, "[A] C_Q(1) = 9939628")
    check(C_Q(2) < CPRIME, "[A] C_Q(2) < C'")
    check(C_prime() == CPRIME, "[A] C' = 1252698796")
    check(CPRIME >= 147456, "[A] C' >= 147456")

    # Probability bookkeeping.
    check(Fraction(127, 128) >= Fraction(99, 100), "[A] 127/128 >= 99/100")

    # Cost ingredients at L=400.
    s = p + 2 * L - 2
    check(s == 8389406, "[A] s = p+2L-2 = 8389406")
    check(3 * p >= K, "[A] p >= K/3 at 400")
    check(K >= 3 * (L - 1), "[A] K >= 3(L-1) at 400")
    # K >= (21/20)^{L/2} L exactly at L=400: compare integers.
    check(K * 20 ** 200 >= L * 21 ** 200, "[A] K >= L(21/20)^200")
    return K, lp, p, h, s


# ---------------------------------------------------------------- [B]
def is_lyndon(w):
    return all(w < w[i:] + w[:i] for i in range(1, len(w)))


def lyndon_words(n):
    """All Lyndon words over {0,1} whose length divides n, sorted."""
    out = []

    def gen(prefix):
        if prefix and n % len(prefix) == 0 and is_lyndon(prefix):
            out.append(tuple(prefix))
        if len(prefix) == n:
            return
        for b in (0, 1):
            gen(prefix + [b])

    gen([])
    out.sort()
    return out


def de_bruijn_fkm(n):
    """Binary de Bruijn cycle of order n by FKM (Lyndon concatenation)."""
    seq = []
    for w in lyndon_words(n):
        seq.extend(w)
    return "".join("A" if b == 0 else "C" for b in seq)


def cyc_windows(S, L):
    return Counter_((S + S[: L - 1])[i: i + L] for i in range(len(S)))


def Counter_(it):
    d = defaultdict(int)
    for x in it:
        d[x] += 1
    return dict(d)


def mers(S, m):
    return [(S + S[: m - 1])[i: i + m] for i in range(len(S))]


def best_count(S, L):
    """Word-level cyclic Euler circuits of the window multigraph (= rotation
    classes of the fibre).

    Edge-occurrence circuits are counted by the BEST theorem,
        occ = t_w * prod_v (outdeg(v) - 1)!,
    with t_w the number of in-arborescences rooted at w (matrix-tree).  A
    word-level circuit with window multiplicities m_w lifts to prod_w m_w!
    occurrence circuits when its window sequence has trivial rotation
    stabilizer (true for a primitive S, which is the audited case), so the
    fibre count is occ / prod_w m_w!."""
    cnt = cyc_windows(S, L)
    outdeg = defaultdict(int)
    indeg = defaultdict(int)
    edges = []  # (tail, head) with multiplicity
    for w, m in cnt.items():
        outdeg[w[:-1]] += m
        indeg[w[1:]] += m
        edges.extend([(w[:-1], w[1:])] * m)
    verts = sorted(set(outdeg) | set(indeg))
    check(all(outdeg[v] == indeg[v] for v in verts), "[B] balanced")
    check(all(indeg[v] > 0 for v in verts), "[B] every vertex reached")
    check(all(any(S[i] != S[(i + d) % len(S)] for i in range(len(S)))
              for d in range(1, len(S)) if len(S) % d == 0), "[B] S primitive (for the m! division)")
    root = verts[0]
    idx = {v: i for i, v in enumerate(verts)}  # root = index 0, delete row/col 0
    m = len(verts) - 1
    # Matrix-tree for in-arborescences toward root: minor of M with
    # M[i][j] = -mult(j -> i) (i != j), M[i][i] = indeg(i); the transpose of
    # the out-Laplacian, which has the same minors on a Eulerian graph.
    lap = [[Fraction(0) for _ in range(len(verts))] for _ in range(len(verts))]
    for v in verts:
        lap[idx[v]][idx[v]] = indeg[v]
    for (a, b) in edges:  # a -> b contributes -1 at (row b, col a)
        lap[idx[b]][idx[a]] -= 1
    sub = [[lap[i][j] for j in range(1, len(verts))] for i in range(1, len(verts))]
    det = Fraction(1)
    for i in range(m):
        piv = next((r for r in range(i, m) if sub[r][i] != 0), None)
        check(piv is not None, "[B] arborescence minor nonsingular")
        if piv != i:
            sub[i], sub[piv] = sub[piv], sub[i]
            det = -det
        det *= sub[i][i]
        for r in range(i + 1, m):
            f = sub[r][i] / sub[i][i]
            if f:
                for c in range(i, m):
                    sub[r][c] -= f * sub[i][c]
    t = det
    check(t.denominator == 1, "[B] arborescence count integral")
    occ = int(t) * prod_fact(outdeg, verts)
    div = 1
    for w, mm in cnt.items():
        div *= factorial(mm)
    check(occ % div == 0, "[B] occurrence/word division integral")
    return occ // div, int(t), div


def prod_fact(outdeg, verts):
    r = 1
    for v in verts:
        r *= factorial(outdeg[v] - 1)
    return r


def forced_walk_check(S, L, B):
    """Directly verify the forced-walk mechanism of Lemma 2.1(2) on a
    scaled case: light path contiguous, remaining trail forced."""
    p = len(B)
    cnt = cyc_windows(S, L)
    h = len(S)
    # vertices are (L-1)-mers
    out = defaultdict(list)  # tail -> list of (head, multiplicity)
    for w, m in cnt.items():
        out[w[:-1]].append((w[1:], m))
    # light = multiplicity-1 edges on junction vertices (containing G)
    # Check every internal vertex of the light path has out=in=1.
    light_tails = [v for v in out if v.count("G") == 0 and False]
    # Find a multiplicity-1 edge with a G-containing tail.
    g1 = [w for w, m in cnt.items() if m == 1 and "G" in w]
    check(len(g1) == 2 * L - 2, "[B] exactly 2L-2 multiplicity-1 G windows")
    # light internal vertices: all (L-1)-mers containing G except the two ends
    ends = set()
    for w in g1:
        ends.add(w[:-1])
        ends.add(w[1:])
    internal = {w[:-1] for w in g1} | {w[1:] for w in g1}
    # adjacency among light edges
    light_next = {w[:-1]: w[1:] for w in g1}
    check(len(light_next) == len(g1), "[B] light edges form a path (no repeated tail)")
    starts = [v for v in light_next if v not in set(light_next.values())]
    check(len(starts) == 1, "[B] light path has one start")
    # walk the path
    v = starts[0]
    seen = [v]
    while v in light_next:
        v = light_next[v]
        seen.append(v)
    check(len(seen) == 2 * L - 1, "[B] light path length 2L-2")
    # internal vertices have total out-degree 1 and in-degree 1
    total_out = defaultdict(int)
    total_in = defaultdict(int)
    for w, m in cnt.items():
        total_out[w[:-1]] += m
        total_in[w[1:]] += m
    check(all(total_out[v] == 1 and total_in[v] == 1 for v in seen[1:-1]),
          "[B] light internal vertices degree 1")
    # Entry (last vertex) is v_0, start is the exit vertex v_{p-L+1}
    check(seen[0] == (B + B)[p - L + 1: p], "[B] light start = v_{p-L+1}")
    check(seen[-1] == (B + B)[0: L - 1], "[B] light end = v_0")
    # Remaining graph after removing the light edges: simulate the forced
    # trail from the light end to the light start.
    rem = {}
    for w, m in cnt.items():
        if w in set(g1):
            m -= 1
        if m:
            rem[w] = m
    cur = seen[-1]
    steps = 0
    forced = True
    while rem:
        outs = [(w, m) for w, m in rem.items() if w[:-1] == cur]
        if len(outs) != 1:
            forced = False
            break
        w, m = outs[0]
        rem[w] = m - 1
        if rem[w] == 0:
            del rem[w]
        cur = w[1:]
        steps += 1
    check(forced, "[B] remaining trail forced at every step")
    check(steps == h - (2 * L - 2), "[B] forced trail uses all remaining edges")
    check(cur == seen[0], "[B] forced trail ends at light start")


def block_B():
    cases = [(5, 3), (6, 3), (7, 3), (8, 4), (9, 4), (10, 4), (11, 4), (12, 5)]
    for (L, lp) in cases:
        B = de_bruijn_fkm(lp)
        p = len(B)
        check(p == 2 ** lp, f"[B] |B| = 2^l' (L={L})")
        check(set(B) == {"A", "C"}, f"[B] B over {{A,C}} (L={L})")
        ext = B + B[: lp - 1]
        check(len({ext[i: i + lp] for i in range(p)}) == p, f"[B] B de Bruijn (L={L})")
        check(p >= L, f"[B] p >= L (L={L})")
        S = B + B + "G" * (L - 1)
        h = len(S)
        check(h == 2 * p + L - 1, f"[B] h = 2p+L-1 (L={L})")
        cnt = cyc_windows(S, L)
        check(len(cnt) == p + 2 * L - 2, f"[B] s = p+2L-2 (L={L})")
        extB = B + B[: L - 1]
        bwins = [extB[i: i + L] for i in range(p)]
        check(len(set(bwins)) == p, f"[B] B^inf windows distinct (L={L})")
        for x in range(p):
            check(cnt[bwins[x]] == (2 if x <= p - L else 1),
                  f"[B] multiplicity pattern x={x} (L={L})")
        jw = [w for w in cnt if "G" in w]
        check(len(jw) == 2 * L - 2 and all(cnt[w] == 1 for w in jw),
              f"[B] junction windows (L={L})")
        check(all("G" not in w for w in bwins), f"[B] B windows G-free (L={L})")
        # (L-1)-mers
        bm = mers(B, L - 1)
        check(len(set(bm)) == p, f"[B] B (L-1)-mers distinct (L={L})")
        sm = mers(S, L - 1)
        junction_int = sm[2 * p - L + 2: 2 * p + L - 1]
        check(len(junction_int) == 2 * L - 3, f"[B] junction internal count (L={L})")
        check(len(set(junction_int)) == 2 * L - 3, f"[B] junction internals distinct (L={L})")
        check(all("G" in w for w in junction_int), f"[B] junction internals contain G (L={L})")
        check(not (set(junction_int) & set(bm)), f"[B] junction internals disjoint (L={L})")
        check(sm[2 * p - L + 1] == bm[p - L + 1], f"[B] exit vertex (L={L})")
        check(sm[0] == bm[0], f"[B] entry vertex (L={L})")
        # primitivity
        check(all(any(S[i] != S[(i + d) % h] for i in range(h))
                  for d in range(1, h) if h % d == 0), f"[B] S primitive (L={L})")
        # singleton fibre at the word level by BEST theorem + m! correction
        total, arb, div = best_count(S, L)
        check(total == 1, f"[B] singleton fibre, word-level BEST count = 1 (L={L}, got {total})")
        check(div == 2 ** sum(1 for w, mm in cnt.items() if mm == 2),
              f"[B] prod m_w! = 2^#doubled (L={L})")
        # forced-walk mechanism
        forced_walk_check(S, L, B)


# ---------------------------------------------------------------- [C]
def suffix_R(L):
    terms = [Fraction(comb(L, j)) * Fraction(-1, 60) ** j for j in range(L + 1)]
    suf = [Fraction(0)] * (L + 2)
    for j in range(L, -1, -1):
        suf[j] = suf[j + 1] + terms[j]
    return suf


def block_C():
    beta = Fraction(1, 56)
    # exact identity: kept sum on the constant input equals full - (60/56)^L R_k
    for (L, k) in [(6, 1), (6, 3), (10, 2), (10, 5), (12, 4), (40, 5)]:
        kept = beta ** L * sum(
            Fraction(comb(L, mm)) * 60 ** mm * (-1) ** (L - mm)
            for mm in range(L - k + 1, L + 1))
        full = Fraction(59, 56) ** L
        Rk = suffix_R(L)[k]
        check(full - kept == Fraction(60, 56) ** L * Rk, f"[C] truncation identity (L={L},k={k})")

    # grid err(L,k) > 1/(64 K(L)) for all k <= L/16
    for L in [16, 20, 24, 30, 40, 50, 60, 80, 100, 200, 400]:
        suf = suffix_R(L)
        tol = Fraction(1, 64 * K_of(L))
        for k in range(0, L // 16 + 1):
            err = Fraction(60, 56) ** L * abs(suf[k])
            check(err > tol, f"[C] err > tol (L={L},k={k})")
        mk = next(k for k in range(0, L + 1) if Fraction(60, 56) ** L * abs(suf[k]) < tol)
        if L <= 100:  # the note claims the stronger min-k >= L/8 only on this grid
            check(Fraction(mk) >= Fraction(L, 8), f"[C] minimal k >= L/8 (L={L})")

    # repair of the final comparison: f(L) = 2^{109L/1320} 32/(L+1) is
    # increasing for L >= 400 and f(400) > 1, both by exact integers.
    # f(400) > 1  <=>  2^{43600} * 32^{1320} > 401^{1320}
    check(2 ** (109 * 400) * 32 ** 1320 > 401 ** 1320, "[C] f(400) > 1 exact")
    # f increasing: 2^{109/1320} > (L+2)/(L+1) for all L >= 400; lhs increasing
    # exponent, rhs decreasing, so check L = 400 exactly:
    # 2^{109} > (402/401)^{1320}  <=>  2^{109} 401^{1320} > 402^{1320}
    check(2 ** 109 * 401 ** 1320 > 402 ** 1320, "[C] f increasing at 400 exact")

    # subset counts per candidate: sum_{j<k} C(L,j) >= C(L, floor(L/16))
    for L in [400, 401, 640, 1000]:
        k = L // 16 + 1
        check(sum(comb(L, j) for j in range(k)) >= comb(L, L // 16),
              f"[C] kept terms >= C(L, floor(L/16)) (L={L})")


# ---------------------------------------------------------------- [D]
def block_D(K400):
    # a = u + 2l + 8 <= 3 L u for u >= 3, 0 <= l <= L (endpoints, linear in l)
    for u in range(3, 65):
        for L in range(2, 130):
            check(u + 8 <= 3 * L * u, "[D] a endpoint l=0")
            check(u + 2 * L + 8 <= 3 * L * u, "[D] a endpoint l=L")
    # C_eff = 147456 suffices: the needed inequality is
    #   C_eff U^2 u/(3L) >= 16384 V^l a
    # which follows from U^2 >= L^2 V^L, a <= 3Lu and C_eff V^{L-l} >= 147456.
    for L in [2, 3, 7, 400, 401]:
        for l in range(0, min(L, 30) + 1):
            U2 = Fraction(L * L) * V ** L
            Ceff = Fraction(147456)
            lhs = Ceff * U2 * 3 / (3 * L)          # u = 3, a = 3 L u
            rhs = 16384 * V ** l * 3 * L
            check(lhs >= rhs, f"[D] C_eff=147456 suffices (L={L},l={l})")
    check(CPRIME >= 147456, "[D] C' >= 147456")
    # entropy ingredients, exact
    check(Fraction(16, 15) ** 45 >= 16, "[D] (16/15)^45 >= 16")
    check(V ** 12 <= 2, "[D] V^12 <= 2")
    check(Fraction(15, 14) ** 11 >= 2, "[D] (15/14)^11 >= 2")
    check(Fraction(21, 20) ** 15 >= 2, "[D] (21/20)^15 >= 2")
    check(50 ** 25 >= 4 * 47 ** 25, "[D] 50^25 >= 4*47^25")
    # endpoint L=400, k=25
    L, k = 400, 25
    err = Fraction(60, 56) ** L * abs(suffix_R(L)[k])
    check(err > Fraction(1, 64 * K400), "[D] err(400,25) > 1/(64K(400))")
    # subset total at minimal scale, corrected to the stated C(400,25)
    h400 = 16777615
    s400 = 8389406
    N = N7(h400, 400, 7, CPRIME)
    check(s400 * comb(400, 25) > 1000 * (N * 400), "[D] s*C(400,25) > 1000*N_7*400")
    check(s400 * comb(400, 24) > 1000 * (N * 400), "[D] s*C(400,24) > 1000*N_7*400")


# ---------------------------------------------------------------- [E]
def block_E(K, p, s, L=400):
    check(s == p + 2 * L - 2, "[E] s = p+2L-2")
    check(Fraction(s, 3) > 10000 * Fraction(2 * L - 1, 3), "[E] s/3 > 10000(2L-1)/3")
    check(Fraction(p, 2 * L - 1) > 10000, "[E] p/(2L-1) > 10000")
    check(s >= p and p >= Fraction(K, 3), "[E] s >= p >= K/3")


# ---------------------------------------------------------------- [F]
def block_F():
    # n1 = floor(n/2) >= n/3 for n >= 2
    check(all(n // 2 * 3 >= n for n in range(2, 200)), "[F] n1 >= n/3")
    # support separation at the interface: p(w) >= 1/h and u = 1/(64U),
    # U >= h  =>  1/h - u > 2u  (so the threshold 2u separates exactly).
    for h in [2, 3, 10, 400, 16777615]:
        U = h
        u = Fraction(1, 64 * U)
        check(Fraction(1, h) - u > 2 * u, f"[F] support separation (h={h})")
    # interface tolerance at u = 7 is 2^-7 = 1/128
    check(Fraction(1, 2 ** 7) == Fraction(1, 128), "[F] 2^-7 = 1/128")


def main():
    K, lp, p, h, s = block_A()
    block_B()
    block_C()
    block_D(K)
    block_E(K, p, s)
    block_F()
    print(f"verify_506_x7_sparse_audit: ALL {CHECKS} exact checks pass")
    print(f"  L=400: K={K}, l'={lp}, p={p}, h={h}, s={s}")


if __name__ == "__main__":
    main()
