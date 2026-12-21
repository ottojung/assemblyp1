#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-span3-506.md (#506, O1).

Written from scratch for the independent audit (no code from the packet
verifier is used): words are Python strings over {A, C}, pattern tables are
dictionaries keyed by letter tuples, and the expensive searches use the
conditional-table identity for binary words with equal pair marginals
(derived and cross-checked against the direct tables inside the script).

Standard library only; exact integers and Fractions; no floating point in
any decision.  Every check is counted; the total is pinned at the end and
asserted; every block failure raises (fatal).  The finite statements are
complete only for the stated bounds.  This script checks no analytical
proof of the note.
"""

import math
import resource
import sys
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = 0
CHECKS_PINNED = 570  # default run


def check(condition, name):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + name)


def check_eq(got, want, name):
    check(got == want, "%s: got %r want %r" % (name, got, want))


# ------------------------------------------------------------------ words

L = 400
P_LEN = 401
MARK_X = (0, 3, 7)
MARK_Y = (0, 3, 397)


def marker_word(markers, length):
    w = ["A"] * length
    for c in markers:
        w[c % length] = "C"
    return "".join(w)


X_WORD = marker_word(MARK_X, P_LEN)
Y_WORD = marker_word(MARK_Y, P_LEN)


def windows(w, length):
    n = len(w)
    ww = w + w
    return [ww[i:i + length] for i in range(n)]


def pattern_table(w, offsets):
    """Counter of the letter tuples at positions x + a for a in offsets."""
    n = len(w)
    ww = w + w
    out = Counter()
    for x in range(n):
        out[tuple(ww[x + a] for a in offsets)] += 1
    return out


def is_primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[:d] * (n // d):
            return False
    return True


def rotations(w):
    n = len(w)
    return {w[i:] + w[:i] for i in range(n)}


# ------------------------------------------------------------------ block A

def block_A():
    """The pair (X, Y) as two simple edge-disjoint cycles of one bouquet."""
    check(P_LEN == 401 and L == 400, "the instance is p = 401, L = 400")
    # p prime by trial division up to sqrt(p)
    check(all(P_LEN % d for d in range(2, math.isqrt(P_LEN) + 1)),
          "p = 401 is prime")
    check_eq(Counter(X_WORD), Counter({"A": 398, "C": 3}), "letter counts of X")
    check_eq(Counter(Y_WORD), Counter({"A": 398, "C": 3}), "letter counts of Y")
    check(is_primitive(X_WORD), "X primitive")
    check(is_primitive(Y_WORD), "Y primitive")
    check(X_WORD != Y_WORD, "X != Y")
    check(Y_WORD not in rotations(X_WORD), "X is not a rotation of Y")

    wx = windows(X_WORD, L)
    wy = windows(Y_WORD, L)
    check_eq(len(set(wx)), P_LEN, "401 distinct L-windows of X (X simple)")
    check_eq(len(set(wy)), P_LEN, "401 distinct L-windows of Y (Y simple)")
    check_eq(len(set(wx) & set(wy)), 0, "X and Y share no L-window")

    vx = set(windows(X_WORD, L - 1))
    vy = set(windows(Y_WORD, L - 1))
    check_eq(len(vx), P_LEN, "401 distinct (L-1)-mers of X")
    check_eq(len(vy), P_LEN, "401 distinct (L-1)-mers of Y")
    shared = "AA" + "C" + "A" * 393 + "C" + "AA"
    check_eq(vx & vy, {shared}, "the one shared vertex is A^2 C A^393 C A A")

    # pair marginals at every one of the 401 lags (the packet verifier
    # checks only 0..L-1)
    for t in range(P_LEN):
        check_eq(pattern_table(X_WORD, (0, t)), pattern_table(Y_WORD, (0, t)),
                 "pair marginal at lag %d" % t)
    # translation identity for offset pairs, on a deterministic sample
    for (a, b) in ((5, 250), (0, 399), (123, 377), (0, 0), (7, 8), (200, 201),
                   (1, 398), (399, 0)):
        d = (b - a) % P_LEN
        check_eq(pattern_table(X_WORD, (a, b)), pattern_table(X_WORD, (0, d)),
                 "pair translation identity at (%d,%d)" % (a, b))
        check_eq(pattern_table(X_WORD, (a, b)), pattern_table(Y_WORD, (a, b)),
                 "pair marginal at offsets (%d,%d)" % (a, b))


# ------------------------------------------------------------------ block B

def block_B():
    """Separation structure: r0 = 3, exhaustive triple scan, A3* witness."""
    check_eq(Counter(X_WORD), Counter(Y_WORD), "degree 1 agrees (letter counts)")

    # The scan: triples (0, s, t), 1 <= s < t <= L-1.  For binary words with
    # equal pair marginals at every lag, the table at (0, s, t) is determined,
    # up to a part common to both words, by the multiset of pairs
    # (w[x+s], w[x+t]) over the three x with w[x] = 1 (condition on the first
    # coordinate and use that the (s, t) pair totals agree).  This identity
    # is cross-checked against the direct table below.
    def marker_bits(markers):
        b = [0] * P_LEN
        for c in markers:
            b[c] = 1
        return b

    bx, by = marker_bits(MARK_X), marker_bits(MARK_Y)

    def cond_sig(bits, s, t):
        return tuple(sorted((bits[(z + s) % P_LEN], bits[(z + t) % P_LEN])
                            for z in range(P_LEN) if bits[z]))

    # cross-check the identity on a deterministic sample of triples
    for (s, t) in ((1, 2), (3, 7), (3, 8), (1, 399), (100, 300), (394, 398)):
        direct = pattern_table(X_WORD, (0, s, t)) == pattern_table(Y_WORD, (0, s, t))
        via_sig = cond_sig(bx, s, t) == cond_sig(by, s, t)
        check(direct == via_sig, "conditional identity at (%d,%d)" % (s, t))

    sep = []
    tested = 0
    for s in range(1, L - 1):
        for t in range(s + 1, L):
            tested += 1
            if cond_sig(bx, s, t) != cond_sig(by, s, t):
                sep.append((s, t))
    check_eq(tested, 399 * 398 // 2, "79401 triples scanned")
    check_eq(tested, 79401, "79401 is C(399,2)")
    check_eq(tuple(sep), ((3, 7), (3, 397), (4, 7), (4, 398), (394, 397),
                          (394, 398)), "exactly the six separating triples")
    check_eq(sorted(t for (_, t) in sep), [7, 7, 397, 397, 398, 398],
             "spans of the separating triples")
    check_eq(max(t for (_, t) in sep), L - 2, "maximal separating span is L-2")
    check(all(t != L - 1 for (_, t) in sep), "no separating triple has span L-1")
    full = [t for t in range(1, L - 1)
            if pattern_table(X_WORD, (0, t, L - 1))
            != pattern_table(Y_WORD, (0, t, L - 1))]
    check_eq(full, [], "no full-span triple separates (direct tables)")
    check_eq(len(range(1, L - 1)), 398, "398 full-span triples were tested")

    # r0 = 3: degree 1 agrees, degree 2 agrees, degree 3 separates
    def bit_table(w, offsets):
        return {tuple(1 if ch == "C" else 0 for ch in key): v
                for key, v in pattern_table(w, offsets).items()}

    check_eq(bit_table(X_WORD, MARK_X),
             {(0, 0, 0): 394, (0, 0, 1): 2, (0, 1, 0): 2, (1, 0, 0): 2,
              (1, 1, 1): 1}, "triple counts at (0,3,7) in X")
    check_eq(bit_table(Y_WORD, MARK_X),
             {(0, 0, 0): 395, (0, 0, 1): 1, (0, 1, 0): 1, (0, 1, 1): 1,
              (1, 0, 0): 1, (1, 0, 1): 1, (1, 1, 0): 1},
             "triple counts at (0,3,7) in Y")
    check(pattern_table(X_WORD, MARK_X) != pattern_table(Y_WORD, MARK_X),
          "(0,3,7) separates")
    check_eq(pattern_table(X_WORD, (0, 3, 8)), pattern_table(Y_WORD, (0, 3, 8)),
             "(0,3,8) agrees")
    check(3 <= L, "r0 = 3 is within [1, L]")

    # A3*: the witness pattern (C,C,C) at (0,3,7) has e_X = 1, e_Y = 0,
    # d_h = M*e_X + e_Y = M and N_P = |p d_h - e_X h| = p.
    M = 4 ** 99 - 1
    h = 401 * 4 ** 99
    e_x = pattern_table(X_WORD, MARK_X)[("C", "C", "C")]
    e_y = pattern_table(Y_WORD, MARK_X)[("C", "C", "C")]
    check_eq(e_x, 1, "e_X(CCC) = 1")
    check_eq(e_y, 0, "e_Y(CCC) = 0")
    d_h = M * e_x + e_y
    n_p = abs(P_LEN * d_h - e_x * h)
    check_eq(n_p, P_LEN, "N_P = 401 at the witness")
    alpha = Fraction(59, 56)
    span = 7
    q = L - span
    var_exact = 9 * alpha ** 6 / q + Fraction(1, 4)
    c_prime = 1252698796
    check(560 * var_exact * L < c_prime,
          "560 Var_P L < C' at the exact q = L - span = 393")
    check(n_p ** 2 >= 560 * var_exact * L / c_prime,
          "N_P^2 >= 560 Var_P L/C' (S in A3*)")
    # the pre-repair displayed value was Var_3 = 9 alpha^6/(L-3) + 1/4 (the
    # degree, not the span); it is smaller than the exact Var_P, so it did
    # not by itself imply the A3* inequality.  Both are far below N_P^2.
    var_note = 9 * alpha ** 6 / (L - 3) + Fraction(1, 4)
    check(var_note < var_exact, "Var at q = L-3 is smaller than at q = L-7")
    check(560 * var_note * L < c_prime, "the pre-repair threshold < 1 too")


# ------------------------------------------------------------------ block C

def block_C():
    """The bouquet window multiset and the fibre mechanism at a small scale."""
    M = 4 ** 99 - 1
    check_eq(M + 1, 4 ** 99, "M + 1 = 4^99")
    check(math.gcd(M, 1) == 1, "gcd(M, 1) = 1")
    c_x = Counter(windows(X_WORD, L))
    c_y = Counter(windows(Y_WORD, L))

    def rotate_to_shared(w, other, length):
        vw = windows(w, length - 1)
        vo = set(windows(other, length - 1))
        x0 = next(i for i, v in enumerate(vw) if v in vo)
        # put the shared vertex at index p-(length-1), so that the
        # (length-1)-mer preceding the junction is exactly the vertex
        r = (x0 - (len(w) - (length - 1))) % len(w)
        wr = w[r:] + w[:r]
        return wr, windows(wr, length - 1)[len(w) - (length - 1)]

    xr, vx = rotate_to_shared(X_WORD, Y_WORD, L)
    yr, vy = rotate_to_shared(Y_WORD, X_WORD, L)
    check_eq(vx, vy, "the two petals are rotated to the same shared vertex")
    check_eq(vx, "AA" + "C" + "A" * 393 + "C" + "AA", "the shared vertex is exact")
    for m in (2, 3):
        s = xr * m + yr
        check_eq(len(s), (m + 1) * P_LEN, "bouquet length at m=%d" % m)
        check_eq(Counter(windows(s, L)),
                 Counter({k: m * v for k, v in c_x.items()}) + c_y,
                 "window multiset is m c_X + c_Y at m=%d" % m)
        # the same identity fails at a misaligned junction (why the
        # alignment is needed), for m = 2
        if m == 2:
            bad = X_WORD * m + Y_WORD
            check(Counter(windows(bad, L))
                  != Counter({k: m * v for k, v in c_x.items()}) + c_y,
                  "an unaligned junction does not give the bouquet spectrum")
    check(is_primitive(X_WORD * 2 + Y_WORD), "the m=2 bouquet is primitive")

    # small figure-eight: L0 = 5, X0 = 000111, Y0 = 001011
    l0 = 5
    x0 = "000111"
    y0 = "001011"
    check_eq(len(set(windows(x0, l0 - 1))), len(x0), "X0 is a simple cycle")
    check_eq(len(set(windows(y0, l0 - 1))), len(y0), "Y0 is a simple cycle")
    check_eq(len(set(windows(x0, l0 - 1)) & set(windows(y0, l0 - 1))), 1,
             "X0, Y0 share exactly one vertex")
    check_eq(len(set(windows(x0, l0)) & set(windows(y0, l0))), 0,
             "X0, Y0 are edge-disjoint")
    x0r, _ = rotate_to_shared(x0, y0, l0)
    y0r, _ = rotate_to_shared(y0, x0, l0)
    check_eq(len(euler_spellings(x0r * 2 + y0r, l0)), 1,
             "fibre is a singleton at (m, m2) = (2, 1)")
    check_eq(len(euler_spellings(x0r * 2 + y0r * 2, l0)), 2,
             "fibre has two words at (2, 2) (the two binary necklaces)")


def euler_spellings(word, l0):
    """All circular words with the same length-l0 window multiset as `word`.

    Every such word is an Euler circuit of the window multigraph, so the
    backtracking over unused window occurrences is exhaustive."""
    spectrum = Counter(windows(word, l0))
    edges = []
    for w, k in spectrum.items():
        edges.extend([w] * k)
    total = len(edges)
    adj = defaultdict(list)
    for idx, e in enumerate(edges):
        adj[e[:-1]].append(idx)
    used = [False] * total
    found = set()

    def canon(w):
        n = len(w)
        return min(w[i:] + w[:i] for i in range(n))

    def dfs(v, spelled, depth):
        if depth == total:
            # the circular word has length total; the linear spelling has
            # total + l0 - 1 letters, its last l0 - 1 being the wrap-around
            found.add(canon(spelled[:total]))
            return
        for idx in adj[v]:
            if not used[idx]:
                used[idx] = True
                e = edges[idx]
                dfs(e[1:], spelled + e[-1], depth + 1)
                used[idx] = False

    for idx, e in enumerate(edges):
        used[idx] = True
        dfs(e[1:], e, 1)
        used[idx] = False
    return found


# ------------------------------------------------------------------ block D

def block_D():
    """Branch parameters: R3, (D), N_7, the eligible chain and J = 1."""
    v_num, v_den = 3307, 3136
    num = L * L * v_num ** L
    den = v_den ** L
    k = math.isqrt(num // den)
    while k * k * den < num:
        k += 1
    while (k - 1) * (k - 1) * den >= num:
        k -= 1
    check_eq(k, 16356417, "K at L = 400")
    check((k - 1) ** 2 * den < num <= k * k * den, "K is the exact ceiling")

    D = 4 ** L
    t = math.isqrt(math.isqrt(D * k * L))
    while t ** 4 < D * k * L:
        t += 1
    while (t - 1) ** 4 >= D * k * L:
        t -= 1
    k4 = max(64 * k, t)
    check_eq(k4, 457021018860390896653427120938196211334293993428018143940742737,
             "K4 at L = 400")
    check_eq(k4, t, "K4 is the fourth-root branch at L = 400")
    check(t ** 4 >= D * k * L and (t - 1) ** 4 < D * k * L,
          "t is the exact fourth-root ceiling")

    m = 4 ** 99 - 1
    h = 401 * 4 ** 99
    check_eq(str(h),
             "161095538936963775123081699757201550902850850126724981738962944",
             "h in decimal")
    check(k <= h < k4, "h lies in R3 = {K <= h < K4}")
    check(h ** 4 >= L * D, "(D): h^4 >= L 4^L")
    check(k ** 4 < L * D, "(D) fails at the R3 minimum h = K")

    cq3 = 22548731222
    B = D
    n7 = -(-cq3 * B ** 4 * 3 // L)
    check((n7 - 1) * L < cq3 * B ** 4 * 3 <= n7 * L, "N_7 is the exact ceiling")
    check_eq(len(str(n7)), 972, "N_7 has 972 decimal digits")
    check_eq(str(n7)[:15], "334325496342061", "N_7 leading digits")
    check(n7 >= 4 * D, "N_7 >= 4D, hence D <= n/4")

    lo = -(-(7 * h) // 8)
    hi = (9 * h) // 8
    a_min = (lo + P_LEN - 1) // P_LEN - 1
    a_max = hi // P_LEN - 1
    check_eq(a_min, 14 * 4 ** 97 - 1, "chain lower endpoint")
    check_eq(a_max, 18 * 4 ** 97 - 1, "chain upper endpoint")
    check_eq(a_max - a_min + 1, 4 ** 98 + 1, "chain length")
    check(P_LEN * (a_min + 1) >= lo and P_LEN * a_min < lo,
          "a_min is minimal (H = p(a+1) >= 7h/8, one less is below)")
    check(P_LEN * (a_max + 1) <= hi and P_LEN * (a_max + 2) > hi,
          "a_max is maximal (H <= 9h/8, one more is above)")
    check(a_min <= m <= a_max, "a = M is on the chain (H = h)")
    # the runtime cap U: U is the largest integer with C U^4 u <= n L, so
    # U >= B = 4^L at n = N_7; the chain range [L, U] does not cut
    # [7h/8, 9h/8].
    check(9 * h <= 8 * 4 ** L, "9h/8 <= 4^L <= U (the cap does not bind)")
    check(L <= 7 * h // 8, "L <= 7h/8 (the lower cap does not bind)")

    sample = sorted({a_min, a_max, m, a_min + 1, a_max - 1,
                     a_min + (a_max - a_min) // 3,
                     a_min + 2 * (a_max - a_min) // 3})
    for a in sample:
        H = P_LEN * (a + 1)
        check(7 * h <= 8 * H <= 9 * h, "H in [7h/8, 9h/8] at a=%d" % a)
        check_eq(H % P_LEN, 0, "H is a multiple of p at a=%d" % a)
        check_eq((2 * H + h) // (2 * h), 1, "round(H/h) = 1 at a=%d" % a)
        check_eq(((a + 1) * m * 2 + (m + 1)) // (2 * (m + 1)), a,
                 "round(H M/h) = a at a=%d" % a)
        check_eq(H, P_LEN * (a + 1), "sum_w c_H(w) = p(a+1) = H at a=%d" % a)
    # a non-multiple of p is not eligible: the counts round to a 1_X + 1_Y
    for a in sample[:4]:
        H = P_LEN * (a + 1) + 1
        a_round = (2 * H * m + h) // (2 * h)
        check_eq(P_LEN * (a_round + 1), H - 1,
                 "H = p(a+1)+1 rounds to total H-1, not H (ineligible)")
    # consecutive chain elements differ by 1_X
    for a in sample[:4]:
        H = P_LEN * (a + 1)
        a1 = (2 * H * m + h) // (2 * h)
        a2 = (2 * (H + P_LEN) * m + h) // (2 * h)
        check_eq(a2 - a1, 1, "consecutive chain elements differ by one lap of X")


# ------------------------------------------------------------------ block E

def block_E():
    """The p = 401 census of shared-one three-marker pairs."""
    sets = [(0, a, b) for a in range(1, P_LEN) for b in range(a + 1, P_LEN)]
    check_eq(len(sets), 79800, "79800 three-marker sets")

    def diff_key(mk):
        d = Counter()
        for i in range(3):
            for j in range(3):
                if i != j:
                    d[(mk[j] - mk[i]) % P_LEN] += 1
        return tuple(sorted(d.items()))

    # the difference multiset is the packet verifier's pair-signature
    # (n_t for t = 0..p-1, t = 0 counting the three markers themselves)
    def full_sig(mk):
        bits = [0] * P_LEN
        for c in mk:
            bits[c] = 1
        return tuple(sum(1 for c in mk if bits[(c + t) % P_LEN]) for t in range(P_LEN))

    for mk in ((0, 1, 2), (0, 3, 397), (0, 100, 250)):
        d = Counter()
        for i in range(3):
            for j in range(3):
                if i != j:
                    d[(mk[j] - mk[i]) % P_LEN] += 1
        want = [3] + [d[t] for t in range(1, P_LEN)]
        check_eq(tuple(want), full_sig(mk), "difference key = full pair signature")

    groups = defaultdict(list)
    for mk in sets:
        groups[diff_key(mk)].append(mk)
    check_eq(len(groups), 13400, "pair-signature groups")
    check_eq(sum(len(g) for g in groups.values()), 79800, "all sets grouped")

    def bits_of(mk):
        b = [0] * P_LEN
        for c in mk:
            b[c] = 1
        return b

    def canon(mk):
        return min(tuple(sorted((c - d) % P_LEN for c in mk)) for d in mk)

    def vertices(mk):
        b = bits_of(mk)
        out = set()
        for x in range(P_LEN):
            rel = []
            for c in mk:
                r = (c - x) % P_LEN
                if r <= L - 2:
                    rel.append(r)
            out.add(tuple(sorted(rel)))
        return out

    # cross-check the relative-tuple vertex encoding against the window
    # strings on the pair (X, Y)
    vx = vertices(MARK_X)
    vy = vertices(MARK_Y)
    check_eq(len(vx), P_LEN, "401 vertices of X in the relative encoding")
    check_eq(vx & vy, {(2, 396)},
             "the shared vertex is (2, 396) in the relative encoding")

    shared = []
    for g in groups.values():
        if len(g) < 2:
            continue
        cache = {}
        vs = []
        for mk in g:
            key = canon(mk)
            if key not in cache:
                cache[key] = vertices(mk)
            vs.append(cache[key])
        for i in range(len(g)):
            vi = vs[i]
            for j in range(i + 1, len(g)):
                if len(vi & vs[j]) == 1:
                    shared.append((g[i], g[j]))
    check_eq(len(shared), 1782, "shared-one three-marker pairs")

    # Equal pair marginals hold inside a group, so for the triples below the
    # full table comparison is equivalent to comparing the part with the
    # fixed coordinate at a marker (conditional identity, cross-checked in
    # block B on the explicit pair).
    def bit(b, i):
        return b[i % P_LEN]

    nofull = []
    full_sep = 0
    for (P, Q) in shared:
        bp, bq = bits_of(P), bits_of(Q)
        separated = False
        for t in range(1, L - 1):
            # (0, t, L-1): z = x + (L-1) = x - 2, so x = z + 2
            sp = tuple(sorted((bit(bp, z + 2), bit(bp, z + t + 2)) for z in P))
            sq = tuple(sorted((bit(bq, z + 2), bit(bq, z + t + 2)) for z in Q))
            if sp != sq:
                separated = True
                break
        if separated:
            full_sep += 1
        else:
            nofull.append((P, Q))
    check_eq(full_sep, 27, "shared-one pairs with a full-span separating triple")
    check_eq(len(nofull), 1755, "shared-one pairs without one")

    # direct-table cross-check of the conditional comparison on a sample
    for (P, Q) in nofull[:3] + [(MARK_X, MARK_Y)]:
        wp, wq = marker_word(P, P_LEN), marker_word(Q, P_LEN)
        direct = any(pattern_table(wp, (0, t, L - 1))
                     != pattern_table(wq, (0, t, L - 1))
                     for t in range(1, L - 1))
        check(not direct, "no full-span triple separates the sample pair directly")

    def small_witness(P, Q):
        bp, bq = bits_of(P), bits_of(Q)
        for span in range(2, 16):
            for a in range(0, min(L - span, 6) + 1):
                for mid in range(a + 1, a + span):
                    q = mid - a
                    sp = tuple(sorted((bit(bp, z + q), bit(bp, z + span)) for z in P))
                    sq = tuple(sorted((bit(bq, z + q), bit(bq, z + span)) for z in Q))
                    if sp != sq:
                        return (a, mid, a + span)
        return None

    witnesses = {pq: small_witness(*pq) for pq in nofull}
    wit = sum(1 for w in witnesses.values() if w is not None)
    check_eq(wit, 45, "no-full-span pairs with a witness of span <= 15, min <= 6")
    check_eq(len(nofull) - wit, 1710, "no-full-span pairs without such a witness")
    check(witnesses[(MARK_X, MARK_Y)] is not None,
          "the pinned pair itself has such a witness")

    def dset_pair_set(P):
        return frozenset(((y - x) % P_LEN, (z - x) % P_LEN)
                         for x in P for y in P for z in P)

    eq3 = sum(1 for (P, Q) in shared if dset_pair_set(P) == dset_pair_set(Q))
    check_eq(eq3, 0, "shared-one pairs with equal ordered difference-pair sets")
    check_eq(sum(1 for _ in shared), 1782, "the shared list has 1782 entries")

    at398 = 0
    for (P, Q) in nofull:
        bp, bq = bits_of(P), bits_of(Q)
        found = False
        for s in range(1, L - 2):
            sp = tuple(sorted((bit(bp, z + 3), bit(bp, z + s + 3)) for z in P))
            sq = tuple(sorted((bit(bq, z + 3), bit(bq, z + s + 3)) for z in Q))
            if sp != sq:
                found = True
                break
        at398 += found
    check_eq(at398, 9, "no-full-span pairs separating at span L-2")


# ------------------------------------------------------------------ block F

def block_F():
    """The exact optimal full-window joint weight at a small instance."""
    # Two-letter alphabet, L = 2.  A symmetric stochastic kernel K and its
    # exact inverse M.
    K = [[Fraction(3, 4), Fraction(1, 4)],
         [Fraction(1, 4), Fraction(3, 4)]]

    def mat_inv(A):
        n = len(A)
        aug = [row[:] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
        for col in range(n):
            piv = next(r for r in range(col, n) if aug[r][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [x / pv for x in aug[col]]
            for r in range(n):
                if r != col and aug[r][col] != 0:
                    f = aug[r][col]
                    aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
        return [row[n:] for row in aug]

    def mat_mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
                 for j in range(len(B[0]))] for i in range(len(A))]

    def kron(A, B):
        ra, ca = len(A), len(A[0])
        rb, cb = len(B), len(B[0])
        return [[A[i // rb][j // cb] * B[i % rb][j % cb]
                 for j in range(ca * cb)] for i in range(ra * rb)]

    def transpose(A):
        return [list(r) for r in zip(*A)]

    M = mat_inv(K)
    check_eq(mat_mul(K, M), [[Fraction(int(i == j)) for j in range(2)]
                             for i in range(2)], "M is the exact inverse of K")

    l_small = 2
    K2 = kron(K, K)
    M2 = kron(M, M)
    check_eq(M2, mat_inv(K2), "the tensor inverse is the inverse of the tensor")

    # truth S of length h = 5 and cycle C of length p = 3
    S = "CAACA"
    C = "CAA"
    h, p = len(S), len(C)
    letter = {"A": 0, "C": 1}
    window_index = {("A", "A"): 0, ("A", "C"): 1, ("C", "A"): 2, ("C", "C"): 3}

    def counts(word):
        v = [Fraction(0)] * 4
        for w in windows(word, l_small):
            v[window_index[tuple(w)]] += Fraction(1, len(word))
        return v

    P_S = counts(S)
    P_C = counts(C)
    check_eq(sum(P_S), 1, "P_S is a probability vector")
    check_eq(sum(P_C), 1, "P_C is a probability vector")

    def apply(A, v):
        return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]

    mu = apply(K2, P_S)
    mu_C = apply(K2, P_C)
    d = [p * h * (mu[i] - mu_C[i]) for i in range(4)]
    check_eq(sum(d), 0, "sum d = 0 (both window laws are probabilities)")

    # the exact optimum over weights v: (d.v)^2 / Var_mu(v)
    c_opt = sum(d[i] * d[i] / mu[i] for i in range(4) if mu[i] != 0)
    claimed = p * p * h * h * sum((mu[i] - mu_C[i]) ** 2 / mu[i]
                                 for i in range(4) if mu[i] != 0)
    check_eq(c_opt, claimed, "the exact optimum equals p^2 h^2 sum (mu-mu_C)^2/mu")

    # optimality certificate: the matrix c_opt * Sigma - d d^T is PSD, where
    # Sigma = diag(mu) - mu mu^T, and v* = d/mu attains c_opt.
    Sigma = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            Sigma[i][j] = (Fraction(int(i == j)) * mu[i] - mu[i] * mu[j])
    W = [[c_opt * Sigma[i][j] - d[i] * d[j] for j in range(4)] for i in range(4)]
    # PSD by exact Cholesky-style pivoting (all 4 leading minors, after
    # checking symmetry); a rigorous sufficient certificate here is that
    # every principal minor of W is >= 0 for a 4x4 matrix.
    minor_indices = [tuple(sub) for r in range(1, 5)
                     for sub in _combinations(range(4), r)]
    all_nonneg = True
    for idx in minor_indices:
        A = [[W[i][j] for j in idx] for i in idx]
        if _det(A) < 0:
            all_nonneg = False
    check(all_nonneg, "c_opt Sigma - d d^T has all principal minors >= 0")
    v_star = [d[i] / mu[i] for i in range(4)]
    check_eq(sum(mu[i] * v_star[i] for i in range(4)), 0,
             "v* = d/mu lies in the mu-orthogonal hyperplane (sum d = 0)")
    num = sum(d[i] * v_star[i] for i in range(4)) ** 2
    var = sum(mu[i] * v_star[i] ** 2 for i in range(4))
    check_eq(var, c_opt, "v* attains Var = sum d^2/mu")
    check_eq(num / var, c_opt, "v* attains the optimum ratio")

    # the pre-repair displayed ratio is different on this instance
    old = p * p * sum((P_S[i] - (h / p) * P_C[i]) ** 2 / P_S[i]
                      for i in range(4) if P_S[i] != 0)
    check(old != c_opt, "the pre-repair ratio is not the exact optimum here")


def _combinations(it, r):
    it = list(it)
    if r == 0:
        yield ()
        return
    for i in range(len(it) - r + 1):
        for rest in _combinations(it[i + 1:], r - 1):
            yield (it[i],) + rest


def _det(A):
    n = len(A)
    if n == 0:
        return Fraction(1)
    total = Fraction(0)
    for j in range(n):
        sub = [[A[i][k] for k in range(n) if k != j] for i in range(1, n)]
        total += ((-1) ** j) * A[0][j] * _det(sub)
    return total


# ------------------------------------------------------------------ main

def main(argv):
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if CHECKS_PINNED is not None and CHECKS != CHECKS_PINNED:
        raise AssertionError("check total %d != pinned %d" % (CHECKS, CHECKS_PINNED))
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print("OK: %d checks passed; peak RSS %.1f MB" % (CHECKS, rss))


if __name__ == "__main__":
    main(sys.argv[1:])
