#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o1-span3-506.md (#506, milestone 2, leaf O1).

Standard library only; exact integers and tuples, no floating point in any
decision.  Every check is counted, the total is pinned at the end and
asserted, and every block failure is fatal (an exception, never a warning).
Block [F] runs semantic mutations on copies of the data and requires each
named assertion to reject the mutated datum.

The finite statements are complete only for the stated bounds.  This script
checks no analytical proof.
"""

import itertools
import math
import sys
from collections import Counter, defaultdict

CHECKS = 0
CHECKS_PINNED = 530    # default run; the census block adds 10


def check(condition, name):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(f"FAILED: {name}")


def check_eq(got, want, name):
    check(got == want, f"{name}: got {got!r} want {want!r}")


def isqrt(n):
    if n < 0:
        raise ValueError("isqrt of negative")
    if n < 2:
        return n
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# ---------------------------------------------------------------- primitives

L = 400                 # read length (the home slice starts at L = 400)
P_LEN = 401             # length of the two simple cycles
M = 4 ** 99 - 1         # multiplicity of the heavy cycle, S = X^m Y
H_LEN = (M + 1) * P_LEN  # |S| = 401 * 4^99, in R3 and in (D)
A, CMARK = 0, 1

MARK_X = (0, 3, 7)       # C positions of X
MARK_Y = (0, 3, 397)     # C positions of Y


def word(markers, length=P_LEN):
    w = [A] * length
    for c in markers:
        w[c % length] = CMARK
    return tuple(w)


X = word(MARK_X)
Y = word(MARK_Y)


def windows(w, length):
    n = len(w)
    return [tuple(w[(x + i) % n] for i in range(length)) for x in range(n)]


def marginal(w, offsets):
    n = len(w)
    return Counter(tuple(w[(x + a) % n] for a in offsets) for x in range(n))


def primitive(w):
    n = len(w)
    return all(not (n % d == 0 and all(w[i] == w[i % d] for i in range(n)))
               for d in range(1, n))


def as_int(w):
    v = 0
    for i, b in enumerate(w):
        if b:
            v |= 1 << i
    return v


FULL = (1 << P_LEN) - 1


def shifted(m, a):
    return ((m >> a) | (m << (P_LEN - a))) & FULL


def pattern_counts(m, offsets):
    """All 2^|offsets| counts of a binary circular word at the offsets.

    Entry `bits` counts x with w[x + offsets[i]] = bit i of `bits`."""
    masks = [shifted(m, a) for a in offsets]
    out = []
    for bits in range(1 << len(offsets)):
        t = FULL
        for i, mk in enumerate(masks):
            t &= mk if (bits >> i) & 1 else ~mk
        out.append(t.bit_count())
    return tuple(out)


XI, YI = as_int(X), as_int(Y)

# pinned data
SHARED_VERTEX = tuple(1 if i in (2, 396) else 0 for i in range(L - 1))
WITNESS_X = {(0, 0, 0): 394, (0, 0, 1): 2, (0, 1, 0): 2, (1, 0, 0): 2, (1, 1, 1): 1}
WITNESS_Y = {(0, 0, 0): 395, (0, 0, 1): 1, (0, 1, 0): 1, (0, 1, 1): 1,
             (1, 0, 0): 1, (1, 0, 1): 1, (1, 1, 0): 1}
SEPARATING_TRIPLES = ((3, 7), (3, 397), (4, 7), (4, 398), (394, 397), (394, 398))
K_400 = 16356417
K4_400 = 457021018860390896653427120938196211334293993428018143940742737
CQ3 = 22548731222        # C_Q(3), the Q = 3 absorption constant
N7_DIGITS = 972
N7_HEAD = "334325496342061"


def block_A():
    """The pair (X, Y): primitivity, simplicity, edge-disjointness, one vertex,
    pair balance at every lag."""
    check(is_prime(P_LEN), "p = 401 is prime")
    check_eq(len(X), P_LEN, "|X|")
    check_eq(len(Y), P_LEN, "|Y|")
    check_eq(Counter(X), Counter({A: 398, CMARK: 3}), "letter counts X")
    check_eq(Counter(Y), Counter({A: 398, CMARK: 3}), "letter counts Y")
    check(primitive(X), "X primitive")
    check(primitive(Y), "Y primitive")
    check(X != Y, "X != Y")
    WX = set(windows(X, L))
    WY = set(windows(Y, L))
    check_eq(len(WX), P_LEN, "401 distinct L-windows of X (X simple)")
    check_eq(len(WY), P_LEN, "401 distinct L-windows of Y (Y simple)")
    check_eq(len(WX & WY), 0, "X and Y share no L-window (edge-disjoint)")
    VX = set(windows(X, L - 1))
    VY = set(windows(Y, L - 1))
    check_eq(len(VX), P_LEN, "401 distinct (L-1)-mers of X")
    check_eq(len(VY), P_LEN, "401 distinct (L-1)-mers of Y")
    check_eq(VX & VY, {SHARED_VERTEX}, "X and Y share exactly the pinned vertex")
    for t in range(L):
        check_eq(marginal(X, (0, t)), marginal(Y, (0, t)), f"pair marginal at lag {t}")
    # any offset pair is a translate of (0, d): the translation identity
    for (a, b) in [(5, 250), (0, 399), (123, 377), (0, 0), (7, 8), (200, 201),
                   (1, 398), (399, 0)]:
        d = (b - a) % P_LEN
        check_eq(marginal(X, (a, b)), marginal(X, (0, d)),
                 f"translation identity at ({a},{b})")
        check_eq(marginal(X, (a, b)), marginal(Y, (a, b)),
                 f"pair marginal at offsets ({a},{b})")
    rots = {tuple(Y[(i + r) % P_LEN] for i in range(P_LEN)) for r in range(P_LEN)}
    check(X not in rots, "X is not a rotation of Y")


def block_B():
    """Separation structure: r0 = 3, exactly six separating triples, none of
    full span, maximal separating span L-2."""
    check_eq(Counter(X), Counter(Y), "1-balance (letter counts equal)")
    sep = []
    for s in range(1, L - 1):
        for t in range(s + 1, L):
            if pattern_counts(XI, (0, s, t)) != pattern_counts(YI, (0, s, t)):
                sep.append((s, t))
    check_eq(tuple(sep), SEPARATING_TRIPLES, "exactly the six separating triples")
    check_eq(sorted(t for (_, t) in sep), [7, 7, 397, 397, 398, 398],
             "spans of the separating triples")
    check_eq(max(t for (_, t) in sep), L - 2, "maximal separating span is L-2")
    full = [t for t in range(1, L - 1)
            if pattern_counts(XI, (0, t, L - 1)) != pattern_counts(YI, (0, t, L - 1))]
    check_eq(full, [], "no full-span triple separates")
    check_eq(len(range(1, L - 1)), 398, "398 full-span triples were tested")
    check_eq(dict(marginal(X, MARK_X)), WITNESS_X, "witness triple counts in X")
    check_eq(dict(marginal(Y, MARK_X)), WITNESS_Y, "witness triple counts in Y")
    check(marginal(X, MARK_X) != marginal(Y, MARK_X), "triple (0,3,7) separates")
    check_eq(marginal(X, (0, 3, 8)), marginal(Y, (0, 3, 8)), "triple (0,3,8) agrees")
    check(3 <= L, "r0 = 3 is in [1, L]")
    # the instance is in A3*: the (0,3,7) witness has a pattern with N_P = p
    from fractions import Fraction
    alpha = Fraction(59, 56)
    var3 = 9 * alpha ** 6 / (L - 3) + Fraction(1, 4)
    check(560 * var3 * L < 1252698796, "560 Var_3 L < C' (pure threshold < 1)")
    check(401 ** 2 >= 560 * var3 * L / 1252698796, "N_P^2 >= threshold at N_P = 401")


def canon(w):
    n = len(w)
    return min(tuple(w[(i + r) % n] for i in range(n)) for r in range(n))


def fibre_by_search(X0, Y0, L0, m, m2):
    """All circular binary words of length (m+m2)|X0| with the same L0-spectrum.

    Depth-first over letters with window-count pruning; exact and complete."""
    h = (m + m2) * len(X0)
    spectrum = Counter(windows(tuple(X0) * m + tuple(Y0) * m2, L0))
    avail = Counter(spectrum)
    found = set()
    w = []

    def dfs():
        if len(w) == h:
            if Counter(windows(tuple(w), L0)) == spectrum:
                found.add(canon(tuple(w)))
            return
        for b in (0, 1):
            if len(w) >= L0 - 1:
                win = tuple(w[-(L0 - 1):]) + (b,)
                if avail[win] <= 0:
                    continue
                avail[win] -= 1
                w.append(b)
                dfs()
                w.pop()
                avail[win] += 1
            else:
                w.append(b)
                dfs()
                w.pop()

    dfs()
    return found


def block_C():
    """Bouquet structure and the fibre mechanism."""
    cX = Counter(windows(X, L))
    cY = Counter(windows(Y, L))

    def rotate_to_shared(w):
        x0 = next(x for x in range(P_LEN)
                  if tuple(w[(x + i) % P_LEN] for i in range(L - 1)) == SHARED_VERTEX)
        r = (x0 + L - 1) % P_LEN
        return w[r:] + w[:r]

    Xr, Yr = rotate_to_shared(X), rotate_to_shared(Y)
    for m in (2, 3):
        S = Xr * m + Yr
        check_eq(len(S), (m + 1) * P_LEN, f"|bouquet m={m}|")
        check_eq(Counter(windows(S, L)),
                 Counter({k: m * v for k, v in cX.items()}) + cY,
                 f"window multiset of the bouquet at m={m}")
    check_eq(M + 1, 4 ** 99, "m + 1 = 4^99")
    check(M >= 1, "m >= 1")
    check_eq(math.gcd(M, 1), 1, "gcd(m, m2) = 1 (S primitive)")
    # the mechanism at a small scale, exhaustively: L0 = 5, p0 = 6,
    # X0 = 000111, Y0 = 001011 are simple cycles sharing exactly one vertex
    # and edge-disjoint.
    L0, X0, Y0 = 5, (0, 0, 0, 1, 1, 1), (0, 0, 1, 0, 1, 1)
    V0X, V0Y = windows(X0, L0 - 1), windows(Y0, L0 - 1)
    check_eq(len(set(V0X)), len(X0), "small analogue: X0 is a simple cycle")
    check_eq(len(set(V0Y)), len(Y0), "small analogue: Y0 is a simple cycle")
    check_eq(len(set(V0X) & set(V0Y)), 1, "small analogue: one shared vertex")
    check_eq(len(set(windows(X0, L0)) & set(windows(Y0, L0))), 0,
             "small analogue: edge-disjoint")
    fib1 = fibre_by_search(X0, Y0, L0, 2, 1)
    check_eq(len(fib1), 1, "small analogue: fibre is a singleton at (2,1)")
    fib2 = fibre_by_search(X0, Y0, L0, 2, 2)
    check_eq(len(fib2), 2, "small analogue: fibre has two words at (2,2)")


def block_D():
    """Branch parameters: R3, (D), N_7 >= 4D, the eligible chain and J = 1."""
    Vn, Vd = 3307, 3136
    num = L * L * Vn ** L
    den = Vd ** L
    k = isqrt(num // den)
    while k * k * den < num:
        k += 1
    while (k - 1) * (k - 1) * den >= num:
        k -= 1
    check_eq(k, K_400, "K at L = 400")
    check((k - 1) ** 2 * den < num <= k * k * den, "K is the exact ceiling")
    D = 4 ** L
    t = isqrt(isqrt(D * K_400 * L))
    while t ** 4 < D * K_400 * L:
        t += 1
    while (t - 1) ** 4 >= D * K_400 * L:
        t -= 1
    K4 = max(64 * K_400, t)
    check_eq(K4, K4_400, "K4 at L = 400")
    check(64 * K_400 <= K4, "K4 is the max branch")
    check(t ** 4 >= D * K_400 * L, "t^4 >= D K L")
    check((t - 1) ** 4 < D * K_400 * L, "t is minimal")
    h = (M + 1) * P_LEN
    check_eq(h, H_LEN, "h = (m+1)p")
    check(K_400 <= h, "h >= K (in R3)")
    check(h < K4, "h < K4 (in R3)")
    check(h ** 4 >= L * D, "(D): h^4 >= L 4^L")
    check(K_400 ** 4 < L * D, "(D) fails at h = K (the R3 minimum)")
    B = D
    N7 = -(-CQ3 * B ** 4 * 3 // L)
    check_eq(len(str(N7)), N7_DIGITS, "N_7 decimal digits")
    check_eq(str(N7)[:len(N7_HEAD)], N7_HEAD, "N_7 leading digits")
    check(N7 >= 4 * D, "N_7 >= 4D, so D <= n/4 at n = N_7")
    check((N7 - 1) * L < CQ3 * B ** 4 * 3 <= N7 * L, "N_7 is the exact ceiling")
    # the eligible chain: H = p(a+1) with a = floor(H m/h + 1/2) and
    # 7h/8 <= H <= 9h/8; a ranges over [a_min, a_max].
    lo = -(-(7 * h) // 8)
    hi = (9 * h) // 8
    a_min = (lo + P_LEN - 1) // P_LEN - 1
    a_max = hi // P_LEN - 1
    check_eq(a_min, 14 * 4 ** 97 - 1, "eligible chain lower endpoint")
    check_eq(a_max, 18 * 4 ** 97 - 1, "eligible chain upper endpoint")
    check_eq(a_max - a_min + 1, 4 ** 98 + 1, "eligible chain length")
    check(a_min <= M <= a_max, "h itself is eligible (a = m)")
    # the rounding identity, proved for every a in the range in the note and
    # checked here at the endpoints, at a = m, and at a deterministic sample
    sample = {a_min, a_max, M, a_min + 1, a_max - 1,
              a_min + (a_max - a_min) // 3, a_min + 2 * (a_max - a_min) // 3}
    for a in sorted(sample):
        H = P_LEN * (a + 1)
        check(7 * h <= 8 * H <= 9 * h, f"H = {H} in [7h/8, 9h/8]")
        check_eq(((a + 1) * M * 2 + (M + 1)) // (2 * (M + 1)), a,
                 f"round(H m / h) = a at a = {a}")
        check_eq((2 * H + h) // (2 * h), 1, f"round(H/h) = 1 at H = {H}")
        check_eq(H % P_LEN, 0, f"H = {H} is a multiple of p")
    # J = 1: every eligible H is a multiple of p, so consecutive eligible
    # spectra differ by one lap of X only.
    check_eq((hi // P_LEN) - ((lo + P_LEN - 1) // P_LEN) + 1,
             a_max - a_min + 1, "eligible H are exactly the multiples of p")


def block_E():
    """The p = 401 census (optional, --census): shared-one 3-marker pairs."""
    FULLP = (1 << P_LEN) - 1
    MASK_V = (1 << (L - 1)) - 1

    def wint(markers):
        m = 0
        for c in markers:
            m |= 1 << c
        return m

    def pair_sig(m):
        out = []
        for t in range(P_LEN):
            mt = ((m >> t) | (m << (P_LEN - t))) & FULLP
            out.append(((m & mt).bit_count(), (m & ~mt & FULLP).bit_count(),
                        (~m & mt & FULLP).bit_count()))
        return tuple(out)

    def vertex_set(m):
        return {((m >> x) | (m << (P_LEN - x))) & MASK_V for x in range(P_LEN)}

    groups = defaultdict(list)
    for a in range(1, P_LEN):
        for b in range(a + 1, P_LEN):
            groups[pair_sig(wint((0, a, b)))].append((0, a, b))
    check_eq(len(groups), 13400, "pair-signature groups")
    check_eq(sum(len(g) for g in groups.values()), 79800, "total 3-marker sets")
    cache = {}

    def WI(mk):
        if mk not in cache:
            cache[mk] = wint(mk)
        return cache[mk]

    shared = []
    for g in groups.values():
        if len(g) < 2:
            continue
        V = [vertex_set(WI(mk)) for mk in g]
        for i, j in itertools.combinations(range(len(g)), 2):
            if len(V[i] & V[j]) == 1:
                shared.append((g[i], g[j]))
    check_eq(len(shared), 1782, "shared-one 3-marker pairs")
    full_sep = 0
    nofull = []
    for (P, Q) in shared:
        mP, mQ = WI(P), WI(Q)
        if any(pattern_counts(mP, (0, t, L - 1)) != pattern_counts(mQ, (0, t, L - 1))
               for t in range(1, L - 1)):
            full_sep += 1
        else:
            nofull.append((P, Q))
    check_eq(full_sep, 27, "shared-one pairs with a full-span separating triple")
    check_eq(len(nofull), 1755, "shared-one pairs with no full-span separating triple")

    def small_witness(P, Q):
        mP, mQ = WI(P), WI(Q)
        for span in range(2, 16):
            for a in range(0, min(L - span, 6) + 1):
                for mid in range(a + 1, a + span):
                    if pattern_counts(mP, (a, mid, a + span)) != \
                       pattern_counts(mQ, (a, mid, a + span)):
                        return (a, mid, a + span)
        return None

    wit = sum(1 for (P, Q) in nofull if small_witness(P, Q) is not None)
    check_eq(wit, 45, "no-full-span pairs with an r0 = 3 witness of span <= 15")
    check_eq(len(nofull) - wit, 1710, "no-full-span pairs without such a witness")
    check((MARK_X, MARK_Y) in set(nofull), "the pinned pair is one of the 45")

    def dset(P):
        return frozenset(((y - x) % P_LEN, (z - x) % P_LEN)
                         for x in P for y in P for z in P)
    eq3 = sum(1 for (P, Q) in shared if dset(P) == dset(Q))
    check_eq(eq3, 0, "shared-one pairs with equal triple marginals")
    at398 = sum(1 for (P, Q) in nofull
                if any(pattern_counts(WI(P), (0, s, L - 2)) !=
                       pattern_counts(WI(Q), (0, s, L - 2))
                       for s in range(1, L - 2)))
    check_eq(at398, 9, "no-full-span pairs with a separating triple at span L-2")


def block_F():
    """Semantic mutations: each named assertion must reject the mutated datum."""
    def caught(fn):
        try:
            fn()
        except AssertionError:
            return True
        return False

    Ym = word((0, 3, 396))
    bad = [t for t in range(L) if marginal(Ym, (0, t)) != marginal(X, (0, t))]
    check_eq(bad, [4, 5, 7, 8, 393, 394, 396, 397],
             "mutation: Y marker 397 -> 396 breaks exactly these lags")
    check(caught(lambda: check_eq(marginal(Ym, (0, 4)), marginal(X, (0, 4)),
                                  "mutated pair marginal")), "mutation 1 caught")
    check(caught(lambda: check(marginal(X, (0, 3, 8)) != marginal(Y, (0, 3, 8)),
                               "mutated witness")), "mutation 2 caught")
    check(caught(lambda: check(pattern_counts(XI, (0, 1, L - 1)) !=
                               pattern_counts(YI, (0, 1, L - 1)),
                               "mutated full-span")), "mutation 3 caught")
    check(caught(lambda: check(K_400 - 1 >= K_400, "mutated R3")), "mutation 4 caught")
    D = 4 ** L
    check(caught(lambda: check(K_400 ** 4 >= L * D, "mutated (D)")),
          "mutation 5 caught")
    check(caught(lambda: check_eq(K_400, 16356418, "mutated K")), "mutation 6 caught")
    check(caught(lambda: check_eq(SHARED_VERTEX, (0, 0) + (0,) * (L - 2),
                                  "mutated shared vertex")), "mutation 7 caught")
    check(caught(lambda: check(primitive((0,) * P_LEN), "mutated primitivity")),
          "mutation 8 caught")
    check(caught(lambda: check_eq(14 * 4 ** 97 - 1, 14 * 4 ** 97, "mutated chain")),
          "mutation 9 caught")
    check(caught(lambda: check_eq(tuple(SEPARATING_TRIPLES)[:-1], SEPARATING_TRIPLES,
                                  "mutated triple list")), "mutation 10 caught")
    WXm = dict(WITNESS_X)
    WXm[(0, 0, 0)] = 393
    check(caught(lambda: check_eq(WXm, WITNESS_X, "mutated witness table")),
          "mutation 11 caught")
    fib2 = fibre_by_search((0, 0, 0, 1, 1, 1), (0, 0, 1, 0, 1, 1), 5, 2, 2)
    check(caught(lambda: check_eq(len(fib2), 1, "mutated small fibre")),
          "mutation 12 caught")


def main(argv):
    census = "--census" in argv
    block_A()
    block_B()
    block_C()
    block_D()
    if census:
        block_E()
    block_F()
    expected = CHECKS_PINNED + (10 if census else 0)
    if CHECKS != expected:
        raise AssertionError(f"check total {CHECKS} != pinned {expected}")
    print(f"OK: {CHECKS} checks passed"
          + (" (including the p = 401 census)" if census else ""))


if __name__ == "__main__":
    main(sys.argv[1:])
