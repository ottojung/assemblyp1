#!/usr/bin/env python3
"""Finite checks for docs/research/x7-o1-tb-506.md (#506, milestone 2, leaf O1).

Standard library only.  Exact integers and Fractions; no floating point in
any decision.  It checks the constants, the search-cost conditions, the
L = 6 two-cycle mechanism family, an explicit degree-4 marginal collision,
the number-theoretic step of Lemma 4.1, and the p = 401 audit-family data.
It checks no analytical proof.
"""

import collections
import itertools
import sys
from fractions import Fraction
from math import comb, gcd, isqrt

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)


def primitive(s):
    n = len(s)
    return not any(n % d == 0 and s == s[:d] * (n // d) for d in range(1, n))


def rot_eq(a, b):
    return len(a) == len(b) and b in a + a


def canon(s):
    n = len(s)
    return min(s[i:] + s[:i] for i in range(n))


def windows(s, L):
    n = len(s)
    c = collections.Counter()
    for i in range(n):
        c["".join(s[(i + j) % n] for j in range(L))] += 1
    return c


def marginal(s, offs):
    n = len(s)
    c = collections.Counter()
    for x in range(n):
        c[tuple(s[(x + o) % n] for o in offs)] += 1
    return c


def count_pattern(s, offs, letters):
    n = len(s)
    return sum(
        1
        for x in range(n)
        if all(s[(x + o) % n] == ch for o, ch in zip(offs, letters))
    )


def fibre_tours(S, L, cap=10):
    """Capped count of Euler tours from a fixed vertex (edge-type sequences)."""
    mult = windows(S, L)
    adj = collections.defaultdict(collections.Counter)
    for w, c in mult.items():
        adj[w[:-1]][w[1:]] += c
    outd = {v: sum(c.values()) for v, c in adj.items()}
    start = next(iter(adj))
    tours = [0]

    def dfs(v, remaining):
        if tours[0] >= cap:
            return
        if remaining == 0:
            tours[0] += 1
            return
        for nx in list(adj[v]):
            if adj[v][nx] > 0:
                adj[v][nx] -= 1
                dfs(nx, remaining - 1)
                adj[v][nx] += 1
                if tours[0] >= cap:
                    return

    dfs(start, sum(outd.values()))
    return tours[0], outd[start]


def main():
    Cprime = 1252698796
    alpha = Fraction(59, 56)

    # ---------------------------------------------------------------- [A]
    # Constants of the degree-r variance, guard and majority step.
    alpha8 = alpha ** 8
    V4max = 16 * alpha8 + Fraction(1, 4)
    V5max = 25 * alpha ** 10 + Fraction(1, 4)
    check(alpha8 == Fraction(146830437604321, 96717311574016), "[A1] alpha^8")
    check(V4max == Fraction(148341645597665, 6044831973376), "[A1b] V4max")
    check(560 * V4max <= 400 * Cprime, "[A2] 560 V4max <= 400 C'")
    check(560 * V5max <= 400 * Cprime, "[A2b] 560 V5max <= 400 C'")
    check(560 * V4max * 400 < Cprime, "[A3] threshold at L=400 is < 1")
    check(3 * 560 // 28 == 60 and Fraction(4, 60) == Fraction(1, 15),
          "[A4] guard algebra")
    check(Fraction(56, 225) < Fraction(1, 4), "[A5] 56/225 < 1/4")
    q = Fraction(1, 15)
    for g in range(7, 201):
        tail = sum(
            Fraction(comb(g, i)) * q ** i * (1 - q) ** (g - i)
            for i in range((g + 1) // 2, g + 1)
        )
        if tail > Fraction(1, 2) ** g:
            check(False, "[A6] majority tail at g=%d" % g)
            break
    else:
        check(True, "[A6] majority tail for g = 7..200")

    # ---------------------------------------------------------------- [B]
    # Search-cost conditions of Theorem 2.5.
    check(256 <= 6 * 2 ** 28, "[B1] r=4: 4^4 <= 3! 2^28")
    check(24 * 2 ** 28 == 6442450944, "[B2] r=5 crude counting bound")
    check(1024 <= 24 * 2 ** 28, "[B2b] r=5 crude table bound")
    V = Fraction(3307, 3136)
    num = 160000 * 3307 ** 400
    den = 3136 ** 400
    k = isqrt(num // den)
    while k * k * den < num:
        k += 1
    while (k - 1) * (k - 1) * den >= num:
        k -= 1
    check(k == 16356417, "[B3] K(400) = 16356417")
    # Home-slice ratios at L = 400, U = K(400) (Theorem 2.5 item 2).
    check(Fraction(400) / (24 * 2 ** 28 * V ** 600) < 1, "[B5a] r=5 counting < 1")
    check(Fraction(1024) / (24 * 2 ** 28 * V ** 800) < 1, "[B5b] r=5 table < 1")
    check(Fraction(400 ** 2) / (120 * 2 ** 28 * V ** 600) < 1, "[B5c] r=6 counting < 1")
    check(Fraction(4096 * 400) / (120 * 2 ** 28 * V ** 800) < 1, "[B5d] r=6 table < 1")
    check(Fraction(401, 400) < V ** Fraction(3, 2), "[B5e] monotonicity V^{3/2}")
    check(Fraction(401, 400) ** 2 < V ** Fraction(3, 2), "[B5f] monotonicity V^{3/2} (r=6)")
    check(Fraction(401, 400) < V ** 2, "[B5g] monotonicity V^2")
    check(4096 * 2804 ** 2 <= 120 * 2 ** 28, "[B4] r=6 crude counting at U=2804")
    check(4096 * 2805 ** 2 > 120 * 2 ** 28, "[B4b] r=6 crude counting fails at U=2805")
    check(4096 * 7864320 <= 120 * 2 ** 28, "[B4c] r=6 crude table at U=7864320")
    check(4096 * 7864321 > 120 * 2 ** 28, "[B4d] r=6 crude table fails at U=7864321")

    # ---------------------------------------------------------------- [C]
    # The L = 6 two-cycle mechanism family (not a truth: fibre 4).
    C = "AAACAACCCACC"
    W = "AAACCACCCAAC"
    L = 6
    p = len(C)
    check(primitive(C) and primitive(W), "[C1] C, W primitive")
    check(not rot_eq(C, W), "[C1b] W not a rotation of C")
    wC, wW = windows(C, L), windows(W, L)
    wS = windows(C + W, L)
    check(wS == wC + wW, "[C2] window multiset of C W is 1_C + 1_W")
    check(not (set(wC) & set(wW)), "[C2b] edge sets disjoint")
    vC = set(w[:-1] for w in wC) | set(w[1:] for w in wC)
    vW = set(w[:-1] for w in wW) | set(w[1:] for w in wW)
    check(len(vC & vW) == 4, "[C3] shared vertices = 4")
    ok = True
    for t in range(L):
        ok &= marginal(C, (0, t)) == marginal(W, (0, t))
    check(ok, "[C4] pair marginals equal")
    ok = True
    for s1 in range(1, L):
        for t in range(s1 + 1, L):
            ok &= marginal(C, (0, s1, t)) == marginal(W, (0, s1, t))
    check(ok, "[C5] triple marginals equal")
    mC = marginal(C, (0, 1, 2, 4))
    mW = marginal(W, (0, 1, 2, 4))
    diff = max(abs(mC[key] - mW.get(key, 0)) for key in mC)
    diff = max(diff, max((abs(v - mC.get(key, 0)) for key, v in mW.items()), default=0))
    check(diff >= 1, "[C6] quadruple at (0,1,2,4) differs")
    check(p * diff >= p, "[C6b] quadruple numerator p|diff| >= p")
    for m in (1, 2, 3):
        S = C * m + W
        h = len(S)
        pb = all(
            all(
                marginal(S, (0, t))[key] * p == marginal(C, (0, t))[key] * h
                for key in set(marginal(S, (0, t))) | set(marginal(C, (0, t)))
            )
            for t in range(L)
        )
        tb = all(
            all(
                marginal(S, (0, s1, t))[key] * p
                == marginal(C, (0, s1, t))[key] * h
                for key in set(marginal(S, (0, s1, t)))
                | set(marginal(C, (0, s1, t)))
            )
            for s1 in range(1, L)
            for t in range(s1 + 1, L)
        )
        check(pb, "[C7] pair balance m=%d" % m)
        check(tb, "[C8] triple balance m=%d" % m)
    sys.setrecursionlimit(10000)
    tours, outd = fibre_tours(C + W, L)
    check(tours == 4 and outd == 1, "[C9] fibre tours = 4 (not singleton)")

    # A second two-cycle pair at L = 7: equal 2,3 marginals, disjoint windows,
    # but exactly two shared vertices, so fibre 2.
    X7 = "AAAACAACCCCACC"
    Y7 = "AAAACCACCCCAAC"
    L7 = 7
    check(primitive(X7) and primitive(Y7), "[C10] L=7 pair primitive")
    ok = all(marginal(X7, (0, t)) == marginal(Y7, (0, t)) for t in range(L7))
    ok &= all(
        marginal(X7, (0, s1, t)) == marginal(Y7, (0, s1, t))
        for s1 in range(1, L7)
        for t in range(s1 + 1, L7)
    )
    check(ok, "[C10b] L=7 pair: equal 2,3 marginals")
    wX7, wY7 = windows(X7, L7), windows(Y7, L7)
    check(not (set(wX7) & set(wY7)), "[C10c] L=7 pair: windows disjoint")
    vX7 = set(w[:-1] for w in wX7) | set(w[1:] for w in wX7)
    vY7 = set(w[:-1] for w in wY7) | set(w[1:] for w in wY7)
    check(len(vX7 & vY7) == 2, "[C10d] L=7 pair: exactly 2 shared vertices")
    check(windows(X7 + Y7, L7) == wX7 + wY7 and primitive(X7 + Y7),
          "[C10e] L=7 pair: two-cycle form")
    tours, outd = fibre_tours(X7 + Y7, L7)
    check(tours == 2 and outd == 1, "[C10f] L=7 pair: fibre tours = 2")

    # Parity of the shared-vertex count is not a general fact: a ternary pair
    # with an odd count.
    XT = "AAACAACAC"
    YT = "AAACACAAC"
    LT = 5
    check(primitive(XT) and primitive(YT), "[C11] ternary pair primitive")
    ok = all(marginal(XT, (0, t)) == marginal(YT, (0, t)) for t in range(LT))
    ok &= all(
        marginal(XT, (0, s1, t)) == marginal(YT, (0, s1, t))
        for s1 in range(1, LT)
        for t in range(s1 + 1, LT)
    )
    check(ok, "[C11b] ternary pair: equal 2,3 marginals")
    vXT = set(w[:-1] for w in windows(XT, LT)) | set(w[1:] for w in windows(XT, LT))
    vYT = set(w[:-1] for w in windows(YT, LT)) | set(w[1:] for w in windows(YT, LT))
    check(len(vXT & vYT) == 7, "[C11c] ternary pair: 7 (odd) shared vertices")

    # ---------------------------------------------------------------- [D]
    # Explicit degree-2/3/4 marginal collision at n = 12, offsets < 6.
    X = "AAAAACAAAACC"
    Y = "AAAAACCAAAAC"
    n = len(X)
    check(primitive(X) and primitive(Y), "[D1] X, Y primitive")
    check(not rot_eq(X, Y), "[D2] X, Y in different rotation classes")
    eq = True
    for r in (2, 3, 4):
        for offs in itertools.combinations(range(6), r - 1):
            eq &= marginal(X, (0,) + offs) == marginal(Y, (0,) + offs)
    check(eq, "[D3] degree-2,3,4 marginals equal at offsets < 6")

    # ---------------------------------------------------------------- [E]
    # Number-theoretic step of Lemma 4.1: p d = (p+w) e with d integer
    # implies p' | e, where p' = p/gcd(p,w).
    ok = True
    for p0 in range(2, 25):
        for w0 in range(1, 25):
            g = gcd(p0, w0)
            pp = p0 // g
            for e in range(0, 61):
                if ((p0 + w0) * e) % p0 == 0:
                    ok &= (e % pp == 0)
    check(ok, "[E1] p d = (p+w) e implies p' | e")

    # ---------------------------------------------------------------- [F]
    # p = 401 audit family.
    L = 400
    C = "A" * 397 + "C" + "A" + "C" + "C"
    W = "A" * 397 + "C" + "C" + "A" + "C"
    p = len(C)
    check(p == 401 and len(W) == 401, "[F0] lengths 401")
    wC = windows(C, L)
    wW = windows(W, L)
    check(len(wC) == p and max(wC.values()) == 1, "[F1] C windows distinct")
    vC = set(w[:-1] for w in wC) | set(w[1:] for w in wC)
    check(len(vC) == p, "[F2] C (L-1)-mers distinct")
    vW = set(w[:-1] for w in wW) | set(w[1:] for w in wW)
    check(len(vC & vW) == 1, "[F3] C and W share one vertex")
    check(not (set(wC) & set(wW)), "[F4] C and W windows disjoint")
    e = count_pattern(C, (0, 1, 3), "CCC")
    d = count_pattern(W, (0, 1, 3), "CCC")
    check(e == 0 and d == 1, "[F5] (0,1,3) CCC: e = 0, d = 1")
    check(p * d >= 401, "[F6] N = p d >= 401 > 0 (not triple-balanced)")
    wS = windows(C + W, L)
    check(any(w not in wC for w in wS), "[F7] window multiset not proportional to 1_C")

    # ---------------------------------------------------------------- report
    if FAILS:
        for name in FAILS:
            print("FAIL: " + name)
        print("FAILED")
        return 1
    print("OK: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
