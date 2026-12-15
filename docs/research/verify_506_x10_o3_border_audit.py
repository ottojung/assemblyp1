#!/usr/bin/env python3
"""Independent exact verifier for the audit of the O3-border packet (#506 M2).

Written from scratch for docs/research/x10-o3-border-review-506.md.  Standard
library only; exact integer / Fraction arithmetic; no randomness; no floating
point in any decision.  It does not import, copy or run the packet verifier
docs/research/verify_506_x10_o3_border.py.

Blocks
  A  channel algebra and the moment constants used by the variance bounds;
  B  Theorem ARC-WIDTH: the two integer-forcing steps;
  C  Theorem OBS-PRIM: the m = L+1 pair at L = 400, 401 (counts, lags,
     width-9, width-L, rival run sweep, g^2), plus a direct read-law equality
     at the analogue L0 = 4, 5 by full enumeration of the 4^L0 reads;
  D  Proposition LAG-L: the m = L pair at L = 400, 401, 1000;
  E  Theorem B-L-FAIL: the length-L pair at L = 400, 401, and the regime
     arithmetic (Bcap, Chebyshev marker bound, Bernstein union bounds, the
     n1 >= C0 N* comparison for a grid of C0, K);
  F  Theorem MARK**: the repaired-gate coefficients G = 10^8.
"""
from fractions import Fraction
from collections import Counter
from itertools import product
import math

ALPHA = "ACGT"
CHECKS = 0


def chk(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + msg)


# ---------------------------------------------------------------- channel
def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def M(a, b):
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


# ----------------------------------------------------------- word helpers
def windows(w, L):
    h = len(w)
    return Counter(tuple(w[(p + i) % h] for i in range(L)) for p in range(h))


def circ_count(w, offs, lets):
    h = len(w)
    return sum(1 for p in range(h) if all(w[(p + d) % h] == a for d, a in zip(offs, lets)))


def lag_count(w, s, a, b):
    h = len(w)
    return sum(1 for p in range(h) if w[p] == a and w[(p + s) % h] == b)


def minimal_period(w):
    h = len(w)
    for p in range(1, h + 1):
        if h % p == 0 and all(w[i] == w[i % p] for i in range(h)):
            return p
    return h


def primitive(w):
    return minimal_period(w) == len(w)


def borders(w):
    m = len(w)
    return [b for b in range(1, m) if w[:b] == w[m - b:]]


def max_bcap(n, L, u):
    """Largest b >= 1 with 64 b^4 u <= n L, exactly."""
    if n * L < 64 * u:
        return 0
    b = math.isqrt(math.isqrt(n * L // (64 * u)))
    while 64 * (b + 1) ** 4 * u <= n * L:
        b += 1
    while b > 0 and 64 * b ** 4 * u > n * L:
        b -= 1
    return b


# ------------------------------------------------------------------ block A
def block_A():
    n0 = CHECKS
    for a in ALPHA:
        for b in ALPHA:
            chk(sum(K(a, c) * M(c, b) for c in ALPHA) == (1 if a == b else 0), "K M = I")
    for s in ALPHA:
        for a in ALPHA:
            e2 = sum(K(s, y) * M(a, y) ** 2 for y in ALPHA)
            chk(e2 == (Fraction(3307, 3136) if s == a else Fraction(59, 3136)), "e2 value")
    v0 = Fraction(59, 3136) ** 3
    chk(v0 < Fraction(1, 150000), "v0 < 1/150000")
    chk(Fraction(3307, 3136) ** 3 < Fraction(6, 5), "(3307/3136)^3 < 6/5")
    chk(Fraction(59, 56) ** 3 < Fraction(6, 5), "(59/56)^3 < 6/5")
    chk(Fraction(59, 56) ** 4 < Fraction(5, 4), "(59/56)^4 < 5/4")
    chk(Fraction(59, 56) ** 8 < 2, "(59/56)^8 < 2")
    chk(Fraction(59, 56) ** 18 < 4, "(59/56)^18 < 4")
    # the two leading terms of (3.2) at the endpoint L = 10^7
    chk(2 * v0 + Fraction(226, 5) / 10 ** 7 <= Fraction(1, 50000), "(3.2) at L=10^7")
    print("A: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ block B
def block_B():
    n0 = CHECKS
    # (a): |c m - h| <= h/(8 Bcap) with h <= Bcap forces h = c m
    for m in range(2, 61):
        for c in range(0, 9):
            for h in range(1, 401):
                for Bcap in (h, h + 1, 2 * h, 5 * h):
                    if 8 * Bcap * abs(c * m - h) <= h:
                        chk(h == c * m, "a-forcing")
    # (d): |cs - c cg| <= 1/4 with integers forces cs = c cg
    for cs in range(0, 41):
        for cg in range(0, 41):
            for c in range(0, 9):
                if 4 * abs(cs - c * cg) <= 1:
                    chk(cs == c * cg, "d-forcing")
    print("B: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ block C
def block_C():
    n0 = CHECKS
    A, C = "A", "C"
    for L in (400, 401):
        m = L + 1
        g = A * L + C
        S = A + C + A * (L - 1) + C + A * L
        chk(len(g) == m and len(S) == 2 * m, "lengths")
        chk(primitive(g) and primitive(S), "primitive")
        gh = A + C + A * (L - 1)
        chk(borders(gh) == [1], "anchored border [1]")
        chk(circ_count(g, (0, 1), (A, C)) == 1, "P count in g")
        chk(circ_count(S, (0, 1), (A, C)) == 2, "P count in S")
        # (a): count_S/h = 2/(2m) = 1/m
        chk(Fraction(2, 2 * m) == Fraction(1, m), "(a)")
        # (b): extension counts proportional for every (x, a)
        for x in range(m):
            for a in ALPHA:
                cg = sum(1 for p in range(m) if g[p] == A and g[(p + 1) % m] == C and g[(p + x) % m] == a)
                cs = sum(1 for p in range(2 * m) if S[p] == A and S[(p + 1) % (2 * m)] == C and S[(p + x) % (2 * m)] == a)
                chk(cs == 2 * cg, "(b) x=%d a=%s" % (x, a))
        # width-9 and width-L proportionality
        wg9, ws9 = windows(g, 9), windows(S, 9)
        for w in set(wg9) | set(ws9):
            chk(ws9.get(w, 0) == 2 * wg9.get(w, 0), "width-9 proportional")
        wgL, wsL = windows(g, L), windows(S, L)
        for w in set(wgL) | set(wsL):
            chk(wsL.get(w, 0) == 2 * wgL.get(w, 0), "width-L proportional")
        # every lag s < L, all 16 letter pairs
        for s in range(0, L):
            for a in ALPHA:
                for b in ALPHA:
                    chk(lag_count(S, s, a, b) == 2 * lag_count(g, s, a, b), "lag s=%d" % s)
        # rival run sweep by the exact #C reduction: T = A^r C A^{2L-r} C
        matches = []
        for r in range(0, 2 * L + 1):
            r2 = 2 * L - r
            no_two_C = min(r, r2) >= L - 1
            all_A = max(0, r - L + 1) + max(0, r2 - L + 1)
            if no_two_C and all_A == 2:
                matches.append(r)
        chk(matches == [L - 1, L, L + 1], "rival sweep")
        # direct spectrum spot checks for five run values
        for r in (L - 2, L - 1, L, L + 1, L + 2):
            T = A * r + C + A * (2 * L - r) + C
            chk(len(T) == 2 * L + 2, "rival length")
            same = windows(T, L) == wsL
            chk(same == (r in (L - 1, L, L + 1)), "direct rival r=%d" % r)
        g2 = g + g
        chk(windows(g2, L) == wsL, "g^2 spectrum")
        chk(not primitive(g2), "g^2 non-primitive")
    # direct read-law equality q_S = q_g at the analogue L0 = 4, 5
    for L0 in (4, 5):
        g = A * L0 + C
        S = A + C + A * (L0 - 1) + C + A * L0
        qg, qS = {}, {}
        for y in product(ALPHA, repeat=L0):
            for w, out in ((g, qg), (S, qS)):
                h = len(w)
                val = Fraction(0)
                for r in range(h):
                    pr = Fraction(1)
                    for i in range(L0):
                        pr *= K(w[(r + i) % h], y[i])
                    val += pr
                out[y] = val / h
        chk(qg == qS, "q_S = q_g at L0=%d" % L0)
    print("C: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ block D
def block_D():
    n0 = CHECKS
    A, C = "A", "C"
    for L in (400, 401, 1000):
        g = A * (L - 1) + C
        S = A + C + A * (L - 2) + C + A * (L - 1)
        chk(len(g) == L and len(S) == 2 * L, "lengths")
        chk(primitive(g) and primitive(S), "primitive")
        gh = A + C + A * (L - 2)
        chk(borders(gh) == [1], "anchored border [1]")
        diffs = []
        for s in range(0, L):
            for a in ALPHA:
                for b in ALPHA:
                    cs, cg = lag_count(S, s, a, b), lag_count(g, s, a, b)
                    if s < L - 1:
                        chk(cs == 2 * cg, "lag s=%d proportional" % s)
                    elif cs != 2 * cg:
                        diffs.append((s, a, b, cs, cg))
        chk(len(diffs) == 4 and all(d[0] == L - 1 for d in diffs), "discrepancies at L-1")
        chk(lag_count(S, L - 1, C, C) == 1 and lag_count(g, L - 1, C, C) == 0, "lag L-1 CC")
        # exact means of Xi = M(C,Y_0) M(C,Y_{L-1})
        chk(Fraction(lag_count(g, L - 1, C, C), L) == 0, "mean under g = 0")
        chk(Fraction(lag_count(S, L - 1, C, C), 2 * L) == Fraction(1, 2 * L), "mean under S = 1/(2L)")
        # at Bcap >= 23 B with B = 2L the gap exceeds twice the tolerance
        chk(Fraction(1, 2 * L) > 2 * Fraction(1, 8 * 46 * L), "gap > 2 tolerance at B = 2L")
    print("D: %d checks" % (CHECKS - n0))


# ------------------------------------------------------------------ block E
def block_E():
    n0 = CHECKS
    A, B, C = "A", "B", "C"
    for L in (400, 401):
        g = B + A * (L - 4) + C * 3
        S = A * (L - 3) + C * 3
        chk(len(g) == L and len(S) == L, "lengths")
        chk(primitive(g) and primitive(S), "primitive")
        chk(len(set(rotations_for(g))) == L and len(set(rotations_for(S))) == L, "distinct rotations")
        # length-L words: the L-window multiset is the rotation multiset
        chk(windows(g, L) == Counter(tuple(g[i:] + g[:i]) for i in range(L)), "g fibre = rotations")
        chk(windows(S, L) == Counter(tuple(S[i:] + S[:i]) for i in range(L)), "S fibre = rotations")
        chk(circ_count(g, (0, 1, 2), (C, C, C)) == 1, "P count in g")
        chk(circ_count(S, (0, 1, 2), (C, C, C)) == 1, "P count in S")
        gh = C * 3 + B + A * (L - 4)
        chk(borders(gh) == [], "anchored word unbordered")
        # extension count gaps: 0 except x = 3
        for x in range(L):
            for a in ALPHA:
                cg = sum(1 for p in range(L) if g[p] == C and g[(p + 1) % L] == C and g[(p + 2) % L] == C and g[(p + x) % L] == a)
                cs = sum(1 for p in range(L) if S[p] == C and S[(p + 1) % L] == C and S[(p + 2) % L] == C and S[(p + x) % L] == a)
                chk(abs(cs - cg) <= 1, "extension gap <= 1")
                if x != 3:
                    chk(cs == cg, "extension gap 0 at x=%d" % x)
        # the x = 3 gap is attained (B in g, A in S)
        cg3 = sum(1 for p in range(L) if g[p] == C and g[(p + 1) % L] == C and g[(p + 2) % L] == C and g[(p + 3) % L] == B)
        cs3 = sum(1 for p in range(L) if S[p] == C and S[(p + 1) % L] == C and S[(p + 2) % L] == C and S[(p + 3) % L] == A)
        chk(cg3 == 1 and cs3 == 1, "x=3 gap attained")
        wg, ws = windows(g, 9), windows(S, 9)
        for w in set(wg) | set(ws):
            chk(abs(ws.get(w, 0) - wg.get(w, 0)) <= 1, "width-9 count gap <= 1")
        chk(2 + L < 2 * L and 2 <= 19 * L // 20, "span conditions")
    # ---- regime arithmetic over a grid of C0, K ----
    for C0 in (1, 10 ** 6, 10 ** 12):
        for Kk in (1, 10 ** 6, 10 ** 12):
            L = max(10 ** 10, -((-45000 * C0) // Kk), 1024 * Kk)
            u = math.isqrt(L)
            if u * u < L:
                u += 1
            chk(u >= 3, "u >= 3")
            n1 = Kk * L ** 2 * u
            # n1 >= C0 * 15000 L (u + ln L) via ln L <= 2 sqrt L <= 2u
            chk(Kk * L >= 45000 * C0, "L >= 45000 C0/K")
            chk(n1 >= C0 * 45000 * L * u, "n1 >= C0 * 45000 L u")
            chk(Kk <= L // 1024, "L >= 1024 K")
            # Bcap^4 <= K L^3/64 <= (L/16)^4
            chk(Kk * L ** 3 * 65536 <= L ** 4 * 64, "Bcap <= L/16 algebra")
            Bcap = max_bcap(n1, L, u)
            chk(Bcap >= 1 and 64 * Bcap ** 4 * u <= n1 * L, "Bcap maximal")
            chk(64 * (Bcap + 1) ** 4 * u > n1 * L, "Bcap maximal (upper)")
            chk(Bcap <= L // 16, "Bcap <= L/16")
            # marker Chebyshev
            chk(Fraction(256 * Bcap ** 2 * L, 50000 * n1) <= Fraction(1, 1000), "marker Chebyshev")
    # ---- displayed instance ----
    L, u, Kk = 10 ** 12, 10 ** 6, 10 ** 6
    chk(u * u == L, "u = sqrt L")
    n1 = Kk * L ** 2 * u
    Bcap = max_bcap(n1, L, u)
    chk(64 * Bcap ** 4 * u <= n1 * L < 64 * (Bcap + 1) ** 4 * u, "displayed Bcap")
    chk(Bcap ** 2 <= 125 * L * u, "Bcap^2 <= 125 L u (K = 10^6)")
    chk(Fraction(256 * Bcap ** 2 * L, 50000 * n1) <= Fraction(1, 1000), "displayed marker")
    chk(Fraction(48 * 160 ** 3, L ** 2) <= Fraction(1, 1000), "extension union")
    chk(Fraction(524288 * 6 * 288 ** 3, L ** 3) <= Fraction(1, 1000), "width-9 union")
    print("E: %d checks" % (CHECKS - n0))


def rotations_for(w):
    return [w[i:] + w[:i] for i in range(len(w))]


# ------------------------------------------------------------------ block F
def block_F():
    n0 = CHECKS
    G = 10 ** 8
    chk(4363 ** 2 == 19035769 and 4363 ** 2 <= G, "4363^2 <= G")
    chk(64 * 23 ** 4 == 17909824 and 64 * 23 ** 4 <= G, "64 23^4 <= G")
    chk(Fraction(10 ** 12, 52500) <= G, "C0 c_B <= G")
    chk(G <= 10 ** 10, "G <= C1")
    chk(Fraction(10 ** 4, 40) == 250 and 250 >= 109, "extension coefficient")
    chk(Fraction(10 ** 4, 72) >= 60, "width-9 coefficient")
    chk(Fraction(G * 25, 36) / (4 * (883 + Fraction(160, 400))) >= 10, "marker coefficient")
    chk(2 * 10 ** 10 * 52500 == 105 * 10 ** 13, "c_q = 1.05e15")
    chk(G * 3 <= 10 ** 10 * 4, "gate at completeness (u >= 3)")
    print("F: %d checks" % (CHECKS - n0))


if __name__ == "__main__":
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print("TOTAL: %d checks, all pass" % CHECKS)
