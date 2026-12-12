#!/usr/bin/env python3
"""Finite exact checks for x9-certified-length-frontier-506.md (#506, milestone 2).

Standard library only. Exact integers and Fractions throughout; no floating
point in any assertion; no randomness. Checks finite arithmetic and a small
spectrum probe only; the analytical steps are the proofs in the note.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

N = 0


def ok(cond, msg):
    global N
    assert cond, "FAILED: " + msg
    N += 1


# ---------- exact spectrum helpers ----------
def windows(w, L):
    ww = w + w
    return [ww[s:s + L] for s in range(len(w))]


def primitive(w):
    h = len(w)
    return all(not (h % d == 0 and w == w[:d] * (h // d)) for d in range(1, h))


def bareiss_det(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    break
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
        if prev == 0:
            return 0
    return A[n - 1][n - 1]


def euler_count(w, L):
    """BEST edge-labelled Euler-circuit count of the length-L spectrum graph."""
    sp = windows(w, L)
    verts = sorted(set(e[:-1] for e in sp) | set(e[1:] for e in sp))
    idx = {v: i for i, v in enumerate(verts)}
    outd = defaultdict(int)
    loops = defaultdict(int)
    n = len(verts)
    Lm = [[0] * n for _ in range(n)]
    for e in sp:
        u, v = e[:-1], e[1:]
        outd[u] += 1
        if u == v:
            loops[u] += 1
        else:
            Lm[idx[u]][idx[v]] -= 1
    for v in verts:
        Lm[idx[v]][idx[v]] = outd[v] - loops[v]
    M = [row[1:] for row in Lm[1:]]
    prod = 1
    for v in verts:
        prod *= factorial(outd[v] - 1)
    return bareiss_det(M) * prod


def count_pattern(w, P):
    h = len(w)
    ww = w + w
    return sum(1 for s in range(h) if all(ww[s + i] == a for i, a in P.items()))


# ---------- A: the theta correction ----------
L, a = 16000, 1894
eps, lam = F(1, 20), F(14, 15)
p0 = eps * (1 + lam)
theta = F(L, 20) + F(30 * a, 14)
ok(theta == F(34010, 7), "theta = 34010/7")
ok(eps * L + lam * theta == p0 * L + 2 * a, "theta is the anchor-to-clean threshold")
theta_c = (2 + lam) * a / lam**2 + F(L, 10)
ok(theta_c == F(390910, 49), "theta_c = 390910/49")
ok(theta_c > theta, "corrected threshold is larger")
margin = lam**2 * theta_c - lam * a - 2 * a
ok(margin == F(12544, 9), "success margin 12544/9")
expo = 2 * margin * margin / L
ok(expo > 242 and expo < 243, "success exponent in (242,243)")
t_dist = F(3 * L, 4) - theta_c
ok(t_dist == F(197090, 49) and t_dist > 0, "distance deviation")
expo4 = t_dist * t_dist / (8 * L)
ok(expo4 > 126 and expo4 < 127, "distance exponent at c=4 in (126,127)")
h = 2 * L
ok(h * h * 32 < 2**126, "h^2 2^-126 < 1/32")
t_old = F(3 * L, 4) - (theta + F(L, 10))
ok(t_old == F(38790, 7), "old distance deviation")
ok(479 < t_old * t_old / (2 * h) < 480, "old c=2 distance exponent is just below 480")

# ---------- B: rounding and band ----------
for Lg in list(range(2, 101)) + [400, 401, 1000, 16000]:
    for m in range(1, 9):
        for hh in range(Lg, (6 * Lg) // 5 + 1):
            centre = m * hh
            for hg in range(max(Lg, centre - m), centre + m + 1):
                if hh != hg and abs(F(hh) - F(hg, m)) < F(1, 2):
                    ok(m >= 2, "m >= 2 when hhat != h")
                    ok(hg >= m * (hh - F(1, 2)), "h >= m(hhat-1/2)")
for Lg in list(range(2, 101)) + [400, 401, 1000, 16000]:
    ok(F(2 * Lg, 2) == Lg, "h=2L, m=2 gives hhat=L")
    for m in range(3, 9):
        ok(F(2 * Lg, m) < Lg, "h=2L, m>=3 gives hhat<L")
    for hh in range(Lg + 1, (6 * Lg) // 5 + 1):
        for m in range(2, 9):
            centre = m * hh
            for hg in range(max(2 * Lg, centre - m), centre + m + 1):
                if abs(F(hh) - F(hg, m)) < F(1, 2):
                    ok(hg >= 2 * Lg + 1, "wrong in-band hhat>=L+1 needs h>=2L+1")

# ---------- C: gap markers ----------
for Lg in list(range(2, 101)) + [400, 401, 1000, 16000]:
    for c in range(2, 21):
        for Hnum in sorted({Lg, Lg + 1, (4 * Lg) // 3 - 1}):
            H = F(Hnum)
            if not (Lg <= H < F(4 * Lg, 3)):
                continue
            hg = c * H
            ok(hg >= F(4 * Lg, 3), "H=h/c in band and c>=2 gives h>=4L/3")
            for k in range(1, c + 1):
                lhs = 2 * k * Lg - c * H
                rhs = F(k, c * H) - F(1, 2 * Lg)
                if lhs > 0:
                    ok(rhs > 0, "2kL>cH implies mean above threshold")
                elif lhs < 0:
                    ok(rhs < 0, "2kL<cH implies mean below threshold")
                else:
                    ok(rhs == 0, "2kL=cH is the borderline")
for Lg in range(2, 500):
    ok(F(1, 2 * Lg) < F(11, 16 * Lg), "count 1 fails discovery lower threshold at h=2L")
    ok(F(11, 16 * Lg) <= F(1, Lg) <= F(5, 4 * Lg), "count 2 passes discovery at h=2L")
    ok(F(3, 2 * Lg) > F(5, 4 * Lg), "count 3 fails discovery upper threshold at h=2L")
for Lg in list(range(2, 101)) + [400, 401, 1000, 16000]:
    for Hnum in sorted({Lg, Lg + 1, (4 * Lg) // 3 - 1}):
        H = F(Hnum)
        if not (Lg <= H < F(4 * Lg, 3)):
            continue
        # c = 2: a differing offset has k = 1 at each letter, no positive margin
        ok(2 * 1 * Lg <= 2 * H, "c=2, k=1: no positive margin since H>=L")
        for c in range(3, 21):
            for k in range(1, c + 1):
                if 3 * k > 2 * c:
                    ok(2 * k * Lg > c * H, "3k>2c gives positive margin for H<4L/3")

# the L = 12 count-2 example of long-read-soundness-506.md Sec. 4.3
S12 = "AACGAAAATAAAATAAAAAAAAAA"
ok(len(S12) == 24 and primitive(S12), "L=12 example is primitive length 24")
ok(count_pattern(S12, {0: "T"}) == 2, "L=12 example has two T occurrences")
pos = [i for i in range(24) if S12[i] == "T"]
ok(pos == [8, 13], "T positions are 8 and 13")
ok(pos[0] % 12 != pos[1] % 12, "T positions are distinct modulo 12")
ok(2 * 1 * 12 == 2 * 12, "L=12 count-2 differing case is borderline")

# two equal disjoint H-windows on a circle of length 2H force periodicity (finite probe)
for H in range(1, 7):
    for tup in product("AC", repeat=2 * H):
        w = "".join(tup)
        ws = [(w + w)[i:i + H] for i in range(2 * H)]
        for p in range(2 * H):
            q = (p + H) % (2 * H)
            if ws[p] == ws[q]:
                ok(not primitive(w), "equal disjoint half-windows imply non-primitive")
# ... while equal overlapping half-windows do not: AABA at H = 2
ok(primitive("AABA"), "AABA is primitive")
ok([( "AABA" + "AABA")[i:i + 2] for i in range(4)][0] == [( "AABA" + "AABA")[i:i + 2] for i in range(4)][3], "AABA has equal overlapping 2-windows at 0 and 3")

# ---------- D: composition ----------
c_sep = 2**21 * 52500
c_gap = 2**30 * 52500
ok(125 * c_sep < 2**4148, "125 c_sep < 2^4148")
ok(125 * c_gap < 2**4148, "125 c_gap < 2^4148")
ok(5 + 1 <= 16, "k+1 <= 16")
ok(2**4149 == 2 * 2**4148, "C = 2^4149")

# ---------- E: small spectrum probe (finite evidence only) ----------
for Lg in range(4, 11):
    hg = 2 * Lg
    for p in range(1, Lg):
        w = ["A"] * hg
        w[p] = "C"
        w[p + Lg] = "C"
        S = "".join(w)
        if primitive(S):
            ok(euler_count(S, Lg) > 1, "two equal defects at separation L: fibre not certified unique")
ok(euler_count(S12, 12) == 1, "L=12 count-2 example has a unique edge-labelled Euler circuit")

print(f"OK: {N} exact checks passed")
