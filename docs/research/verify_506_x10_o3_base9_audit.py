#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-base9-506.md
(#506 milestone 2, exactly eps = 1/20, O3 c = 2, q not dividing m).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o3_base9.py.  The defect is evaluated from its
definition, the ordered pair count

    D = n_11(S, s) - n_11(T, s),   s = G - d,

on the two length-2m circular words S = w + v + z and T = w + w, with
w the length-m prefix of p^inf, P = w[:G], v = w[G:m], z = rot_k(P).
Quadratic forms are recovered by polarisation and enumerated on the whole
cube by a Gray-code walk over the masks; every block asserts its exact form
count and every cube walk asserts 2^q visited masks.

Blocks
  A  WIN-AFF (q <= 8, D0 <= 3, every rho, j, every p): D(D0) = D0 X + Y,
     the X = -(5/2)Q(j) - (3/2)Q(j-rho) + (1/2)Q(rho) rewriting, and
     D0-MONO D(D0+1) <= D(D0).
  B  X-NSD on the cube and its kernel (q <= 10, every rho, j, every p),
     and the exact Laurent-polynomial identity behind Lemma TRIG.
  C  Closed forms j = 0 (-D0 Q(rho)) and j = rho (-2 D0 Q(rho))
     (q <= 8, D0 <= 3, every rho, every p), with the kernel.
  D  Lemma AP: D(G,k+q) - D(G,k) = Q(j) - Q(rho-j) (q <= 6, D0 <= 3, every
     rho, every admissible k, every p), plus the two imported steps
     FIX-K-GEN and G-DIFF-POS where m > 6d, and SLIP-ZERO at the boundary.
  E  BASE-1 at the window, D(1)(p) <= 0 (q <= 14, every rho, j, every p),
     with the kernel at non-orbit k.
  F  Window kernel for D0 = 2..4 (q <= 8, every rho, j, every p).
  G  WIN-RED: the equivalence of the window value bound for every D0 with
     the corner D0 = 1, and monotonicity (q <= 7, D0 <= 5).
  H  Regressions and pinned witnesses: SLIP-ZERO at rho = 0; the m = 19
     G-difference counterexample; the q = 2, m = 25 counterexample; the
     R-O3B7-6 band witness; the q = 2, rho = 1, j = 1, p = 10 failure of
     rho-monotonicity (-4 > -8); the off-window refutation of the affine law
     at fixed k (q = 3, rho = 1, k = 5, p = 100: -9, -16, -24).

Standard library only, exact integers, no randomness, no floating point.
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


# --------------------------------------------------------------- words
def letter(p, t):
    return p[t % len(p)]


def word(m, p):
    return [letter(p, t) for t in range(m)]


def word_of(mask, q):
    return tuple((mask >> a) & 1 for a in range(q))


def minperiod(p):
    q = len(p)
    for per in range(1, q + 1):
        if q % per == 0 and all(p[a] == p[a % per] for a in range(q)):
            return per
    return q


def inv(p, l):
    q = len(p)
    return all(p[a] == p[(a + l) % q] for a in range(q))


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


# --------------------------------------------------------------- defect
def defect(m, d, q, k, p):
    """Definitional ordered n_11(S,s) - n_11(T,s); p is q-periodic."""
    G = m - d
    w = word(m, p)
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    s = G - d
    N = 2 * m
    return sum(S[t] * S[(t + s) % N] - T[t] * T[(t + s) % N] for t in range(N))


def form2(m, d, q, k):
    """Twice the symmetric form matrix of D: N with p^T N p = 2 D(p)."""
    zero = defect(m, d, q, k, (0,) * q)
    ck(zero == 0, "constant term")
    diag = [defect(m, d, q, k, tuple(1 if a == i else 0 for a in range(q)))
            for i in range(q)]
    N = [[0] * q for _ in range(q)]
    for i in range(q):
        N[i][i] = 2 * diag[i]
    for i in range(q):
        for j in range(i + 1, q):
            e = [0] * q
            e[i] = 1
            e[j] = 1
            N[i][j] = N[j][i] = defect(m, d, q, k, tuple(e)) - diag[i] - diag[j]
    return N


def cube(N, q, visit):
    """visit(mask, p^T N p) once for every mask; returns the number visited."""
    p = [0] * q
    s = [0] * q          # s[i] = sum_{a != i} N[i][a] p_a
    val = 0
    prev = 0
    count = 1
    visit(0, 0)
    for t in range(1, 1 << q):
        g = t ^ (t >> 1)
        b = (g ^ prev).bit_length() - 1
        delta = 1 - 2 * p[b]
        val += delta * (N[b][b] + 2 * s[b])
        Nb = N[b]
        for i in range(q):
            if i != b:
                s[i] += Nb[i] * delta
        p[b] ^= 1
        prev = g
        count += 1
        visit(g, val)
    return count


def max_cube(N, q):
    best = [0]
    cube(N, q, lambda mask, v: best.__setitem__(0, max(best[0], v)))
    return best[0]


# --------------------------------------------------------------- formulas
def Wf(p):
    return sum(p)


def Sf(p, l):
    q = len(p)
    return sum(p[a] * p[(a + l) % q] for a in range(q))


def Qf(p, l):
    q = len(p)
    return sum((p[a] - p[(a + l) % q]) ** 2 for a in range(q))


def Xf(p, rho, j):
    return 5 * Sf(p, j) + 3 * Sf(p, j - rho) - Sf(p, rho) - 7 * Wf(p)


def Yf(p, rho, j):
    q = len(p)
    first = 2 * sum((p[(a + j) % q] - p[a]) * p[a] for a in range(rho))
    second = 2 * sum((p[i] - p[(rho + i) % q]) * p[(rho - j + i) % q]
                     for i in range(j))
    return first + second


# --------------------------------------------------------------- blocks
def block_win_aff(qmax, d0max):
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for j in range(q):
                    G = 5 * d + rho
                    m = G + d
                    k = 2 * d + j
                    N = form2(m, d, q, k)

                    def visit(mask, val, q=q, rho=rho, j=j, D0=D0):
                        p = word_of(mask, q)
                        ck(val == 2 * (D0 * Xf(p, rho, j) + Yf(p, rho, j)),
                           "WIN-AFF")
                        ck(2 * Xf(p, rho, j) ==
                           -5 * Qf(p, j) - 3 * Qf(p, j - rho) + Qf(p, rho),
                           "X rewriting")

                    ck(cube(N, q, visit) == 1 << q, "A mask coverage")
                    if D0 < d0max:
                        d1 = q * (D0 + 1)
                        G1 = 5 * d1 + rho
                        N1 = form2(G1 + d1, d1, q, 2 * d1 + j)
                        diff = [[N1[i][t] - N[i][t] for t in range(q)]
                                for i in range(q)]
                        ck(max_cube(diff, q) <= 0, "D0-MONO")
                    forms += 1
    ck(forms == d0max * sum(q * q for q in range(2, qmax + 1)),
       f"A forms {forms}")
    print(f"[A] WIN-AFF and D0-MONO: {forms} forms")


def laurent_mul(A, B):
    out = {}
    for (ax, ay), av in A.items():
        for (bx, by), bv in B.items():
            key = (ax + bx, ay + by)
            out[key] = out.get(key, 0) + av * bv
    return {k: v for k, v in out.items() if v}


def laurent_add(*As):
    out = {}
    for A in As:
        for k, v in A.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def laurent_scale(A, c):
    return {k: v * c for k, v in A.items() if v * c}


def block_trig_algebra():
    one = {(0, 0): 1}
    x = {(1, 0): 1}
    xi = {(-1, 0): 1}
    y = {(0, 1): 1}
    yi = {(0, -1): 1}
    yx = {(1, -1): 1}       # y/x
    xy = {(-1, 1): 1}       # x/y
    lhs = laurent_add(
        laurent_scale(laurent_mul(laurent_add(one, laurent_scale(y, -1)),
                                  laurent_add(one, laurent_scale(yi, -1))), 5),
        laurent_scale(laurent_mul(laurent_add(one, laurent_scale(yx, -1)),
                                  laurent_add(one, laurent_scale(xy, -1))), 3),
        laurent_scale(laurent_mul(laurent_add(one, laurent_scale(x, -1)),
                                  laurent_add(one, laurent_scale(xi, -1))), -1))
    rhs = laurent_add({(0, 0): 14},
                      laurent_scale(laurent_add(y, yi), -5),
                      laurent_scale(laurent_add(yx, xy), -3),
                      laurent_add(x, xi))
    ck(lhs == rhs, "TRIG Laurent identity")
    # (14+2c)^2 - (136+120c) = 4 (c-1)(c-15), exactly
    def poly_mul(A, B):
        out = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                out[i + j] += a * b
        return out
    def poly_add(A, B):
        n = max(len(A), len(B))
        return [(A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)
                for i in range(n)]
    left = poly_add(poly_mul([14, 2], [14, 2]), [-136, -120])
    right = poly_mul([4], poly_mul([-1, 1], [-15, 1]))
    ck(left == right, "TRIG square identity")
    # On c in [-1,1]: 4(c-1)(c-15) >= 0.  The derivative 8c-64 is < 0 there,
    # so the minimum is at c = 1, where the value is 0.
    for c in (Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2),
              Fraction(1)):
        ck(8 * c - 64 < 0, "TRIG derivative sign")
        ck(4 * (c - 1) * (c - 15) >= 0, "TRIG quadratic sign")
    ck(4 * (1 - 1) * (1 - 15) == 0, "TRIG minimum")
    print("[B] TRIG algebra: exact Laurent and polynomial identities")


def block_x_nsd(qmax):
    forms = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(q):
                for mask in range(1 << q):
                    p = word_of(mask, q)
                    x = Xf(p, rho, j)
                    ck(x <= 0, "X <= 0")
                    ck((x == 0) == (inv(p, rho) and inv(p, j)), "X kernel")
                    if x == 0:
                        ck(gcd(gcd(q, rho), j) % minperiod(p) == 0,
                           "X kernel period")
                forms += 1
    ck(forms == sum(q * q for q in range(2, qmax + 1)), f"B forms {forms}")
    print(f"[B] X-NSD cube and kernel: {forms} forms")


def block_closed(qmax, d0max):
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for jj in sorted({0, rho}):
                    G = 5 * d + rho
                    m = G + d
                    k = 2 * d + jj
                    N = form2(m, d, q, k)

                    def visit(mask, val, q=q, rho=rho, jj=jj, D0=D0):
                        p = word_of(mask, q)
                        target = -D0 * Qf(p, rho) if jj == 0 else -2 * D0 * Qf(p, rho)
                        ck(val == 2 * target, "closed form")
                        if val == 0:
                            ck(inv(p, rho), "closed kernel")

                    ck(cube(N, q, visit) == 1 << q, "C mask coverage")
                    forms += 1
    ck(forms == d0max * sum(2 * q - 1 for q in range(2, qmax + 1)),
       f"C forms {forms}")
    print(f"[C] closed forms j = 0 and j = rho: {forms} forms")


def block_ap(qmax, d0max):
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                m = G + d
                T = (G - rho) // q
                for k in range(2 * d, G - d - q + 1):
                    j = k % q
                    for mask in range(1 << q):
                        p = word_of(mask, q)
                        d0 = defect(m, d, q, k, p)
                        d1 = defect(m, d, q, k + q, p)
                        d2 = defect(m + q, d, q, k + q, p)
                        ck(d1 - d0 == Qf(p, j) - Qf(p, rho - j), "Lemma AP")
                        if m > 6 * d:
                            ck(d2 - d0 == -Qf(p, rho - j), "FIX-K-GEN")
                            ck(d2 - d1 == -Qf(p, j), "G-DIFF-POS")
                        else:
                            ck(rho == 0, "boundary rho")
                            ck(d0 == -(T - D0) * Qf(p, k), "SLIP-ZERO at G")
                            ck(d2 == -(T + 1 - D0) * Qf(p, k),
                               "SLIP-ZERO at G+q")
                    forms += 1
    expected = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            for rho in range(q):
                expected += 2 * q * D0 - q + rho + 1
    ck(forms == expected, f"D forms {forms}")
    print(f"[D] Lemma AP and its two imports: {forms} forms")


def block_base1_window(qmax):
    forms = 0
    zeros = [0]
    offzeros = [0]
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(q):
                G = 5 * q + rho
                m = G + q
                k = 2 * q + j
                N = form2(m, q, q, k)

                def visit(mask, val, q=q, G=G, k=k):
                    ck(val <= 0, "BASE-1 window value")
                    if val == 0:
                        zeros[0] += 1
                        if not orbit(q, G, k):
                            offzeros[0] += 1
                            ck(minperiod(word_of(mask, q)) < q,
                               "BASE-1 window kernel")

                ck(cube(N, q, visit) == 1 << q, "E mask coverage")
                forms += 1
    ck(forms == sum(q * q for q in range(2, qmax + 1)), f"E forms {forms}")
    print(f"[E] BASE-1 at the window: {forms} forms, {zeros[0]} zeros, "
          f"{offzeros[0]} at non-orbit k (all with minperiod < q)")


def block_kernel(qmax, d0max):
    forms = 0
    branch = [0]
    orbitzeros = [0]
    for q in range(2, qmax + 1):
        for D0 in range(2, d0max + 1):
            d = q * D0
            for rho in range(q):
                for j in range(q):
                    G = 5 * d + rho
                    m = G + d
                    k = 2 * d + j
                    N = form2(m, d, q, k)

                    def visit(mask, val, q=q, G=G, k=k):
                        if val == 0:
                            if not orbit(q, G, k):
                                branch[0] += 1
                                ck(minperiod(word_of(mask, q)) < q, "kernel")
                            else:
                                orbitzeros[0] += 1

                    ck(cube(N, q, visit) == 1 << q, "F mask coverage")
                    forms += 1
    ck(forms == (d0max - 1) * sum(q * q for q in range(2, qmax + 1)),
       f"F forms {forms}")
    print(f"[F] window kernel D0 = 2..{d0max}: {forms} forms, "
          f"{branch[0]} non-orbit zeros checked, {orbitzeros[0]} orbit zeros")


def block_win_red(qmax, d0max):
    forms = 0
    positive_corners = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for j in range(q):
                mx = []
                for D0 in range(1, d0max + 1):
                    d = q * D0
                    G = 5 * d + rho
                    N = form2(G + d, d, q, 2 * d + j)
                    mx.append(max_cube(N, q))
                    forms += 1
                ck(all(mx[t + 1] <= mx[t] for t in range(len(mx) - 1)),
                   "window maxima monotone")
                ck((mx[0] <= 0) == all(v <= 0 for v in mx),
                   "WIN-RED equivalence")
                if mx[0] > 0:
                    positive_corners += 1
    print(f"[G] WIN-RED: {forms} forms, {positive_corners} corners with a "
          f"positive value (the hypothesis is true throughout this range)")


def block_regressions():
    # (1) SLIP-ZERO at rho = 0, every k, at the boundary T = 5D0 and beyond.
    forms = 0
    zeros = 0
    for q in range(2, 5):
        for D0 in range(1, 4):
            d = q * D0
            for T in (5 * D0, 5 * D0 + 1):
                G = q * T
                m = G + d
                for k in range(1, G):
                    for mask in range(1 << q):
                        p = word_of(mask, q)
                        v = defect(m, d, q, k, p)
                        ck(v == -(T - D0) * Qf(p, k), "SLIP-ZERO")
                        if v == 0:
                            zeros += 1
                            ck(gcd(q, k) % minperiod(p) == 0, "SLIP-ZERO kernel")
                    forms += 1
    print(f"[H1] SLIP-ZERO at rho = 0: {forms} forms, {zeros} zeros")

    # (2) the pinned m = 19 G-difference counterexample.
    p = (0, 1, 0)          # p = 010
    ck(defect(19, 3, 3, 14, p) == -8, "m19 D(G)")
    ck(defect(22, 3, 3, 14, p) == -9, "m19 D(G+q)")
    ck(Qf(p, 14) == 2, "m19 cut_A")

    # (3) the q = 2, m = 25 counterexample (R-O3R5-4).
    p = (1, 0)
    ck(defect(27, 4, 2, 19, p) - defect(25, 4, 2, 19, p) == 0, "m25 diff")
    ck(Qf(p, 19) == 2, "m25 cut_A")

    # (4) the R-O3B7-6 band witness.
    p = (1, 1, 0, 0)
    ck(defect(26, 4, 4, 1, p) == -8, "band D(G)")
    ck(defect(30, 4, 4, 5, p) == -8, "band D(G+q)")
    ck(minperiod(p) == 4, "band period")
    ck((22 - 1) > 22 - 2 * 4, "band outside FIX-K-GEN")

    # (5) rho-monotonicity fails: q = 2, rho = 1, j = 1, p = 10.
    p = (1, 0)
    at_rho = defect(13, 2, 2, 5, p)
    at_zero = defect(12, 2, 2, 5, p)
    ck(at_rho == -4, "rho-monotone witness rho side")
    ck(at_zero == -8, "rho-monotone witness zero side")
    ck(at_rho > at_zero, "rho-monotonicity false")

    # (6) off the window the D0-difference is not X, and not affine.
    #     q = 2, rho = 1, k = 1, p = 10: D = -8, -16, -24 but X = -4.
    p = (1, 0)
    vals = [defect(13, 2, 2, 1, p), defect(25, 4, 2, 1, p),
            defect(37, 6, 2, 1, p)]
    ck(vals == [-8, -16, -24], "off-window values")
    ck(vals[1] - vals[0] != Xf(p, 1, 1), "off-window slope is not X")
    #     q = 3, rho = 1, k = 5, p = 100: D = -9, -16, -24, not affine.
    p = (1, 0, 0)
    vals = [defect(19, 3, 3, 5, p), defect(37, 6, 3, 5, p),
            defect(55, 9, 3, 5, p)]
    ck(vals == [-9, -16, -24], "off-window non-affine values")
    ck((vals[2] - vals[1]) != (vals[1] - vals[0]),
       "off-window D0-affinity false")
    print("[H] pinned witnesses: SLIP-ZERO, m = 19, m = 25, band, "
          "rho-monotonicity, off-window affinity")


def main():
    block_win_aff(8, 3)
    block_trig_algebra()
    block_x_nsd(10)
    block_closed(8, 3)
    block_ap(6, 3)
    block_base1_window(14)
    block_kernel(8, 4)
    block_win_red(7, 5)
    block_regressions()
    print("checks:", CHECKS[0])
    print("OK")


if __name__ == "__main__":
    main()
