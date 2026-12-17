#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-base6-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for the independent audit; it shares no code with the
packet verifier docs/research/verify_506_x10_o3_base6.py.

Representation.  A circular word of length N is a Python int with bit t =
letter t.  The defect is the *definitional* count

    D_s = n_11(S, s) - n_11(T, s),   n_11(W, s) = #{i : W_i = W_{i+s} = 1},

on the two length-2m circular words S = w v z and T = w w at s = G - d,
computed by bit rotation and popcount.  The packet verifier instead works with
lists and the C2-DEFECT formula, extracts the quadratic form by polarization
evaluations and evaluates it with a recursive subset sum.  All arithmetic is
exact (integers; Fraction only where rational weights are displayed).  No
randomness, no floating point in any decision.

Blocks
  A  base statement at G0 = 5d + rho: for every binary q-periodic p, every
     rho and every k in [1, G0), D_{G0}(p) <= 0, and for a non-orbit k every
     zero has minperiod(p) < q.  q <= 10, D0 <= 2 (--extended: q <= 12,
     D0 <= 3).  COMPUTED exact, not a proof.
  B  fixed-K family (k = G - K, 0 < K < d): Lemma E-FIX for every t in
     [0,G), Theorem FIX-K, the equality case of Corollary FIX-MONO, and the
     C-K-STEP identity with the T-independence of C - T(cut_A - 2N).
  C  the three refuted reductions of the note (C1 D0-linearity, C2
     D0-monotonicity, C3 domination by rho = 0) with the pinned values.
  D  regressions and the two wording corrections: SLIP-ZERO at rho = 0; the
     pinned m = 19 instance (D = -8, -9, cut_A = 2); the q = 2, m = 25
     failure of the G-difference identity; the fixed-k versus family
     remainder (R-O3B6-2); the m = 25 weight sentence (R-O3B6-1).
  E  range bookkeeping for the reduction: the k-interval not covered by
     RED (k <= 4d + rho) together with FIX-K (k > G - d) is nonempty exactly
     when T > 5 D0.

Usage:
  python3 docs/research/verify_506_x10_o3_base6_audit.py             # default
  python3 docs/research/verify_506_x10_o3_base6_audit.py --extended  # longer ranges
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = [0]
EXTENDED = False

# ------------------------------------------------------------------ helpers
def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + (msg if isinstance(msg, str) else repr(msg)))
    CHECKS[0] += 1


def rot(x, s, length):
    """Rotate the length-`length` word x left by s (bit t becomes bit t-s)."""
    s %= length
    if s == 0:
        return x
    return ((x >> s) | (x << (length - s))) & ((1 << length) - 1)


_REPEAT = {}


def repeated(mask, q, length):
    """The q-periodic word p[0:length] (bit t = p_t) as a bit mask."""
    key = (q, length)
    rep = _REPEAT.get(key)
    if rep is None:
        rep = 0
        for i in range((length + q - 1) // q):
            rep |= 1 << (i * q)
        _REPEAT[key] = rep
    return (mask * rep) & ((1 << length) - 1)


def letter(mask, t, q):
    return (mask >> (t % q)) & 1


def minperiod(mask, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(letter(mask, t, q) == letter(mask, t, per) for t in range(q)):
            return per
    return q


def off_orbit(q, G, k):
    return k % q != 0 and (G - k) % q != 0


def cut_A(mask, q, k):
    return sum((letter(mask, c, q) - letter(mask, c + k, q)) ** 2 for c in range(q))


# ------------------------------------------------------------------ defect
def defect(p, q, d, G, k):
    """Definitional D_{G-d} = n_11(S,G-d) - n_11(T,G-d), S = w v z, T = w w.

    p is the binary q-periodic instance word (int mask), d a multiple of q,
    m = G + d, z = rot_k(w[:G]), v = w[G:m].
    """
    m = G + d
    w = repeated(p, q, m)
    P = w & ((1 << G) - 1)
    v = repeated(rot(p, G % q, q), q, d)
    z = ((P >> k) | (P << (G - k))) & ((1 << G) - 1)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    s = G - d
    N = 2 * m
    return (S & rot(S, s, N)).bit_count() - (T & rot(T, s, N)).bit_count()


def defect_c2(p, q, d, G, k):
    """C2-DEFECT as a list formula (independent cross-check of `defect`).

    b = (v z) - w of length m, w read m-periodically:
    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}.
    """
    m = G + d
    w = [letter(p, t, q) for t in range(m)]
    P = w[:G]
    v = [w[G + t] for t in range(d)]
    z = [P[(t + k) % G] for t in range(G)]
    b = [v[t] - w[t] for t in range(d)] + [z[t] - w[d + t] for t in range(G)]
    s = G - d
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def weights_minusD(q, d, G, k):
    """The unique w with -D(p) = sum_{i<j} w_ij (p_i - p_j)^2 on {0,1}^q.

    For W = -D = sum w (p_i - p_j)^2 the pair coefficient is -2 w_ij, and the
    pair coefficient of a quadratic form is its second difference, so
    w_ij = -(W(ij) - W(i) - W(j) + W(0))/2 = (D(ij) - D(i) - D(j) + D(0))/2.
    """
    def F(mask):
        return defect(mask, q, d, G, k)

    base = F(0)
    diag = [F(1 << i) - base for i in range(q)]
    return {(i, j): Fraction(F((1 << i) | (1 << j)) - diag[i] - diag[j] - base, 2)
            for i in range(q) for j in range(i + 1, q)}


def check_weights_represent(q, w, d, G, k):
    """sum w (p_i-p_j)^2 == -D(p) on every mask, and w is the unique such."""
    for mask in range(1 << q):
        lhs = sum(w[(i, j)] * (letter(mask, i, q) - letter(mask, j, q)) ** 2
                  for (i, j) in w)
        ck(lhs == -defect(mask, q, d, G, k), (q, d, G, k, mask))


def increment_form(q, f1, f2):
    """Values of f2 - f1 on the cube (f1, f2 lists over masks)."""
    return [b - a for a, b in zip(f1, f2)]


# ------------------------------------------------------------------ blocks
def block_A(qmax, d0max):
    """Base statement at G0 = 5d + rho, every p (COMPUTED exact)."""
    forms = zeros = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                for k in range(1, G):
                    orb = not off_orbit(q, G, k)
                    for p in range(1 << q):
                        val = defect(p, q, d, G, k)
                        ck(val <= 0, ("A", q, D0, rho, k, p))
                        if not orb and val == 0:
                            zeros += 1
                            ck(minperiod(p, q) < q, ("A kernel", q, D0, rho, k, p))
                    forms += 1
    return forms, zeros


def block_B(qmax, d0max, tcount):
    """Fixed-K family: E-FIX, FIX-K, FIX-MONO equality, C-K-STEP."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for K in range(1, d):
                    T0 = 5 * D0 + (1 if rho == 0 else 0)
                    for T in range(T0, T0 + tcount):
                        G = q * T + rho
                        m = G + d
                        k = G - K
                        ck(m > 6 * d, ("B regime", q, D0, rho, K, T))
                        P1 = repeated(0, q, m)  # placeholder, recomputed per p
                        for p in range(1 << q):
                            D1 = defect(p, q, d, G, k)
                            D2 = defect(p, q, d, G + q, k + q)
                            N = sum(letter(p, a, q) * (1 - letter(p, a - K, q))
                                    for a in range(q))
                            ck(D2 - D1 == -2 * N, ("B FIX-K", q, D0, rho, K, T, p))
                            ck((D2 - D1 == 0) == (gcd(q, K) % minperiod(p, q) == 0),
                               ("B FIX-MONO", q, D0, rho, K, T, p))
                            cutA = cut_A(p, q, k)
                            R = cutA - 2 * N
                            C1 = D1 + (T - D0) * cutA
                            C2 = D2 + (T + 1 - D0) * cutA
                            ck(C2 - C1 == R, ("B C-K-STEP", q, D0, rho, K, T, p))
                            ck(C1 - T * R == C2 - (T + 1) * R,
                               ("B C-T-independence", q, D0, rho, K, T, p))
                            # Lemma E-FIX, every t in [0,G): e_t matches the
                            # closed form and is unchanged by G -> G+q.
                            w1 = repeated(p, q, m)
                            w2 = repeated(p, q, m + q)
                            P1 = w1 & ((1 << G) - 1)
                            P2 = w2 & ((1 << (G + q)) - 1)
                            for t in range(G):
                                e1 = ((P1 >> ((t + k) % G)) & 1) - ((P1 >> t) & 1)
                                e2 = ((P2 >> ((t + k + q) % (G + q))) & 1) - ((P2 >> t) & 1)
                                f = letter(p, t + k, q) - letter(p, t, q)
                                pred = f - (letter(p, t - K + rho, q) - letter(p, t - K, q)
                                            if t >= K else 0)
                                ck(e1 == e2 == pred, ("B E-FIX", q, D0, rho, K, T, t))
                        forms += 1
    return forms


def block_C():
    """The three refuted reductions, with the values pinned in the note."""
    out = {}
    # C1: w(D0) is not 4 D0 * 1_{<k>-cycle} + w(1).
    q, rho, k = 3, 1, 5
    W = {}
    for D0 in (1, 2):
        d = q * D0
        G = 5 * d + rho
        W[D0] = weights_minusD(q, d, G, k)
        check_weights_represent(q, W[D0], d, G, k)
    ck(W[1] == {(0, 1): Fraction(9, 2), (0, 2): Fraction(9, 2), (1, 2): Fraction(5, 2)},
       "C1 weights D0=1")
    ck(W[2] == {(0, 1): Fraction(15, 2), (0, 2): Fraction(17, 2), (1, 2): Fraction(13, 2)},
       "C1 weights D0=2")
    inc = {e: W[2][e] - W[1][e] for e in W[1]}
    ck(inc == {(0, 1): Fraction(3), (0, 2): Fraction(4), (1, 2): Fraction(4)}, "C1 increment")
    cyc = {}
    for c in range(q):
        j = (c + k) % q
        if c != j:
            cyc[(min(c, j), max(c, j))] = cyc.get((min(c, j), max(c, j)), 0) + 1
    ck(any(inc[e] != 4 * cyc.get(e, 0) for e in inc), "C1 refutation")
    out["C1"] = (sorted((e, str(inc[e])) for e in inc), {e: 4 * cyc.get(e, 0) for e in cyc})
    # The literal displayed formula is false already at D0 = 1: it would give
    # w(1) = 4*1_{cycle} + w(1).  Check the cycle is nonempty.
    ck(len(cyc) > 0 and any(cyc[e] > 0 for e in cyc), "C1 literal formula")
    # orbit-k failure quoted in the note: q = 2, rho = 1, k = 4.
    w1 = weights_minusD(2, 2, 11, 4)[(0, 1)]
    w2 = weights_minusD(2, 4, 21, 4)[(0, 1)]
    ck(w1 == 2 and w2 == 0, "C1 orbit witness")
    # C2: -D does not increase with D0 on the cube.
    q, rho, k = 4, 1, 6
    d1, G1 = 4, 21
    d2, G2 = 8, 41
    v1 = [defect(p, q, d1, G1, k) for p in range(1 << q)]
    v2 = [defect(p, q, d2, G2, k) for p in range(1 << q)]
    inc = increment_form(q, v1, v2)
    ck(max(inc) == 2 and inc[5] == 2, "C2 refutation")
    out["C2"] = (max(inc), inc.index(max(inc)))
    # C3: D(5d+rho) is not <= D(5d) = -4 D0 cut_A as a form.
    q, D0, rho, k = 3, 1, 1, 4
    d = q * D0
    v0 = [defect(p, q, d, 5 * d, k) for p in range(1 << q)]
    v1 = [defect(p, q, d, 5 * d + rho, k) for p in range(1 << q)]
    ck(all(v0[p] == -4 * D0 * cut_A(p, q, k) for p in range(1 << q)), "C3 rho=0 value")
    diff = increment_form(q, v0, v1)
    ck(max(diff) == 2 and diff[1] == 2, "C3 refutation")
    out["C3"] = (max(diff), diff.index(max(diff)), v0[1], v1[1])
    return out


def block_D():
    """Regressions and the two wording corrections (R-O3B6-1, R-O3B6-2)."""
    # D1: SLIP-ZERO at rho = 0.
    for q in range(2, 7):
        for D0 in (1, 2):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                for k in (1, q - 1, q + 1, 4):
                    for p in range(1 << q):
                        ck(defect(p, q, d, G, k) == -(T - D0) * cut_A(p, q, k),
                           ("D SLIP-ZERO", q, D0, T, k, p))
                        if defect(p, q, d, G, k) == 0:
                            ck(gcd(q, k) % minperiod(p, q) == 0,
                               ("D SLIP-ZERO kernel", q, D0, T, k, p))
    # D2: the pinned m = 19 instance.
    ck(defect(0b010, 3, 3, 16, 14) == -8, "D2 D(G)")
    ck(defect(0b010, 3, 3, 19, 14) == -9, "D2 D(G+q)")
    ck(cut_A(0b010, 3, 14) == 2, "D2 cut_A")
    # D3: the q = 2, m = 25 failure (R-O3R5-4 as repaired: G = 21 -> 23).
    ck(defect(0b10, 2, 4, 21, 19) == 0, "D3 D(G)")
    ck(defect(0b10, 2, 4, 23, 19) == 0, "D3 D(G+q)")
    ck(cut_A(0b10, 2, 19) == 2, "D3 cut_A")
    ck(defect(0b10, 2, 4, 23, 19) - defect(0b10, 2, 4, 21, 19) != -2, "D3 not -cut_A")
    # D4 (R-O3B6-2): the rotcls5 remainder is at FIXED k; the note's
    # parenthetical is true only for the family step k -> k+q.
    q, D0, rho, T, k = 2, 1, 1, 5, 10
    d = q * D0
    G = q * T + rho
    K = G - k
    p = 0b10
    cutA = cut_A(p, q, k)
    N = sum(letter(p, a, q) * (1 - letter(p, a - K, q)) for a in range(q))
    fixed_k = defect(p, q, d, G + q, k) - defect(p, q, d, G, k) + cutA
    family = defect(p, q, d, G + q, k + q) - defect(p, q, d, G, k) + cutA
    ck(fixed_k == 0 and cutA - 2 * N == -2, "D4 fixed-k")
    ck(family == cutA - 2 * N, "D4 family")
    # D5 (R-O3B6-1): the m = 25 weights of -D; the note says "-1/2 on
    # {1,2} and {1,3}".  The exact values are -1/2 on {1,2} and 15/2 on {1,3}.
    q, d, G, k = 4, 4, 21, 2
    w = weights_minusD(q, d, G, k)
    check_weights_represent(q, w, d, G, k)
    ck(w[(1, 2)] == Fraction(-1, 2), "D5 w12")
    ck(w[(1, 3)] == Fraction(15, 2), "D5 w13")
    ck(w[(0, 3)] == Fraction(1, 2), "D5 w03")
    # the balancing witness p = 0101 (mask 5): the cut positive edge {0,3} is
    # balanced by the cut negative edge {1,2}.
    pp = 5
    ck(defect(pp, q, d, G, k) == 0, "D5 zero")
    cutpos = [(i, j) for (i, j) in w if w[(i, j)] > 0 and letter(pp, i, q) != letter(pp, j, q)]
    cutneg = [(i, j) for (i, j) in w if w[(i, j)] < 0 and letter(pp, i, q) != letter(pp, j, q)]
    ck(cutpos == [(0, 3)] and cutneg == [(1, 2)], "D5 cut edges")
    ck(w[(0, 3)] + w[(1, 2)] == 0, "D5 balancing")
    return 5


def block_E():
    """Range bookkeeping: for T > 5D0 the interval (4d+rho, G-d] is nonempty.

    This is exactly the k-range covered by neither Corollary RED (k <= 4d+rho)
    nor Theorem FIX-K (k > G-d) at the instance G = qT + rho.
    """
    n = 0
    for q in range(2, 7):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0, 5 * D0 + 4):
                    G = q * T + rho
                    lo, hi = 4 * d + rho, G - d
                    if T > 5 * D0 and rho > 0:
                        ck(lo < hi, ("E gap", q, D0, rho, T))
                        n += 1
                    elif T == 5 * D0:
                        ck(lo == hi, ("E boundary", q, D0, rho, T))
    return n


# ------------------------------------------------------------------ main
def main():
    global EXTENDED
    EXTENDED = "--extended" in sys.argv

    # A0: the definitional defect agrees with the C2-DEFECT list formula.
    a0 = 0
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                for k in range(1, min(G, 3 * q) + 1):
                    for p in range(1 << q):
                        ck(defect(p, q, d, G, k) == defect_c2(p, q, d, G, k),
                           ("A0", q, D0, rho, k, p))
                        a0 += 1
    print("A0 definitional/formula agreements:", a0)

    a = block_A(10, 2) if not EXTENDED else block_A(12, 3)
    b = block_B(5 if not EXTENDED else 6, 2, 2 if not EXTENDED else 3)
    c = block_C()
    dd = block_D()
    e = block_E()
    print("A base forms/zeros:", a)
    print("B fixed-K forms:", b)
    print("C refuted reductions:", c)
    print("D regressions:", dd)
    print("E uncovered-range instances (T > 5D0):", e)
    print("CHECKS:", CHECKS[0])
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
