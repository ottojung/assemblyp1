#!/usr/bin/env python3
"""Independent audit checks for docs/research/m2-plugin-506.md.

Standard library only; every decision is exact (integers and
fractions.Fraction).  This file shares no code with the target verifier
verify_506_m2_plugin.py; it was written from the target note's claims.

It checks the arithmetic and the finite models that Theorem P and
Proposition R actually use:

  * Lemma 2: the majority-of-three inequality on (0, 1/8], the exact
    error formula of the majority rule, and the majority/tie rule as a
    finite combinatorial statement;
  * the confidence bracket delta/2 < 2^-s <= delta for
    s = ceil(log2(1/delta)), including a family where 2^-s approaches
    delta/2;
  * the chain N*(delta_s) <= N*(delta/2) <= 3 N*(delta) on finite
    monotone yardsticks and the B_hat argument of Theorem P /
    Proposition R as an exhaustive integer model, with a negative
    control showing that the factor 3 cannot be replaced by 2;
  * an explicit stopping bound for the B search, from the clean lower
    bound F log(1/delta)/24 with F = B^2 (B-L)/L;
  * the epsilon = 1/20 symmetric substitution channel (probability
    matrix, spectrum, invertibility).

Prints "OK: <n> exact audit checks passed" on success, exits 1 on failure.
"""

from fractions import Fraction as Q
import itertools
import sys

COUNT = 0
FAIL = []


def ok(cond, what):
    global COUNT
    COUNT += 1
    if not cond:
        FAIL.append(what)


def grid_delta(limit_q=120):
    """A finite grid of exact deltas in (0, 1/8] (rationals and dyadics)."""
    vals = set()
    for q in range(2, limit_q + 1):
        for p in range(1, q // 8 + 1):
            vals.add(Q(p, q))
    for k in range(3, 40):
        vals.add(Q(1, 2 ** k))
    return sorted(v for v in vals if 0 < v <= Q(1, 8))


def ceil_log2_recip(d):
    """s = ceil(log2(1/d)) for an exact rational 0 < d <= 1."""
    s = 0
    while Q(1, 2 ** s) > d:
        s += 1
    return s


def majority(outputs):
    """The target note's rule: a class with >= 2 outputs, else W_1."""
    counts = {}
    for w in outputs:
        counts[w] = counts.get(w, 0) + 1
    for w in outputs:
        if counts[w] >= 2:
            return w
    return outputs[0]


# ---------------------------------------------------------------- Lemma 2
def check_lemma2():
    # 3 d^2 <= d/2  <=>  d <= 1/6 for d > 0; the lemma's range is d <= 1/8.
    ok(Q(1, 8) <= Q(1, 6), "1/8 is inside the threshold 1/6")
    ok(3 * Q(1, 6) ** 2 == Q(1, 6) / 2, "3 d^2 = d/2 exactly at d = 1/6")
    ok(not (3 * Q(1, 5) ** 2 <= Q(1, 5) / 2), "3 d^2 > d/2 just above 1/6 (d = 1/5)")
    for d in grid_delta():
        ok(3 * d * d <= 3 * d / 8, "3 d^2 <= 3 d/8 at %s" % d)
        ok(3 * d / 8 < d / 2, "3 d/8 < d/2 at %s" % d)
        p = 3 * d * d * (1 - d) + d ** 3
        ok(p == 3 * d * d - 2 * d ** 3, "majority error formula at %s" % d)
        ok(p <= d / 2, "majority-of-three error <= delta/2 at %s" % d)


def check_tie_rule():
    # Four abstract rotation classes; the true class is 0.  If at least two
    # outputs are correct the rule must be correct, and a majority class is
    # unique when it exists.
    for outs in itertools.product(range(4), repeat=3):
        m = majority(outs)
        two = [c for c in range(4) if sum(1 for w in outs if w == c) >= 2]
        ok(len(two) <= 1, "at most one class has two outputs at %s" % (outs,))
        if two:
            ok(m == two[0], "majority returns the unique 2-class at %s" % (outs,))
        else:
            ok(m == outs[0], "no 2-class falls back to W_1 at %s" % (outs,))
        if sum(1 for w in outs if w == 0) >= 2:
            ok(m == 0, "two correct outputs imply a correct result at %s" % (outs,))


# ---------------------------------------------------------- confidence tape
def check_confidence():
    for d in grid_delta(200):
        s = ceil_log2_recip(d)
        ok(d / 2 < Q(1, 2 ** s) <= d, "delta/2 < 2^-s <= delta at %s" % d)
        ok(s >= 3, "s >= 3 at %s" % d)
        ok(Q(1, 2 ** s) <= Q(1, 8), "delta_s <= 1/8 at %s" % d)
    # Family approaching the boundary: delta = (1-1/q) 2^-k has s = k+1 and
    # 2^-s/delta = q/(2(q-1)) -> 1/2.
    for k in range(3, 12):
        for q in (3, 10, 50, 1000):
            d = (1 - Q(1, q)) * Q(1, 2 ** k)
            s = ceil_log2_recip(d)
            ok(s == k + 1, "s = k+1 near the boundary (k=%d q=%d)" % (k, q))
            ok(Q(1, 2 ** s) == d * Q(q, 2 * (q - 1)),
               "exact ratio near the boundary (k=%d q=%d)" % (k, q))
            ok(Q(1, 2 ** s) > d / 2, "strictly above delta/2 (k=%d q=%d)" % (k, q))
            if q >= 50:
                ok(Q(1, 2 ** s) < d * Q(52, 100),
                   "within 4 percent of delta/2 (k=%d q=%d)" % (k, q))


# --------------------------------------------- Theorem P / Proposition R
def check_plug_in_model():
    # Finite monotone yardsticks N*(B) = (B-L+1) g over B in [L, L+M].
    # Model of Lemma 2 at the worst case: N*(delta_s)(B) = r N*(delta)(B)
    # with r <= 3; model of (a): N* <= N~ <= K N* at delta_s with
    # N~ = c N*(delta_s), 1 <= c <= K.
    for L in (2, 3, 5):
        for g in (1, 2, 3, 7):
            for M in (8, 25):
                for K in (1, 2, 5):
                    for Kp in (1, 3):
                        for c in sorted({1, min(2, K), K}):
                            ok(1 <= c <= K, "N~ is between N* and K N*")
                            for r in (1, 2, 3):
                                for B0 in range(L, L + M):
                                    n0 = (B0 - L + 1) * g

                                    def nstar(B):
                                        return (B - L + 1) * g

                                    def ntilde(B):
                                        return c * r * nstar(B)

                                    for n in range(3 * K * Kp * n0,
                                                   3 * K * Kp * n0 + 3):
                                        cand = [B for B in range(L, L + M + 1)
                                                if Kp * ntilde(B) <= n]
                                        ok(bool(cand), "B_hat exists under the hypothesis")
                                        if cand:
                                            bh = max(cand)
                                            ok(bh >= B0, "B_hat >= B")
                                            ok(Kp * r * nstar(bh) <= n,
                                               "A_{B_hat} applies at n")


def check_factor_three_needed():
    # Negative control: replacing 3 by 2 fails in the worst-case model
    # r = 3, c = K.  This is why Theorem P's chain uses the factor 3.
    L, g, K, Kp = 2, 1, 2, 3
    B0 = L + 4
    n0 = (B0 - L + 1) * g
    n = 2 * K * Kp * n0
    cand = [B for B in range(L, L + 30) if Kp * K * 3 * (B - L + 1) * g <= n]
    bh = max(cand) if cand else None
    ok(bh is None or bh < B0, "factor 2 is not enough in the worst case")


# ------------------------------------------------------- stopping in B
def check_stopping_bound():
    # e < 3: sum_{k<=3} 1/k! + tail, tail <= (1/24) sum (1/5)^j = 5/96.
    partial = Q(1) + 1 + Q(1, 2) + Q(1, 6)
    ok(partial + Q(5, 96) < 3, "e < 3 by the factorial series")
    # Hence ln 8 > 1, and for delta <= 1/8, ln(1/delta) >= ln 8 > 1:
    # N* >= F ln(1/delta)/24 > F/24, so F > 24 n forces N* > n.
    for L in (2, 3, 10, 100):
        ok(Q(L * L * (L - L), L) == 0, "F(L,L) = 0")
        prev = None
        for B in range(L, L + 120):
            F = Q(B * B * (B - L), L)
            if prev is not None:
                ok(F > prev, "F increasing at L=%d B=%d" % (L, B))
            prev = F
        ok(Q((10 * L) ** 2 * (10 * L - L), L) == 900 * L * L,
           "F(10L,L) = 900 L^2")
        for n in (0, 1, 5, 100, 12345):
            Bs = L + 1
            while Q(Bs * Bs * (Bs - L), L) <= 24 * n:
                Bs += 1
            ok(Q(Bs * Bs * (Bs - L), L) > 24 * n, "stop bound reached (L=%d n=%d)" % (L, n))
            for B in range(Bs, Bs + 12):
                ok(Q(B * B * (B - L), L) > 24 * n,
                   "F stays above 24n after B_stop (L=%d n=%d)" % (L, n))


# ------------------------------------------------------------- the channel
def det(m):
    m = [row[:] for row in m]
    n = len(m)
    out = Q(1)
    for c in range(n):
        p = None
        for r in range(c, n):
            if m[r][c] != 0:
                p = r
                break
        if p is None:
            return Q(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            for j in range(c, n):
                m[r][j] -= f * m[c][j]
    return out


def check_channel():
    eps = Q(1, 20)
    K4 = [[(1 - eps) if i == j else eps / 3 for j in range(4)] for i in range(4)]
    for row in K4:
        ok(sum(row) == 1, "channel row sums to 1")
        ok(all(0 <= x <= 1 for x in row), "channel entries in [0,1]")
    ok(det(K4) == Q(14, 15) ** 3, "det K = (14/15)^3")
    for v in ([1, -1, 0, 0], [1, 0, -1, 0], [1, 0, 0, -1]):
        prod = [sum(K4[i][j] * v[j] for j in range(4)) for i in range(4)]
        ok(prod == [Q(14, 15) * x for x in v], "eigenvector at 14/15 for %s" % (v,))
    ok([sum(row) for row in K4] == [Q(1)] * 4, "constant vector is an eigenvector")
    # Two bases: the 16 x 16 tensor power must stay invertible; its
    # eigenvalues are all products of two one-base eigenvalues, so
    # det = (14/15)^(2*9 + 6) = (14/15)^24.
    K16 = [[K4[i // 4][j // 4] * K4[i % 4][j % 4] for j in range(16)]
           for i in range(16)]
    ok(det(K16) == Q(14, 15) ** 24, "det of the 2-base channel = (14/15)^24")


def main():
    check_lemma2()
    check_tie_rule()
    check_confidence()
    check_plug_in_model()
    check_factor_three_needed()
    check_stopping_bound()
    check_channel()
    if FAIL:
        for name in FAIL[:20]:
            print("FAIL: " + name)
        print("FAILED: %d of %d checks" % (len(FAIL), COUNT))
        return 1
    print("OK: %d exact audit checks passed" % COUNT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
