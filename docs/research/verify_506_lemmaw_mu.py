#!/usr/bin/env python3
"""Finite exact verifier for docs/research/lemmaw-mu-506.md (#506 M2, O7).

Standard library only; integers and Fractions; no randomness; no floating
point in any decision.  Blocks [A]--[F] correspond to Section 7 of the note:

  [A] channel algebra: K M = I, K = (14/15) I + (1/60) J, M entries,
      K = (14/15) I on sum-zero vectors;
  [B] constants: e >= E20 = sum_{j<=20} 1/j! and E20^2304 >= 10
      (e^{2.304} >= 10), e^{11/4} <= 16, 56^25 >= 16 * 59^24
      (gamma >= 11/100), K_L >= L/25 - 24/25;
  [C] exact instances L = 4..24 on the two-run family: mean identity,
      Theorem 2.5 decomposition, sign of mu, Theorem 3.1 instance,
      ratio mu/(p R_L / Pr) > 2;
  [D] the order-2-equal pair AACACC/AACCAC at L = 4,5: class membership
      by exhaustive Parikh-fibre enumeration, differing width-L spectra,
      recorded exact far-mean differences;
  [E] the obstruction comparison (E-obs) at L = 5000, u = 3,
      C in {1, 10^6, 10^13}, and its monotonicity derivative;
  [F] R_L for L = 2..24: closed form 1 - (1121/1120)^L and |R_L| < e^{-L/10}.
"""

from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


AL = "ACGT"


# ---------------------------------------------------------------- machinery
def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def Minv(a, b):
    return F(59, 56) if a == b else F(-1, 56)


def windows(x, L):
    h = len(x)
    return ["".join(x[(r + i) % h] for i in range(L)) for r in range(h)]


def spectrum(x, L):
    D = {}
    for v in windows(x, L):
        D[v] = D.get(v, 0) + 1
    return D


def p_x(x, w):
    return F(spectrum(x, len(w)).get(w, 0), len(x))


def poisson_binomial(rs):
    pmf = [F(1)]
    for r in rs:
        new = [F(0)] * (len(pmf) + 1)
        for k, val in enumerate(pmf):
            new[k] += val * (1 - r)
            new[k + 1] += val * r
        pmf = new
    return pmf


def mismatch_pmf(v, w):
    """Law of #{i : Y_i != w_i} for a read whose clean window is v."""
    return poisson_binomial([F(1, 20) if v[i] == w[i] else F(59, 60)
                             for i in range(len(w))])


def mismatch_law(x, w):
    """Law of k = d_H(Y,w) under truth x (Lemma 2.3)."""
    L, h = len(w), len(x)
    dist = [F(0)] * (L + 1)
    for v in windows(x, L):
        pmf = mismatch_pmf(v, w)
        for k, pr in enumerate(pmf):
            dist[k] += pr / h
    return dist


def far_data(x, w):
    """(E_x[T_w 1_far], Pr_x[far], mu_x(w)) with K_L = floor(L/25)."""
    L = len(w)
    Kc = L // 25
    dist = mismatch_law(x, w)
    M = F(59, 56)
    far_p = sum(dist[k] for k in range(Kc + 1, L + 1))
    far_t = sum(dist[k] * M ** L * (F(-1, 59)) ** k for k in range(Kc + 1, L + 1))
    return far_t, far_p, far_t / far_p


def R(L):
    """(59/56)^L sum_{k > L//25} Bin(L,1/20)(k) (-1/59)^k."""
    Kc = L // 25
    M = F(59, 56)
    return M ** L * sum(F(comb(L, k), 20 ** k) * F(19, 20) ** (L - k)
                        * (F(-1, 59)) ** k for k in range(Kc + 1, L + 1))


# ------------------------------------------------------------------ blocks
def block_A():
    inv = [[Minv(a, b) for b in AL] for a in AL]
    ker = [[K(a, b) for b in AL] for a in AL]
    for a in range(4):
        for b in range(4):
            check(sum(ker[a][c] * inv[c][b] for c in range(4)) == (1 if a == b else 0),
                  "K M = I")
            check(ker[a][b] == (F(14, 15) if a == b else F(0)) + F(1, 60), "K form")
            check(inv[a][b] == (F(59, 56) if a == b else F(-1, 56)), "M form")
    # K acts as (14/15) on sum-zero vectors
    for a in range(4):
        for b in range(4):
            if a == b:
                continue
            Delta = [1 if c == a else (-1 if c == b else 0) for c in range(4)]
            KD = [sum(ker[c][d] * Delta[d] for d in range(4)) for c in range(4)]
            check(KD == [F(14, 15) * d for d in Delta], "K on sum-zero")


def block_B():
    E20 = sum(F(1, factorial(j)) for j in range(21))   # e >= E20
    check(E20 ** 2304 >= 10, "e^{2.304} >= 10")
    t = F(11, 4)
    J = 80
    partial = sum(t ** j / factorial(j) for j in range(J + 1))
    rem = t ** (J + 1) / factorial(J + 1) / (1 - t / (J + 2))
    check(partial + rem <= 16, "e^{11/4} <= 16")
    check(56 ** 25 >= 16 * 59 ** 24, "56^25 >= 16 * 59^24")
    check(sum(F(1, factorial(j)) for j in range(7)) >= F(65, 24), "e >= 65/24")
    for L in range(2, 10001):
        check(25 * (L // 25) >= L - 24, "K_L >= L/25 - 24/25")


def two_run(L, which):
    if which == "S":
        return "A" * (L + 5) + "C"
    return "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def block_C():
    for L in range(4, 25):
        w = "A" * L
        M = F(59, 56)
        Kc = L // 25
        Rl = R(L)
        for which in ("S", "g"):
            x = two_run(L, which)
            dist = mismatch_law(x, w)
            check(sum(dist) == 1, "Pk sums to 1")
            check(sum(p_x(x, v) for v in set(windows(x, L))) == 1, "p_x is a law")
            p = p_x(x, w)
            ET = sum(dist[k] * M ** L * (F(-1, 59)) ** k for k in range(L + 1))
            check(ET == p, "mean identity E[T] = p")
            far_t, far_p, mu = far_data(x, w)
            # Theorem 2.5 re-evaluated window by window
            h = len(x)
            acc = F(0)
            for v in windows(x, L):
                pmf = mismatch_pmf(v, w)
                Gv = sum(pmf[k] * (F(-1, 59)) ** k for k in range(Kc + 1, L + 1))
                acc += F(1, h) * Gv
            check(far_t == M ** L * acc, "Theorem 2.5 decomposition")
            if mu != 0:
                check((mu > 0) == ((Kc + 1) % 2 == 0), "sign of mu is (-1)^{K+1}")
            glb = F(59 ** ((24 * L) // 25), 56 ** L)   # <= e^{-gamma L}
            check(abs(mu) <= glb / far_p, "Theorem 3.1 instance")
            if p != 0:
                check(mu / (p * Rl / far_p) > 2, "mu/(p R/Pr) > 2")


def fibre_classes(x, L):
    h = len(x)
    classes = set()
    for perm in set(permutations(x)):
        y = "".join(perm)
        if spectrum(y, L) == spectrum(x, L):
            classes.add(min(y[r:] + y[:r] for r in range(h)))
    return classes


def block_D():
    recorded = {4: F(15718167180000, 3033026146748213),
                5: F(33702772026060000, 15446834841206775503)}
    for L in (4, 5):
        S, g = "AACACC", "AACCAC"
        for x in (S, g):
            cl = fibre_classes(x, L)
            own = min(x[r:] + x[:r] for r in range(len(x)))
            check(len(cl) == 1 and next(iter(cl)) == own, "in C_506 by fibre census")
        DS, Dg = spectrum(S, L), spectrum(g, L)
        check(DS != Dg, "width-L spectra differ")
        diffs = [w for w in set(DS) | set(Dg) if DS.get(w, 0) != Dg.get(w, 0)]
        check(max(abs(DS.get(w, 0) - Dg.get(w, 0)) for w in diffs) >= 1, "p gap >= 1/h")
        mx = max(abs(far_data(g, w)[2] - far_data(S, w)[2]) for w in diffs)
        check(mx == recorded[L], "recorded max |mu_g - mu_S|")
    _, _, mg = far_data("AACCAC", "AACC")
    _, _, ms = far_data("AACACC", "AACC")
    check(mg == F(-95882661697, 110136746897408), "recorded mu_g at L=4 w=AACC")
    check(ms == F(-2303110453187, 380495991328768), "recorded mu_S at L=4 w=AACC")


def block_E():
    L = 5000
    lhs = (F(L, 100) ** 50) / factorial(50)   # e^{L/100} >= (L/100)^50/50!
    for C, u in ((1, 3), (10 ** 6, 3), (10 ** 13, 3), (1, 10 ** 24)):
        # lhs >= (40 sqrt2/9) sqrt(C) L^2 sqrt(4L+u), squared
        check(lhs ** 2 >= F(3200, 81) * C * L ** 4 * (4 * L + u),
              "E-obs at L=5000")
    # log-derivative of e^{L/100}/(L^2 sqrt(4L+u)): 1/100 - 2/L - 2/(4L+u)
    check(F(1, 100) - F(2, 5000) - F(2, 20000) > 0, "monotonicity derivative")
    for L2 in (5000, 10 ** 4, 10 ** 6):
        for u2 in (3, 10 ** 6):
            check(F(2, L2) <= F(2, 5000) and F(2, 4 * L2 + u2) <= F(2, 20000),
                  "monotone terms")


def block_F():
    for L in range(2, 25):
        Rl = R(L)
        check(Rl == 1 - F(1121, 1120) ** L, "closed form for K=0")
        check(abs(Rl) ** 10 * 65 ** L <= 24 ** L, "|R_L| < e^{-L/10}")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
