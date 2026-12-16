#!/usr/bin/env python3
"""Finite exact verifier for docs/research/lemmaw-chern-506.md (#506 M2, O7).

Standard library only; integers and Fractions; no randomness; no floating
point in any decision.  Blocks [A]--[E] correspond to Section 7 of the note:

  [A] channel algebra and the far envelope eta_L: K M = I, M entries,
      exact eta_L values, the 25-step decay and 16*59^24 <= 56^25;
  [B] Bernstein scaffolding: E10/E20 lower bounds, ln2 <= 0.7,
      the s_H certificate (tail <= 1/32 for every n >= 1), the s_B union
      condition instances, Bernstein exponent instances and tail
      conversions;
  [C] exact instances L = 4..10 on the two-run family at w = A^L: mean
      identity, Theorem 2.5 far-mean re-evaluation, |phi| <= eta_L, sign
      of mu, and margin <= 3*eta_L/20 (below the s_H+s_B scale at
      n = 10^4, evidence only);
  [D] DF-small kappa instances: exact (1-kappa)*65^(L/10) bounds at
      L in {100,200,300}, kappa in {1/2,9/10}, plus the induction step;
  [E] regime instances: exhibited L*, header inequality, and the
      U_w >= eta_L base at residues 5000..5024 with 25-step factors.
"""

from fractions import Fraction as F

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


AL = "ACGT"


def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def Minv(a, b):
    return F(59, 56) if a == b else F(-1, 56)


def eta(L):
    return F(59, 56) ** L * F(1, 59 ** (L // 25 + 1))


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
    return poisson_binomial([F(1, 20) if v[i] == w[i] else F(59, 60)
                             for i in range(len(w))])


def far_data(x, w):
    L = len(w)
    Kc = L // 25
    h = len(x)
    M = F(59, 56)
    far_t = F(0)
    far_p = F(0)
    for v in windows(x, L):
        pmf = mismatch_pmf(v, w)
        for k in range(Kc + 1, L + 1):
            pr = pmf[k] / h
            far_p += pr
            far_t += pr * M ** L * (F(-1, 59)) ** k
    return far_t, far_p, far_t / far_p


def E_partial(n):
    from math import factorial
    return sum(F(1, factorial(j)) for j in range(n + 1))


# ------------------------------------------------------------------ blocks
def block_A():
    inv = [[Minv(a, b) for b in AL] for a in AL]
    ker = [[K(a, b) for b in AL] for a in AL]
    for a in range(4):
        for b in range(4):
            check(sum(ker[a][c] * inv[c][b] for c in range(4)) == (1 if a == b else 0),
                  "K M = I")
            check(inv[a][b] == (F(59, 56) if a == b else F(-1, 56)), "M form")
    # envelope values and the exact 25-step decay
    for L in range(2, 41):
        check(eta(L) > 0, "eta positive")
    for L in range(2, 16):
        check(eta(L + 25) * 59 * 56 ** 25 == eta(L) * 59 ** 25, "25-step decay")
    check(16 * 59 ** 24 <= 56 ** 25, "16*59^24 <= 56^25")


def block_B():
    E10 = E_partial(10)
    E20 = E_partial(20)
    check(E10 >= F(2718, 1000), "E10 >= 2.718")
    check(2718 ** 7 >= 1024 * 1000 ** 7, "ln2 <= 0.7")
    check(E20 >= F(65, 24), "E20 >= 65/24")
    check(E20 >= F(5, 2), "E20 >= 5/2")
    # s_H certificate: 9*L1lo >= L1hi*2*(1+U), U^2 >= L1hi, L1 in [33/8,42/10]
    check(9 * F(33, 8) >= F(42, 10) * 2 * (1 + F(21, 10)), "s_H exponent")
    check(F(21, 10) ** 2 >= F(42, 10), "sqrt(4.2) <= 2.1")
    check(F(29, 10) ** 2 >= F(84, 10), "sqrt(8.4) <= 2.9")
    # s_B union condition 49n >= 24 + 4*bitlen(64|T|) on a grid
    for T, n in ((1, 2), (32, 2), (100, 2), (1000, 3), (10 ** 6, 3),
                 (64 * 212, 2), (10 ** 6, 100)):
        check(49 * n >= 24 + 4 * T.bit_length(), "union cond holds")
    # Bernstein exponent instances E = n r^2/(2+2r/3), exact Fractions
    for n, r, floor in ((100, F(1), 37), (10, F(2), 12), (4, F(3), 9)):
        E = F(n) * r * r / (2 + F(2) * r / 3)
        check(E >= floor, "Bernstein exponent instance")
    # tail conversions 2*(24/65)^k <= 1/32, exact integers
    for k in (37, 12, 9):
        check(64 * 24 ** k <= 65 ** k, "tail conversion")


def block_C():
    for L in range(4, 11):
        w = "A" * L
        e = eta(L)
        Kc = L // 25
        M = F(59, 56)
        phis = {}
        for which, x in (("S", "A" * (L + 5) + "C"),
                         ("g", "A" * (L + 12) + "C" + "A" * (L - 2) + "C")):
            h = len(x)
            dist = [F(0)] * (L + 1)
            for v in windows(x, L):
                pmf = mismatch_pmf(v, w)
                for k, pr in enumerate(pmf):
                    dist[k] += pr / h
            check(sum(dist) == 1, "law sums to 1")
            ET = sum(dist[k] * M ** L * (F(-1, 59)) ** k for k in range(L + 1))
            check(ET == p_x(x, w), "mean identity")
            far_t, far_p, mu = far_data(x, w)
            # Theorem 2.5 re-evaluation window by window
            acc = F(0)
            for v in windows(x, L):
                pmf = mismatch_pmf(v, w)
                Gv = sum(pmf[k] * (F(-1, 59)) ** k for k in range(Kc + 1, L + 1))
                acc += F(1, h) * Gv
            check(far_t == M ** L * acc, "far-mean decomposition")
            check(abs(far_t) <= e, "|phi| <= eta_L")
            # mu cross-checked against the aggregate mismatch law (not the
            # definition far_t/far_p, which would be a tautology)
            far_mass = sum(dist[k] for k in range(Kc + 1, L + 1))
            mu_agg = sum(dist[k] * M ** L * (F(-1, 59)) ** k
                         for k in range(Kc + 1, L + 1)) / far_mass
            check(mu == mu_agg, "mu = far mean / far mass (aggregate law)")
            check(mu != 0 and (mu > 0) == ((Kc + 1) % 2 == 0), "sign of mu")
            phis[which] = far_t
        margin = abs(phis["g"] - phis["S"])
        # below 0.15*eta_L, which upper-bounds s_H(10^4)+s_B(10^4,m'):
        # 3*eta*(sqrt(4.2)+sqrt(8.4))/100 <= 3*eta*(2.1+2.9)/100.
        check(margin <= F(3, 20) * e, "margin below Bernstein scale")


def block_D():
    for L in (100, 200, 300):
        k = L // 10
        for num, den in ((1, 2), (1, 10)):  # 1-kappa for kappa in {1/2, 9/10}
            check(F(num, den) * 65 ** k >= 2 * (2 * L + 12) * 24 ** k,
                  "kappa instance")
    check(24 * 232 <= 65 * 212, "induction step at L=100")


def block_E():
    Lstar = 163872 * 5040 * 1250 ** 7
    check(Lstar >= 5040 * 8 * 20484 * 1250 ** 7, "exhibited L*")
    B = 2 * Lstar + 12
    nL = 4 * B ** 4 * (B + 3)
    m = 2 * Lstar + 12
    check(3 * 10 ** 9 * m ** 4 <= nL * Lstar, "header at L*")
    # U_w >= eta_L base: (24/65)^floor(L/10) + eta_L <= 1/(L+6)
    for L in range(5000, 5025):
        r = F(24, 65) ** (L // 10)
        check(r + eta(L) <= F(1, L + 6), "upper side base")
    check(50 * 24 ** 2 <= 7 * 65 ** 2, "r step factor")
    check(141 * 10062 <= 1000 * 10012, "H decrease at L=5000")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
