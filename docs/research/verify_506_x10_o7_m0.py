#!/usr/bin/env python3
"""Verifier for x10-o7-m0-506.md.

The unit-coordinate window bound for Z = sum_j (-1)^j 59^{-j} N_j,
applied at the two-run pair of x10-o7-w-506.md: for every L in
[40000,46000] the exact certificate

    (1 + (120/L)(103/100) n_L T_L) (s + 1/100) < 3/8
    and  333 s^2 n_L T_L Gmin >= 212

holds with some s > 0, hence (M1) E[Psi_Z(|Z-Z'|)] < 3/8 and (by
Theorem Q of x10-o7-quant-506.md) no box exists at the pair, i.e. (M0).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; no code shared with any other 506
verifier.
"""
import math
from fractions import Fraction
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL (%d checks so far): %s" % (CHECKS - 1, msg))


# ------------------------------------------------------------------ basics
def nL(L):
    """n_L = ceil(4 C0 B^4 (B+3)) with C0 = 1, B = 2L+12 (an integer)."""
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def Pd(d, L, j):
    """P_d(j) = [z^j] (19+z)^(L-d)(1+59z)^d / (20^(L-d) 60^d), exactly."""
    s = Fraction(0)
    for a in range(0, min(d, j) + 1):
        b = j - a
        if 0 <= b <= L - d:
            s += (Fraction(comb(d, a) * 59 ** a, 60 ** d)
                  * Fraction(comb(L - d, b) * 19 ** (L - d - b), 20 ** (L - d)))
    return s


def Gmin_frac(L, j):
    """min over d in {0,1,2} of G_d = P_d(K+1)/P_0(K+1), as a small Fraction.

    G_d = R_d / 3^d with
      R_1 = [(L-j)/19 + 59 j] / L,
      R_2 = [(L-j)(L-j-1)/361 + 2*59 j (L-j)/19 + 59^2 j(j-1)] / (L(L-1)).
    """
    R1 = Fraction((L - j) + 59 * j * 19, 19 * L)
    R2 = Fraction((L - j) * (L - j - 1)
                  + 2 * 59 * j * (L - j) * 19
                  + 59 * 59 * j * (j - 1) * 361,
                  361 * L * (L - 1))
    return min(Fraction(1), R1 / 3, R2 / 9)


def Yn_direct(L):
    j = L // 25 + 1
    return nL(L) * comb(L, j) * 19 ** (L - j)


# ------------------------------------------------- the s-table certificate
# s = i/1000.  Condition (a): lambda_min >= 212/(333 s^2), using pi > 333/106.
# Condition (b): (1 + (120/L)(103/100) nT)(s + 1/100) < 3/8.
def certify(L, Yd, Yn, g, mut=None):
    """Return (ok, i_witness) for the exact s-table certificate at L."""
    num = 333 * Yn * g.numerator
    rhs = 212 * 10000 * Yd * g.denominator
    if mut == "333->133":
        num = 133 * Yn * g.numerator
    if mut == "Gmin->1":
        num = 333 * Yn
    if mut == "212->112":
        rhs = 112 * 10000 * Yd * g.denominator
    U = 5 * L * Yd + 618 * Yn
    if mut == "618->619":
        U = 5 * L * Yd + 619 * Yn
    V = 1500 * L * Yd
    vfac = 9 if mut == "10V->9V" else 10
    # smallest i with i^2 num >= 100 rhs
    lo, hi, ia = 1, 500, None
    while lo <= hi:
        mid = (lo + hi) // 2
        if mid * mid * num >= 100 * rhs:
            ia = mid
            hi = mid - 1
        else:
            lo = mid + 1
    # largest i with 8 (i+10) U < vfac V  (mutant: 8 i U < 10 V)
    extra = 0 if mut == "+1 dropped" else 10
    lo, hi, ib = 1, 500, None
    while lo <= hi:
        mid = (lo + hi) // 2
        if 8 * (mid + extra) * U < vfac * V:
            ib = mid
            lo = mid + 1
        else:
            hi = mid - 1
    if ia is not None and ib is not None and ia <= ib:
        return True, ia
    return False, None


def certify_L(L, mut=None):
    return certify(L, 20 ** L, Yn_direct(L), Gmin_frac(L, L // 25 + 1), mut)


def scan(L0, L1, mut=None):
    """Scan [L0,L1]; incremental exact Yn = n_L C(L,j) 19^(L-j), Yd = 20^L."""
    L = L0
    j = L // 25 + 1
    Yd = 20 ** L
    Yn = nL(L) * comb(L, j) * 19 ** (L - j)
    good = []
    for L in range(L0, L1 + 1):
        if L > L0:
            Yd *= 20
            j = L // 25 + 1
            if L % 25 == 0:
                Yn = Yn * L * nL(L) // (j * nL(L - 1))
            else:
                Yn = Yn * 19 * L * nL(L) // ((L - j) * nL(L - 1))
        ok, _ = certify(L, Yd, Yn, Gmin_frac(L, j), mut)
        if ok:
            good.append(L)
    return good


# ------------------------------------------------ the full exact inequality
def exact_certificate(L):
    """The exact optimal-s inequality, one L at a time (slow)."""
    K = L // 25
    j = K + 1
    C = comb(L, j)
    P = 19 ** (L - j)
    S = [C * P,
         comb(L - 1, j) * (P // 19) + 59 * comb(L - 1, j - 1) * P,
         comb(L - 2, j) * (P // 361) + 2 * 59 * comb(L - 2, j - 1) * (P // 19)
         + 59 * 59 * comb(L - 2, j - 2) * P]
    dmin = 0
    for d in (1, 2):
        if S[d] * 3 ** dmin < S[dmin] * 3 ** d:
            dmin = d
    Smin = S[dmin]
    D = 3 ** dmin
    n = nL(L)
    Yd = 20 ** L
    Yn = n * C * P
    Ud = 5 * L * Yd
    Un = Ud + 618 * Yn
    Rd = 800 * Ud
    Rn = 300 * Ud - 8 * Un
    if Rn <= 0:
        return False
    return 212 * Un * Un * Yd * D * C * P * Rd * Rd < Rn * Rn * 333 * Yn * Smin * Ud * Ud


# --------------------------------------------------------------------- main
def main():
    L0, L1 = 40000, 46000

    # [A] the small-rational G_d formula against the direct P_d definition
    for L in (100, 1000):
        j = L // 25 + 1
        g = Gmin_frac(L, j)
        direct = min(Pd(d, L, j) / Pd(0, L, j) for d in range(3))
        check(g == direct,
              "[A] Gmin formula vs direct P_d at L=%d (%s vs %s)" % (L, g, direct))

    # [B] the incremental Yn update against the direct value (crossing a
    #     K_L jump at L = 25q and staying inside a block)
    for L0b, L1b in ((40000, 40003), (40024, 40027)):
        L = L0b
        j = L // 25 + 1
        Yd = 20 ** L
        Yn = nL(L) * comb(L, j) * 19 ** (L - j)
        for L2 in range(L0b + 1, L1b + 1):
            Yd *= 20
            j = L2 // 25 + 1
            if L2 % 25 == 0:
                Yn = Yn * L2 * nL(L2) // (j * nL(L2 - 1))
            else:
                Yn = Yn * 19 * L2 * nL(L2) // ((L2 - j) * nL(L2 - 1))
        check(Yn == Yn_direct(L1b), "[B] incremental Yn (crossing) at L=%d" % L1b)

    # [C] the exact interval: every L in [L0,L1] is certified, by an s-table
    #     witness or (for at most ten L where the 1/1000 grid misses the
    #     optimal s) by the full exact inequality
    good = set(scan(L0, L1))
    bad = [L for L in range(L0, L1 + 1) if L not in good]
    check(len(bad) <= 10, "[C] grid misses at most ten L in [%d,%d] (%d)"
          % (L0, L1, len(bad)))
    for L in bad:
        check(exact_certificate(L),
              "[C] exact certificate for the grid miss L=%d" % L)
    check(len(good) + len(bad) == L1 - L0 + 1,
          "[C] every L in [%d,%d] certified (%d grid + %d exact)"
          % (L0, L1, len(good), len(bad)))

    # [D] the exact certificate fails outside the interval (non-vacuity)
    for L in (39000, 47000):
        check(not exact_certificate(L), "[D] exact certificate fails at L=%d" % L)

    # [E] the full exact inequality (optimal real s) at pinned interior L
    for L in (40000, 46000):
        check(exact_certificate(L), "[E] exact certificate at L=%d" % L)

    # [F] mutations of the certificate
    #     stricter mutants: killed at L = 40000 (the true check passes)
    for mut in ("333->133", "Gmin->1", "10V->9V"):
        ok_true, _ = certify_L(40000)
        ok_mut, _ = certify_L(40000, mut)
        check(ok_true and not ok_mut,
              "[F] mutation %s killed at L=40000" % mut)
    # optimistic mutants: pass at a pinned L where the exact certificate fails
    for mut, L in (("212->112", 46300), ("+1 dropped", 39700)):
        ok_mut, _ = certify_L(L, mut)
        check(ok_mut, "[F] optimistic mutation %s passes at L=%d" % (mut, L))
        check(not exact_certificate(L),
              "[F] exact certificate fails at the pinned L=%d" % L)

    # [G] the small inputs of the proof at pinned L
    for L in (40000, 46000):
        K = L // 25
        j = K + 1
        check(nL(L) >= 280000, "[G] n_L >= 280000 at L=%d" % L)
        # a = mean - (K+1) >= L/200: mean = L/20 - d/30 >= L/20 - 1/15
        check(Fraction(L, 20) - Fraction(1, 15) - (K + 1) >= Fraction(L, 200),
              "[G] Cantelli scale a >= L/200 at L=%d" % L)
        # consecutive ratio P_d(K+1) <= (27/20) P_d(K), d = 0,1,2
        for d in range(3):
            check(20 * Pd(d, L, j) <= 27 * Pd(d, L, j - 1),
                  "[G] ratio P_%d(K+1) <= 27/20 P_%d(K) at L=%d" % (d, d, L))

    # [H] the combinatorial step of the unit-coordinate lemma on a toy law:
    #     Z = N_0 + c, N_0 ~ Binomial(6,1/3), c in {0,-1/59,-2/59} with
    #     probabilities (1/2,1/3,1/6); for delta = 13/10, every window holds
    #     at most floor(delta)+1 = 2 values of N_0.
    pmf = [Fraction(comb(6, m)) * Fraction(1, 3) ** m * Fraction(2, 3) ** (6 - m)
           for m in range(7)]
    pmax = max(pmf)
    probs = {Fraction(0): Fraction(1, 2), Fraction(-1, 59): Fraction(1, 3),
             Fraction(-2, 59): Fraction(1, 6)}
    delta = Fraction(13, 10)
    worst = Fraction(0)
    step = 59 * 7
    for kt in range(-step, 7 * step + 1):
        t = Fraction(kt, step)
        mass = Fraction(0)
        for c, pc in probs.items():
            lo = t - c
            hi = t + delta - c
            m0 = math.ceil(lo)
            m1 = math.floor(hi)
            s = sum(pmf[m] for m in range(max(m0, 0), min(m1, 6) + 1))
            mass += pc * s
        worst = max(worst, mass)
    check(worst <= (int(delta) + 1) * pmax,
          "[H] toy window mass %s <= %d*pmax" % (worst, int(delta) + 1))

    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
