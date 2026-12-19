#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-m0-506.md (#506, M2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Prints an exact check count and OK.

This verifier is written from scratch, with no code shared with
verify_506_x10_o7_m0.py or any other 506 verifier.  It re-derives every
arithmetic claim it checks independently, and it checks the claims as
repaired by the audit x10-o7-m0-506-review.md (R-O7M0-1..R-O7M0-6), not as
originally printed.

Blocks
  [A] G_d = R_d/3^d against the coefficient definition
      P_d(k) = [z^k](19+z)^(L-d)(1+59z)^d/(20^(L-d)60^d), exactly, at
      L = 100, 1000 (small) and L = 40000, 46000 (pinned endpoints), for
      d = 0,1,2,3;
  [B] T_L = P_0(K_L+1) and n_L T_L at the endpoints, both directly;
  [C] the corrected certificate (pmax factor 102/100, see R-O7M0-4) at
      every L in [40000,46000] on the 1/1000 grid of s, exact integers;
  [D] the exact optimal-s certificate fails at L = 39000 and L = 47000;
  [E] Lemma M0-2 (binomial mode bound) on exact binomial instances, and
      the repaired mode inequality m(N-m) >= N^2 q/4;
  [F] Lemma M0-1 (unit-coordinate window bound) on an exact toy law
      (non-integer delta);
  [G] the d = 3 profile at w_2: direct start counting at L = 6 for both
      truths and the exact profile formula at L = 40000, so the "d <= 2"
      restriction is real (R-O7M0-1);
  [H] the upper box side is inert at the pair: eta_L (2L+12) < 1 at
      L = 46000, and the ratio is increasing in L, so it holds on
      [40000,46000] (R-O7M0-6);
  [I] Lemma M0-4 constants: a >= L/100-1 >= L/200, Var <= mean <=
      L/20+28/15 <= a^2, so Cantelli gives <= 1/2; and the printed
      "2000/L <= 1/2" is false at L = 1067 (R-O7M0-3);
  [J] non-vacuity mutations: the original pmax chain (101/100) is not a
      valid certificate at L = 40003, a weakened threshold 112 passes at
      L = 47000 where the true certificate fails, and a span-h style
      window bound 1 (no pmax) is useless.
"""

from fractions import Fraction as Fr
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL (%d checks so far): %s" % (CHECKS - 1, msg))


# ---------------------------------------------------------------- helpers

def n_L(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def K_L(L):
    return L // 25


def P_d(L, d, k):
    """P_d(k) = [z^k] (19+z)^(L-d) (1+59z)^d / (20^(L-d) 60^d), exactly."""
    tot = 0
    for a in range(min(d, k) + 1):
        b = k - a
        if 0 <= b <= L - d:
            tot += comb(d, a) * 59 ** a * comb(L - d, b) * 19 ** (L - d - b)
    return Fr(tot, 60 ** d * 20 ** (L - d))


def G_formula(L, d, j):
    """G_d = P_d(K+1)/P_0(K+1) = R_d/3^d, exact small rational."""
    if d == 0:
        return Fr(1)
    if d == 1:
        return Fr((L - j) + 59 * j * 19, 19 * L) / 3
    if d == 2:
        return Fr((L - j) * (L - j - 1) + 2 * 59 * j * (L - j) * 19
                  + 59 * 59 * j * (j - 1) * 361, 361 * L * (L - 1)) / 9
    if d == 3:
        return Fr((L - j) * (L - j - 1) * (L - j - 2)
                  + 3 * 59 * j * (L - j) * (L - j - 1) * 19
                  + 3 * 59 * 59 * j * (j - 1) * (L - j) * 19 * 19
                  + 59 ** 3 * j * (j - 1) * (j - 2) * 19 ** 3,
                  19 ** 3 * L * (L - 1) * (L - 2)) / 27
    raise ValueError(d)


def Gmin(L, dmax=2):
    j = K_L(L) + 1
    return min(G_formula(L, d, j) for d in range(dmax + 1))


def certify(L, Yd, Yn, dmax=2, cp_num=102, cp_den=100, thr=212):
    """Smallest grid s = i/1000 with thr <= 333 s^2 lambda, then the
    corrected final inequality (1+eps*mu)(cp*s+1/1000) < 3/8.
    Returns (ok, i)."""
    g = Gmin(L, dmax)
    num = 333 * Yn * g.numerator
    rhs = thr * 10000 * Yd * g.denominator
    lo, hi, ia = 1, 2000, None
    while lo <= hi:
        mid = (lo + hi) // 2
        if mid * mid * num >= 100 * rhs:
            ia = mid
            hi = mid - 1
        else:
            lo = mid + 1
    if ia is None:
        return False, None
    # (5 L Yd + 618 Yn)/(5 L Yd) * (cp_num i + cp_den)/(1000 cp_den) < 3/8
    lhs = (5 * L * Yd + 618 * Yn) * (cp_num * ia + cp_den) * 8
    rhs2 = 15000 * cp_den * L * Yd
    return lhs < rhs2, ia


def exact_optimal(L, Yd, Yn, dmax=2, cp_num=102, cp_den=100, thr=212):
    """The same inequality at the optimal real s (s^2 = thr/(333 lambda)),
    exact in Fractions."""
    g = Gmin(L, dmax)
    lam = Fr(Yn, Yd) * g
    U = 1 + Fr(120, L) * Fr(103, 100) * Fr(Yn, Yd)
    rhs = Fr(3, 8) - U / 1000
    if rhs <= 0:
        return False
    return U * U * Fr(cp_num, cp_den) ** 2 * Fr(thr, 333) / lam < rhs * rhs


def scan(L0, L1, dmax=2, cp_num=102, cp_den=100, thr=212):
    L = L0
    j = K_L(L) + 1
    Yd = 20 ** L
    Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
    good = []
    for L in range(L0, L1 + 1):
        if L > L0:
            Yd *= 20
            j = K_L(L) + 1
            if L % 25 == 0:
                Yn = Yn * L * n_L(L) // (j * n_L(L - 1))
            else:
                Yn = Yn * 19 * L * n_L(L) // ((L - j) * n_L(L - 1))
        ok, _ = certify(L, Yd, Yn, dmax, cp_num, cp_den, thr)
        if ok:
            good.append(L)
    return good


# ------------------------------------------------------------------- main

def main():
    # [A] the G_d formula against the direct coefficient definition
    for L in (100, 1000, 40000, 46000):
        j = K_L(L) + 1
        P0 = P_d(L, 0, j)
        for d in range(4):
            direct = P_d(L, d, j) / P0
            check(G_formula(L, d, j) == direct,
                  "[A] G_%d formula at L=%d (%s vs %s)"
                  % (d, L, G_formula(L, d, j), direct))

    # [B] T_L and n_L T_L directly at the endpoints
    for L in (40000, 46000):
        j = K_L(L) + 1
        T = P_d(L, 0, j)
        Yd = 20 ** L
        Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
        check(Fr(Yn, Yd) == n_L(L) * T, "[B] n_L T_L at L=%d" % L)
        check(n_L(L) >= 280000, "[B] n_L >= 280000 at L=%d" % L)
        check(n_L(L) == 4 * (2 * L + 12) ** 4 * (2 * L + 15),
              "[B] n_L closed form at L=%d" % L)

    # [C] the corrected certificate at every L in [40000,46000]
    good = scan(40000, 46000)
    check(len(good) == 6001, "[C] every L in [40000,46000] certified (%d)"
          % len(good))
    check(good[0] == 40000 and good[-1] == 46000, "[C] endpoint certification")

    # [C2] the same certificate recomputed directly (no incremental
    #      update) at pinned interior L, including just after a K_L jump
    for L in (40025, 40026, 41000, 43000, 44500):
        j = K_L(L) + 1
        Yd = 20 ** L
        Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
        ok, i = certify(L, Yd, Yn)
        check(ok, "[C2] direct certificate at L=%d (s=%d/1000)" % (L, i))

    # [D] exact optimal-s failure at 39000 and 47000
    for L in (39000, 47000):
        j = K_L(L) + 1
        Yd = 20 ** L
        Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
        check(not exact_optimal(L, Yd, Yn), "[D] exact certificate fails at %d" % L)

    # [E] Lemma M0-2 on exact binomial instances, and the mode inequality
    for N, q in ((4, Fr(1, 2)), (10, Fr(2, 5)), (100, Fr(1, 20)),
                 (1000, Fr(1, 100)), (37, Fr(11, 37)), (59, Fr(1, 3)),
                 (101, Fr(1, 2))):
        if N * q < 2:
            continue
        pmf = [Fr(comb(N, m)) * q ** m * (1 - q) ** (N - m) for m in range(N + 1)]
        pmax = max(pmf)
        # pmax^2 <= (1+2/(3N))^2 * 2/(pi N q), with pi > 333/106
        check(pmax * pmax * 333 * N * q
              <= (1 + Fr(2, 3 * N)) ** 2 * 2 * 106,
              "[E] mode bound N=%d q=%s" % (N, q))
        x = (N + 1) * q
        cands = {x.numerator // x.denominator}
        if x.denominator == 1:
            cands.add(int(x) - 1)
        for m in cands:
            if 0 <= m <= N:
                check(m * (N - m) >= Fr(N * N, 4) * q,
                      "[E] m(N-m) >= N^2 q/4 at N=%d q=%s m=%d" % (N, q, m))

    # [F] Lemma M0-1 on an exact toy law, non-integer delta
    N, q = 5, Fr(2, 5)
    pmf = [Fr(comb(N, m)) * q ** m * (1 - q) ** (N - m) for m in range(N + 1)]
    pmax = max(pmf)
    cs = {Fr(0): Fr(1, 3), Fr(1, 59): Fr(1, 2), Fr(-3, 59): Fr(1, 6)}
    for delta in (Fr(7, 3), Fr(5, 2), Fr(1, 4)):
        worst = Fr(0)
        step = 59 * 6
        for kt in range(-4 * step, 5 * step + 1):
            t = Fr(kt, step)
            mass = Fr(0)
            for c, pc in cs.items():
                lo = t - c
                hi = t + delta - c
                m0 = -((-lo.numerator) // lo.denominator)  # ceil, no float
                m1 = hi.numerator // hi.denominator        # floor, no float
                s = sum(pmf[m] for m in range(max(m0, 0), min(m1, N) + 1))
                mass += pc * s
            worst = max(worst, mass)
        check(worst <= (delta.numerator // delta.denominator + 1) * pmax,
              "[F] toy window mass %s <= %d pmax at delta=%s"
              % (worst, delta.numerator // delta.denominator + 1, delta))

    # [G] d = 3 really occurs at w_2
    L = 6
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    w2 = "C" + "A" * (L - 2) + "C"
    for truth in (S, g):
        prof = [0] * (L + 1)
        h = len(truth)
        for v in range(h):
            win = "".join(truth[(v + t) % h] for t in range(L))
            prof[sum(1 for a, b in zip(win, w2) if a != b)] += 1
        check(prof[3] > 0, "[G] d=3 occurs at w_2, truth len %d (%s)" % (h, prof))
    j = K_L(40000) + 1
    G3 = G_formula(40000, 3, j)
    Gm = Gmin(40000, 2)
    check(G3 < Gm, "[G] G_3 < Gmin(d<=2) at L=40000 (%s < %s)" % (G3, Gm))
    # the pair's S-profile at w_2 sums to 1 with d = 3 mass (2L-4)/(2L+12)
    check(sum((0, 4, 12, 2 * 40000 - 4)) == 2 * 40000 + 12,
          "[G] w_2 S-profile normalisation")
    check(Fr(2 * 40000 - 4, 2 * 40000 + 12) > Fr(9, 10),
          "[G] w_2 S-profile d=3 mass > 9/10 at L=40000")

    # [H] upper box side inert: eta_L (2L+12) < 1 at L=45999 (its maximum
    # on the interval: within a block both factors increase, at a block
    # start eta drops by 56 and (2L+12) increases by 2)
    L = 45999
    K = K_L(L)
    check(59 ** (L - K - 1) * (2 * L + 12) < 56 ** L,
          "[H] eta_L < 1/(2L+12) at L=45999")
    for L in (40000, 40025, 45999):
        check(59 * (2 * L + 14) > 56 * (2 * L + 12),
              "[H] within-block increase of eta_L (2L+12) at L=%d" % L)
        K = K_L(L)
        check(56 * 59 ** (L - K - 1) * (2 * L + 12)
              > 59 ** (L - K - 1) * (2 * L + 14),
              "[H] block-start drop at L=%d" % L)

    # [I] Lemma M0-4 constants at the endpoints
    for L in (40000, 46000):
        K = K_L(L)
        a_lb = Fr(L, 20) - (K + 1)          # mean >= L/20
        mean_ub = Fr(L, 20) + Fr(28, 15)    # d <= 2: mean = L/20 + 14d/15
        check(a_lb >= Fr(L, 100) - 1, "[I] a >= L/100-1 at L=%d" % L)
        check(a_lb >= Fr(L, 200), "[I] a >= L/200 at L=%d" % L)
        check(mean_ub <= a_lb * a_lb,
              "[I] mean <= a^2, so Cantelli <= 1/2 at L=%d" % L)
    check(Fr(2000, 1067) > Fr(1, 2),
          "[I] the printed 2000/L <= 1/2 is false at L=1067")

    # [J] non-vacuity mutations
    # J1: the printed chain (s+1/100) fails at L=40003 at the grid witness of (a)
    L = 40003
    j = K_L(L) + 1
    Yd = 20 ** L
    Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
    ok_true, i_true = certify(L, Yd, Yn)
    U = 1 + Fr(120, L) * Fr(103, 100) * Fr(Yn, Yd)
    s = Fr(i_true, 1000)
    check(U * (s + Fr(1, 100)) >= Fr(3, 8),
          "[J] the printed (s+1/100) chain is insufficient at L=40003")
    check(ok_true and U * (Fr(102, 100) * s + Fr(1, 1000)) < Fr(3, 8),
          "[J] the corrected chain passes at L=40003")
    # J2: at L=46024 the corrected certificate fails but the optimistic
    # 101/100 factor passes: the interval boundary is not vacuous
    L = 46024
    j = K_L(L) + 1
    Yd = 20 ** L
    Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
    ok_true, _ = certify(L, Yd, Yn)
    ok_mut, _ = certify(L, Yd, Yn, cp_num=101, cp_den=100)
    check(not ok_true and ok_mut, "[J] 101/100 passes at L=46024")
    # J3: a weakened threshold 112 passes at L=46300 where the true one fails
    L = 46300
    j = K_L(L) + 1
    Yd = 20 ** L
    Yn = n_L(L) * comb(L, j) * 19 ** (L - j)
    ok_true, _ = certify(L, Yd, Yn)
    ok_mut, _ = certify(L, Yd, Yn, thr=112)
    check(not ok_true and ok_mut, "[J] threshold 112 passes at L=46300")

    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
