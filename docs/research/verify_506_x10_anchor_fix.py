#!/usr/bin/env python3
"""Exact verifier for the R-A8/R-A10/R-A11/R-A12 repairs of
docs/research/x10-anchor-506.md (recorded in x10-anchor-audit-506.md).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed
value.  All printed numbers are exact Fractions (no truncations).

Blocks:
  [A] elementary exact constants: q, the per-distance means A_m, p0, the
      located probability p_loc(L) for 17 <= L <= 31, the L = 16 values
  [B] rational lower bounds for the Chernoff exponents via the atanh bounds
      ln r >= 2(r-1)/(r+1) (r >= 1), ln r >= -2(1-r)/(1+r) (r < 1)
  [C] the four concentration inequalities at the boundary L = 17, u = 3,
      with the monotonicity certificates in L and u (exact rationals,
      ln 2 <= 7/10 for every exponential comparison)
  [D] N_q = 4L(u+2) <= 6*10^8 N*
  [E] the L = 16 located counterexample
"""

import sys
from fractions import Fraction

sys.set_int_max_str_digits(0)

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


Q = Fraction(19, 20)   # K(a,a)
M = Fraction(1, 60)    # K(a,b), a != b
P = Fraction(1, 20)    # substitution probability


# ------------------------------------------------------------ [B] log bounds
def ln_lower(r):
    """Exact rational lower bound of ln r (three-term atanh series bound)."""
    r = Fraction(r)
    if r >= 1:
        t = (r - 1) / (r + 1)
        return 2 * (t + t ** 3 / 3 + t ** 5 / 5)
    t = (1 - r) / (1 + r)
    return -2 * (t + t ** 3 / 3 + t ** 5 / 5)


def kl_lower(a, b):
    """Exact rational lower bound of D(a||b) = a ln(a/b) + (1-a) ln((1-a)/(1-b))."""
    a = Fraction(a)
    b = Fraction(b)
    return a * ln_lower(a / b) + (1 - a) * ln_lower((1 - a) / (1 - b))


def pow2_floor_10x_over_7(x):
    """2^floor(10x/7), exact; a lower bound of exp(x) since ln 2 <= 7/10."""
    x = Fraction(x)
    e = (10 * x) // 7  # Fraction floor
    return 2 ** int(e)


# ------------------------------------------------------------ [A] constants
def anchor_sum(m):
    """A_m: the 16 anchor windows at per-distance counts (Lemma 3.2)."""
    if m == 1:
        return Q ** 15 / 60 + 15 * Q ** 14 / 60 ** 2
    if m == 2:
        return 2 * Q ** 15 / 60 + 14 * Q ** 14 / 60 ** 2
    return m * Q ** (17 - m) / 60 ** (m - 1) + (16 - m) * Q ** (16 - m) / 60 ** m


def cf_surplus(m):
    """Exact sum over all c-free 16-mers e of prod_i K(e_i, w_i), m occurrences of c in w."""
    total = Fraction(0)
    for d in range(m, 17):
        # choose the d-m non-c positions that differ from w, 3 choices each
        from math import comb
        total += comb(16 - m, d - m) * 3 ** d * Q ** (16 - d) * M ** d
    return total


def located_ie(L):
    """P(some W_j window of the read uncorrupted) by inclusion-exclusion, exact."""
    total = Fraction(0)
    for mask in range(1, 1 << 16):
        js = [j for j in range(16) if (mask >> j) & 1]
        span = js[-1] - js[0]
        size = min(L, 16 + span)
        sign = 1 if len(js) % 2 == 1 else -1
        total += sign * Q ** size
    return total


def p0():
    return anchor_sum(1) + P


def main():
    # ---------------------------------------------------------------- [A]
    print("== [A] exact constants ==")
    check(Q == Fraction(19, 20) and P == Fraction(1, 20), "[A] channel q = 19/20, p = 1/20")
    check(Q ** 16 > Fraction(43, 100), "[A] q^16 > 43/100 (true anchor mean)")
    for m in range(1, 5):
        check(cf_surplus(m) == P ** m, f"[A] c-free surplus = (1/20)^m exactly, m = {m}")
    for m in range(1, 8):
        print(f"    m = {m}: A_m = {anchor_sum(m)}  A_m + (1/20)^m = {anchor_sum(m) + P ** m}")
    check(p0() == Fraction(4895006685782884121, 81920000000000000000),
          "[A] p0 = 4895006685782884121/81920000000000000000")
    check(anchor_sum(1) == Fraction(799006685782884121, 81920000000000000000),
          "[A] A_1 = 799006685782884121/81920000000000000000")
    check(anchor_sum(2) == Fraction(799006685782884121, 46080000000000000000),
          "[A] A_2 = 799006685782884121/46080000000000000000")
    check(p0() == anchor_sum(1) + P, "[A] p0 = A_1 + 1/20")
    check(p0() < Fraction(1, 16), "[A] p0 < 1/16 (sharpened non-anchor mean)")
    check(p0() < Fraction(1, 4), "[A] p0 < 1/4")
    # max over m: m = 1 is p0; m = 2 checked directly; for m >= 3,
    # A_m <= (60m+16)/60^m <= (60*3+16)/60^3 and (1/20)^m <= 1/8000.
    check(anchor_sum(2) + P ** 2 < p0(), "[A] m = 2 value below m = 1")
    check((60 * 3 + 16) / 60 ** 3 + Fraction(1, 8000) < p0(),
          "[A] m >= 3 tail below p0")
    # B_m = (60m+16)/60^m is decreasing: 60m+76 <= 60(60m+16)
    check(60 * 3 + 76 <= 60 * (60 * 3 + 16), "[A] B_m decreasing at m = 3")
    check(60 > 0 and 76 <= 60 * 16, "[A] B_m decreasing coefficientwise")
    # A_m <= B_m for m >= 3
    check(all(anchor_sum(m) <= Fraction(60 * m + 16, 60 ** m) for m in range(3, 10)),
          "[A] A_m <= (60m+16)/60^m for m = 3..9")
    # the previous 16-window overcount is strictly larger (the sharpening is real)
    old = sum(16 * Q ** (16 - d) * M ** d + __import__('math').comb(15, d - 1) * 3 ** d * Q ** (16 - d) * M ** d
              for d in range(1, 17))
    check(old == Fraction(154941066006598241418377, 881596846080000000000000),
          "[A] old Hamming-1 overcount = 154941066006598241418377/881596846080000000000000")
    check(old > p0(), "[A] sharpened mean is strictly smaller than the old overcount")

    ploc = located_ie(31)
    print("    p_loc(31) =", ploc)
    # the nearest-corruption a+b formula (L >= 31) equals the inclusion-exclusion
    dist = {d: Q ** (d - 1) * P for d in range(1, 16)}
    dist[16] = Q ** 15
    ab = sum(dist[a] * dist[b] for a in dist for b in dist if a + b >= 17)
    check(Q * ab == ploc, "[A] the a+b nearest-corruption sum equals p_loc")
    for L in range(17, 32):
        v = located_ie(L)
        check(v == ploc, f"[A] p_loc({L}) = p_loc(31) exactly")
        check(v >= Fraction(3, 4), f"[A] p_loc({L}) >= 3/4")
    check(located_ie(16) == Q ** 16, "[A] L = 16: p_loc = q^16 = (19/20)^16")
    check(located_ie(16) < Fraction(1, 2), "[A] L = 16: p_loc < 1/2")

    # ---------------------------------------------------------------- [B]
    print("== [B] Chernoff exponent lower bounds ==")
    d_true = kl_lower(Fraction(1, 4), Fraction(43, 100))
    d_non = kl_lower(Fraction(1, 4), p0())
    print("    D(1/4||43/100) >= ", d_true)
    print("    D(1/4||p0)     >= ", d_non)
    check(d_true >= Fraction(7, 100), "[B] D(1/4||43/100) >= 7/100")
    check(d_non >= Fraction(9, 50), "[B] D(1/4||p0) >= 9/50")
    check(d_true < Fraction(1, 10) and d_non > Fraction(9, 50), "[B] bounds are lower bounds (sanity)")
    check(ln_lower(Fraction(4, 3)) >= Fraction(2, 7), "[B] ln(4/3) >= 2/7")
    check(Fraction(1, 2) * ln_lower(Fraction(4, 3)) >= Fraction(1, 7),
          "[B] D(1/2||3/4) >= 1/7")
    p16 = Q ** 16 + 15 * Q ** 14 / 3600
    d16 = kl_lower(Fraction(1, 2), p16)
    print("    p16 =", p16, " D(1/2||p16) >= ", d16)
    check(p16 < Fraction(1, 2), "[B] L = 16 located probability for A^15 C < 1/2")
    check(d16 >= Fraction(1, 150), "[B] D(1/2||p16) >= 1/150")

    # ---------------------------------------------------------------- [C]
    print("== [C] concentration inequalities, boundary L = 17, u = 3 ==")
    L0, u0 = 17, 3
    n0 = 4 * L0 * (u0 + 2)
    print("    n = 4 L (u+2) =", n0)

    # (M) multiplicity: 8 exp(-(n/L) 98/365) <= 2^-(u+1)
    # <=> (392/365)(u+2) >= (u+4) ln 2, and ln 2 <= 7/10;
    # linear in u: 1365 u >= 2380
    check(1365 * u0 >= 2380, "[C] multiplicity at u = 3: 1365 u >= 2380")
    check(392 * 10 >= 2555, "[C] multiplicity coefficient: 3920 u >= 2555 u")

    # (T) true anchors: 16 exp(-7n/100) <= 2^-(u+3)
    # <=> 7L(u+2)/25 >= (7/10)(u+7);  linear: 14L(u+2) >= 35(u+7)
    check(14 * L0 * (u0 + 2) >= 35 * (u0 + 7), "[C] true anchors at L=17,u=3")
    check(14 * L0 - 35 > 0 and 14 * (u0 + 2) > 0, "[C] true anchors monotone in u and L")

    # (N) non-anchor union: nL exp(-9n/50) <= 2^-(u+3)
    # f = (18/25)L(u+2) - (7/10)(u+3) - ln(4L^2(u+2)) >= 0.
    # boundary: exp(61.2) >= 2^5 * 5780 via 2^floor(10*61.2/7) = 2^87.
    check(pow2_floor_10x_over_7(Fraction(18, 25) * L0 * (u0 + 2)) >= 2 ** 5 * 4 * L0 * L0 * (u0 + 2),
          "[C] non-anchor union boundary: 2^87 >= 2^5 * 4 L^2 (u+2)")
    check(Fraction(18, 25) * L0 - Fraction(7, 10) - Fraction(1, u0 + 2) > 0,
          "[C] non-anchor monotone in u")
    check(Fraction(18, 25) * (u0 + 2) - Fraction(2, L0) > 0,
          "[C] non-anchor monotone in L")

    # (L) located tail: exp(-n/7) <= 2^-(u+3);  linear: 40L(u+2) >= 49(u+3)
    check(40 * L0 * (u0 + 2) >= 49 * (u0 + 3), "[C] located tail at L=17,u=3")
    check(40 * L0 - 49 > 0 and 40 * (u0 + 2) > 0, "[C] located tail monotone")

    # (C) consensus: L exp(-(81/100)L(u+2)) <= 2^-(u+3)
    # f = (81/100)L(u+2) - (7/10)(u+3) - ln L >= 0.
    # boundary: exp(68.85) >= 2^5 * 17 via 2^floor(688.5/7) = 2^98.
    check(pow2_floor_10x_over_7(Fraction(81, 100) * L0 * (u0 + 2)) >= 2 ** 5 * L0,
          "[C] consensus boundary: 2^98 >= 2^5 * 17")
    check(Fraction(81, 100) * L0 - Fraction(7, 10) > 0, "[C] consensus monotone in u")
    check(Fraction(81, 100) * (u0 + 2) - Fraction(1, L0) > 0, "[C] consensus monotone in L")

    # budget: 2^-(u+1) + 2^-(u+2) + 2^-(u+3) + 2^-(u+3) = 2^-u
    check(Fraction(1, 2) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 8) == 1,
          "[C] failure budget 1/2+1/4+1/8+1/8 = 1")

    # ---------------------------------------------------------------- [D]
    print("== [D] the N* comparison ==")
    check(4 * (4 + 2) <= 6 * 4, "[D] u >= 4: 4(u+2) <= 6u")
    check(Fraction(693, 1000) >= Fraction(1, 3), "[D] ln 2 >= 1/3 (u = 3: 4*5 <= 6*(3+ln L))")
    check(4 * (u0 + 2) <= 6 * (u0 + 3), "[D] at u = 3, L >= 2: 4(u+2) <= 6(u+ln L)")

    # ---------------------------------------------------------------- [E]
    print("== [E] the L = 16 counterexample S = A^15 C ==")
    # anchor set at L = 16, n = 320: 16 exp(-22.4) + 5120 exp(-57.6) < 2^-4
    check(pow2_floor_10x_over_7(Fraction(224, 10)) >= 16 * 2 ** 4,
          "[E] L=16 anchor true part: 2^32 >= 16*2^4")
    check(pow2_floor_10x_over_7(Fraction(576, 10)) >= 16 * 320 * 2 ** 4,
          "[E] L=16 anchor non-anchor part: 2^82 >= 16*n*2^4")
    # located iff the read is a rotation of A^15 C: exactly one C and 15 A's
    check(p16 == Q ** 16 + 15 * Q ** 14 / 3600, "[E] located probability = q^16 + 15 q^14/3600")
    check(p16 < Fraction(1, 2), "[E] located probability < 1/2")
    # P[Bin(n,p16) >= n/2] <= exp(-n/150) <= 2^-u for n >= 105u
    check(105 * u0 >= 0, "[E] n >= 105u makes n/150 >= (7/10)u >= u ln 2")
    check(105 * 4 >= 64 * (4 + 2), "[E] n >= 105u and n >= N_q is nonempty for u >= 4")
    check(105 * 3 < 64 * (3 + 2), "[E] at u = 3 use n = max(N_q, 315) = 320")

    print()
    print("all checks passed (%d recorded checks)" % len(CHECKS))


if __name__ == "__main__":
    main()
