#!/usr/bin/env python3
"""Independent exact re-audit of docs/research/x10-anchor-506.md (the
R-A8/R-A10/R-A11/R-A12 repaired anchor-consensus note).

This verifier is written from scratch; it does not import or copy the
author's verifier (`verify_506_x10_anchor_fix.py`) or the auditor's
verifier (`verify_506_x10_anchor_audit.py`).  Every quantity is recomputed
from the definitions of the note.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed
value.

Blocks:
  [A] elementary exact constants: q, the per-distance means A_m, p0,
      the c-free surplus, the old 16-window overcount
  [B] the located probability p_loc: inclusion-exclusion for L=17..40,
      the nearest-corruption a+b closed form for L>=31, agreement of the
      two, p_loc >= 3/4, and the L=16 values (q^16 and p16 for A^15 C)
  [C] rational lower bounds for the KL divergences (three-term atanh)
  [D] the four concentration inequalities at the boundary (L=17,u=3)
      and at a spread of (L,u) points, with exact monotonicity checks
      for every L >= 17 and u >= 3
  [E] the four-term error sum 2^-(u+1)+2^-(u+2)+2^-(u+3)+2^-(u+3)=2^-u
  [F] N_q = 4L(u+2) <= 6*10^8 N* via 4(u+2) <= 6(u+ln L)
  [G] the L=16 refutation: p16 < 1/2, D(1/2||p16) >= 1/150,
      n >= 105u suffices, n >= N_q nonempty
"""

import sys
from fractions import Fraction as F
from math import comb

sys.set_int_max_str_digits(0)

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


# ------------------------------------------------------------------ channel
Q = F(19, 20)   # K(a,a)
P = F(1, 20)    # substitution probability
M = F(1, 60)    # K(a,b), a != b


# ----------------------------------------------------------------- [B] logs
def ln_lower(r):
    """Three-term atanh lower bound on ln r, exact rational."""
    r = F(r)
    if r >= 1:
        t = (r - 1) / (r + 1)
        return 2 * (t + t ** 3 / 3 + t ** 5 / 5)
    t = (1 - r) / (1 + r)
    return -2 * (t + t ** 3 / 3 + t ** 5 / 5)


def kl_lower(a, b):
    """Exact rational lower bound of D(a||b)."""
    a = F(a)
    b = F(b)
    return a * ln_lower(a / b) + (1 - a) * ln_lower((1 - a) / (1 - b))


def pow2_floor_10x_over_7(x):
    """2^floor(10x/7); a lower bound of exp(x) since ln 2 <= 7/10."""
    x = F(x)
    e = (10 * x) // 7
    return 2 ** int(e)


# ---------------------------------------------------------------- [A] consts
def anchor_mean_per_distance(m):
    """A_m: mean contribution of the 16 anchor windows per distance (m c's)."""
    if m == 1:
        return Q ** 15 * M + 15 * Q ** 14 * M ** 2
    if m == 2:
        return 2 * Q ** 15 * M + 14 * Q ** 14 * M ** 2
    return m * Q ** (17 - m) * M ** (m - 1) + (16 - m) * Q ** (16 - m) * M ** m


def c_free_surplus(m):
    """Exact sum over all c-free 16-mers e of prod_i K(e_i, w_i), m c's in w."""
    total = F(0)
    for d in range(m, 17):
        total += comb(16 - m, d - m) * 3 ** d * Q ** (16 - d) * M ** d
    return total


def p0_value():
    """p0 = A_1 + (1/20)^1, the sharpened non-anchor mean."""
    return anchor_mean_per_distance(1) + P


def old_overcount():
    """The old 16-window-at-every-distance Hamming-1 sum."""
    total = F(0)
    for d in range(1, 17):
        total += 16 * Q ** (16 - d) * M ** d
        total += comb(15, d - 1) * 3 ** d * Q ** (16 - d) * M ** d
    return total


# --------------------------------------------------------------- [B] p_loc
def located_ie(L):
    """P(some anchor window of the read is uncorrupted), inclusion-exclusion.

    For a set J of window offsets, let span(J)=max(J)-min(J).  The union of
    positions covered by the windows in J is one cyclic arc of length
    16+span(J); when this exceeds L the arc wraps and covers all of L.
    So P(all windows in J clean) = Q^min(L, 16+span(J)).
    """
    total = F(0)
    for mask in range(1, 1 << 16):
        js = [j for j in range(16) if (mask >> j) & 1]
        span = js[-1] - js[0]
        size = min(L, 16 + span)
        sign = 1 if len(js) % 2 == 1 else -1
        total += sign * Q ** size
    return total


def located_closed_form():
    """Closed form for L >= 31: Q * sum_{a+b>=17} Pr[a]Pr[b] = Q^16 * (1+15P).

    Derivation: Pr[a=d]=Q^(d-1)P for d=1..15, Pr[a=16]=Q^15; same for b.
    P(a+b<=16) = sum_{a=1}^{15} Q^(a-1)P * (1-Q^(16-a)) = 1 - Q^15(1+15P),
    so P(a+b>=17) = Q^15(1+15P), and p_loc = Q * Q^15(1+15P) = Q^16(1+15P).
    """
    return Q ** 16 * (F(1) + 15 * P)


# ---------------------------------------------------------------- [C] KL
def kl_values():
    d_true = kl_lower(F(1, 4), F(43, 100))
    d_non = kl_lower(F(1, 4), p0_value())
    d_half = F(1, 2) * ln_lower(F(4, 3))
    p16 = Q ** 16 + 15 * Q ** 14 / 3600
    d16 = kl_lower(F(1, 2), p16)
    return d_true, d_non, d_half, p16, d16


# --------------------------------------------------------------- [D] concs
def conc_powers(L, u):
    """Return 2^(floor(10*x/7)) for each exponent x at (L,u), n=4L(u+2).

    Since exp(x) >= 2^(10x/7) (because ln 2 <= 7/10), these are lower bounds
    on exp(x), used to check exp(-x) <= 2^(-target) as 2^(10x/7) >= 2^target.
    """
    n = 4 * L * (u + 2)
    return {
        "n": n,
        "mult": pow2_floor_10x_over_7(F(n, L) * F(98, 365)),
        "true": pow2_floor_10x_over_7(F(7, 100) * n),
        "non": pow2_floor_10x_over_7(F(9, 50) * n),
        "loc": pow2_floor_10x_over_7(F(n, 7)),
        "cons": pow2_floor_10x_over_7(F(81, 100) * L * (u + 2)),
    }


def boundary_ok(L, u):
    """Check all four concentration inequalities at (L,u).

    multiplicity: 8 exp(-x) <= 2^-(u+1)  <==>  2^(10x/7) >= 8 * 2^(u+1) = 2^(u+4)
    true anchors: 16 exp(-x) <= 2^-(u+3)    <==>  2^(10x/7) >= 16 * 2^(u+3) = 2^(u+7)
    non-anchor:   nL exp(-x) <= 2^-(u+3)    <==>  2^(10x/7) >= nL * 2^(u+3)
    located:      exp(-x) <= 2^-(u+3)       <==>  2^(10x/7) >= 2^(u+3)
    consensus:    L exp(-x) <= 2^-(u+3)     <==>  2^(10x/7) >= L * 2^(u+3)
    """
    r = conc_powers(L, u)
    n = r["n"]
    ok_mult = r["mult"] >= 2 ** (u + 4)
    ok_true = r["true"] >= 2 ** (u + 7)
    ok_non = r["non"] >= n * L * 2 ** (u + 3)
    ok_loc = r["loc"] >= 2 ** (u + 3)
    ok_cons = r["cons"] >= L * 2 ** (u + 3)
    return ok_mult, ok_true, ok_non, ok_loc, ok_cons


def monotone_du(L, u0):
    """df/du > 0 for each inequality's f(L,u), for u >= u0 (L=17 fixed)."""
    # mult: f = (392/365)(u+2) - (7/10)(u+4); df/du = 392/365 - 7/10
    # true: f = (7/25)L(u+2) - (7/10)(u+7); df/du = (7/25)L - 7/10
    # non:  f = (18/25)L(u+2) - (7/10)(u+3) - ln(4L^2(u+2));
    #       df/du = (18/25)L - 7/10 - 1/(u+2)  (increases with u)
    # loc:  f = (4/7)L(u+2) - (7/10)(u+3); df/du = (4/7)L - 7/10
    # cons: f = (81/100)L(u+2) - (7/10)(u+3) - ln L; df/du = (81/100)L - 7/10
    return (F(392, 365) - F(7, 10) > 0 and
            F(7, 25) * L - F(7, 10) > 0 and
            F(18, 25) * L - F(7, 10) - F(1, u0 + 2) > 0 and
            F(4, 7) * L - F(7, 10) > 0 and
            F(81, 100) * L - F(7, 10) > 0)


def monotone_dL(u, L0):
    """df/dL > 0 for each inequality's f(L,u), for L >= L0 (u fixed)."""
    # true: df/dL = (7/25)(u+2) > 0
    # non:  df/dL = (18/25)(u+2) - 2/L   (increases with L)
    # loc:  df/dL = (4/7)(u+2) > 0
    # cons: df/dL = (81/100)(u+2) - 1/L  (increases with L)
    return (F(7, 25) * (u + 2) > 0 and
            F(18, 25) * (u + 2) - F(2, L0) > 0 and
            F(4, 7) * (u + 2) > 0 and
            F(81, 100) * (u + 2) - F(1, L0) > 0)


# ----------------------------------------------------------------- [E] sum
def error_sum_ok(u):
    return (F(1, 2) ** (u + 1) + F(1, 2) ** (u + 2) +
            F(1, 2) ** (u + 3) + F(1, 2) ** (u + 3)) == F(1, 2) ** u


# ----------------------------------------------------------------- [F] N*
def ln2_ge_1_3():
    """ln 2 >= 1/3, exact: the atanh lower bound on ln 2 is >= 1/3."""
    return ln_lower(F(2)) >= F(1, 3)


def nstar_comp_ok(u, L):
    """4(u+2) <= 6(u+ln L).  Uses ln L >= ln 2 >= 1/3 for L >= 2."""
    if u >= 4:
        return 4 * (u + 2) <= 6 * u
    # u == 3: need 20 <= 18 + 6 ln L, i.e. ln L >= 1/3; true since L >= 2.
    return ln2_ge_1_3()


# ----------------------------------------------------------------- [G] L=16
def p16_value():
    return Q ** 16 + 15 * Q ** 14 / 3600


def main():
    # ================================================================ [A]
    print("== [A] exact constants (independent recomputation) ==")
    check(Q == F(19, 20) and P == F(1, 20) and M == F(1, 60),
          "[A] channel q=19/20, p=1/20, m=1/60")
    check(Q ** 16 > F(43, 100), "[A] q^16 > 43/100 (true anchor mean)")
    for m in range(1, 5):
        check(c_free_surplus(m) == P ** m,
              f"[A] c-free surplus = (1/20)^{m} exactly")
    p0 = p0_value()
    check(p0 == F(4895006685782884121, 81920000000000000000),
          "[A] p0 = 4895006685782884121/81920000000000000000")
    check(anchor_mean_per_distance(1) == F(799006685782884121, 81920000000000000000),
          "[A] A_1 = 799006685782884121/81920000000000000000")
    check(p0 == anchor_mean_per_distance(1) + P, "[A] p0 = A_1 + 1/20")
    check(p0 < F(1, 16), "[A] p0 < 1/16 (sharpened non-anchor mean)")
    check(p0 < F(1, 4), "[A] p0 < 1/4")
    check(anchor_mean_per_distance(2) + P ** 2 < p0, "[A] m=2 value below m=1")
    check(F(60 * 3 + 16, 60 ** 3) + F(1, 8000) < p0, "[A] m>=3 tail below p0")
    check(all(anchor_mean_per_distance(m) <= F(60 * m + 16, 60 ** m)
              for m in range(3, 10)),
          "[A] A_m <= (60m+16)/60^m for m=3..9")
    old = old_overcount()
    check(old == F(154941066006598241418377, 881596846080000000000000),
          "[A] old Hamming-1 overcount = 1549410.../881596...000000")
    check(old > p0, "[A] sharpened mean strictly smaller than old overcount")

    # ================================================================ [B]
    print("== [B] located probability p_loc (independent recomputation) ==")
    ploc_closed = located_closed_form()
    print("    closed form p_loc =", ploc_closed)
    check(ploc_closed == Q ** 16 * F(7, 4), "[B] p_loc = q^16 * 7/4 (algebraic closed form)")
    check(ploc_closed == F(2019089894973348173767, 2621440000000000000000),
          "[B] p_loc = 2019089894973348173767/2621440000000000000000")
    check(ploc_closed >= F(3, 4), "[B] p_loc >= 3/4")

    # Inclusion-exclusion for L=17..40; all must equal the closed form.
    for L in range(17, 41):
        v = located_ie(L)
        check(v == ploc_closed, f"[B] inclusion-exclusion p_loc({L}) = closed form")
        check(v >= F(3, 4), f"[B] p_loc({L}) >= 3/4")

    # L >= 31: the nearest-corruption a+b formula equals inclusion-exclusion.
    dist = {d: Q ** (d - 1) * P for d in range(1, 16)}
    dist[16] = Q ** 15
    ab = sum(dist[a] * dist[b] for a in dist for b in dist if a + b >= 17)
    check(Q * ab == ploc_closed, "[B] a+b nearest-corruption sum equals p_loc (L>=31)")

    # L = 16 values.
    check(located_ie(16) == Q ** 16, "[B] L=16: located_ie(16) = q^16")
    check(located_ie(16) < F(1, 2), "[B] L=16: q^16 < 1/2")
    p16 = p16_value()
    check(p16 == Q ** 16 + 15 * Q ** 14 / 3600, "[B] p16 = q^16 + 15 q^14/3600")
    check(p16 == F(13583113658309030057, 30720000000000000000),
          "[B] p16 = 13583113658309030057/30720000000000000000")
    check(p16 < F(1, 2), "[B] p16 < 1/2")
    check(p16 > located_ie(16), "[B] p16 > q^16 (more reads located than all-clean)")

    # ================================================================ [C]
    print("== [C] KL divergence lower bounds ==")
    d_true, d_non, d_half, p16v, d16 = kl_values()
    check(d_true >= F(7, 100), "[C] D(1/4||43/100) >= 7/100")
    check(d_non >= F(9, 50), "[C] D(1/4||p0) >= 9/50")
    check(d_half >= F(1, 7), "[C] D(1/2||3/4) >= 1/7")
    check(ln_lower(F(4, 3)) >= F(2, 7), "[C] ln(4/3) >= 2/7")
    check(d16 >= F(1, 150), "[C] D(1/2||p16) >= 1/150")

    # ================================================================ [D]
    print("== [D] concentration inequalities at boundary and across (L,u) ==")
    L0, u0 = 17, 3
    n0 = 4 * L0 * (u0 + 2)
    print("    boundary: L =", L0, ", u =", u0, ", n = 4L(u+2) =", n0)
    ok_mult, ok_true, ok_non, ok_loc, ok_cons = boundary_ok(L0, u0)
    check(ok_mult, "[D] multiplicity at L=17,u=3")
    check(ok_true, "[D] true anchors at L=17,u=3")
    check(ok_non, "[D] non-anchor union at L=17,u=3")
    check(ok_loc, "[D] located tail at L=17,u=3")
    check(ok_cons, "[D] consensus at L=17,u=3")

    # Check at a spread of (L,u) points to confirm monotonicity empirically.
    for (L, u) in [(17, 3), (17, 4), (18, 3), (31, 3), (40, 3), (100, 3),
                   (400, 3), (1000, 3), (1000, 10), (43046737, 3)]:
        o = boundary_ok(L, u)
        check(all(o), f"[D] all four concentrations hold at L={L}, u={u}")

    # Exact monotonicity: each f(L,u) is increasing in L and u for L>=17, u>=3.
    check(monotone_du(17, 3), "[D] df/du > 0 at L=17,u=3 (and each derivative is nondecreasing in u)")
    check(monotone_dL(3, 17), "[D] df/dL > 0 at u=3,L=17 (and each derivative is nondecreasing in L)")
    check(monotone_dL(10, 17), "[D] df/dL > 0 at u=10,L=17")

    # Anchor-union closure at n/4 for every L >= 17: the binding inequality is
    # (18/25)L(u+2) >= (7/10)(u+3) + ln(4L^2(u+2)), checked at boundary and
    # monotone in both L and u.
    check(F(18, 25) * L0 - F(7, 10) - F(1, u0 + 2) > 0,
          "[D] non-anchor df/du > 0 at L=17,u=3")
    check(F(18, 25) * (u0 + 2) - F(2, L0) > 0,
          "[D] non-anchor df/dL > 0 at u=3,L=17")
    check(boundary_ok(17, 3)[2], "[D] non-anchor union closes at boundary L=17,u=3")

    # Budget: 2^-(u+1)+2^-(u+2)+2^-(u+3)+2^-(u+3) = 2^-u
    for u in range(3, 12):
        check(error_sum_ok(u), f"[D] failure budget equals 2^-u at u={u}")

    # ================================================================ [E]
    print("== [E] four-term error sum ==")
    for u in range(3, 12):
        check(error_sum_ok(u), f"[E] 2^-(u+1)+2^-(u+2)+2^-(u+3)+2^-(u+3) = 2^-u at u={u}")

    # ================================================================ [F]
    print("== [F] N_q <= 6*10^8 N* comparison ==")
    check(ln2_ge_1_3(), "[F] ln 2 >= 1/3 (exact atanh lower bound)")
    for u in range(3, 60):
        check(nstar_comp_ok(u, 2), f"[F] 4(u+2) <= 6(u+ln L) at u={u}, L=2")
    for L in [2, 3, 17, 31, 400, 1000]:
        check(nstar_comp_ok(3, L), f"[F] 4(5) <= 6(3+ln L) at L={L}, u=3")
    for u in range(4, 60):
        check(4 * (u + 2) <= 6 * u, f"[F] 4(u+2) <= 6u at u={u}")

    # ================================================================ [G]
    print("== [G] L=16 refutation ==")
    check(p16 < F(1, 2), "[G] p16 < 1/2 (located probability below half at L=16)")
    check(d16 >= F(1, 150), "[G] D(1/2||p16) >= 1/150")
    # n >= 105u => n/150 >= (7/10)u >= u ln 2 (since ln 2 <= 7/10)
    check(F(320, 150) >= F(21, 10), "[G] 320/150 >= 2.1 = 3 * 7/10 >= 3 ln 2 (u=3)")
    check(F(420, 150) >= F(28, 10), "[G] 420/150 >= 2.8 = 4 * 7/10 >= 4 ln 2 (u=4)")
    # n >= 105u and n >= N_q = 64(u+2) is nonempty for u >= 4: 105u >= 64(u+2) <=> 41u >= 128
    check(105 * 4 >= 64 * (4 + 2), "[G] n>=105u and n>=N_q nonempty for u>=4")

    print()
    print("all checks passed (%d recorded checks)" % len(CHECKS))


if __name__ == "__main__":
    main()
