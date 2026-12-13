#!/usr/bin/env python3
"""Finite verifier for x10-r1-argmax-506.md (#506 milestone 2, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every check
is exhaustive over the listed finite instances or an exact rational
inequality; labelled evidence for the listed instances only.  The
all-parameter statements are proved in the note.
"""
from fractions import Fraction

N = 0


def ok(cond, label):
    global N
    N += 1
    assert cond, f"FAIL: {label}"
    print(f"[ok] {label}")


def main():
    y0 = Fraction(1, 60)
    x0 = Fraction(19, 20)
    d0 = x0 - y0
    # [A] channel constants and gap arithmetic (note Sections 2-3)
    ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
    ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
    ok(y0 * d0 ** 2 == Fraction(49, 3375), "[A] y0*d0^2 = 49/3375")
    ok(Fraction(2744, 3375) >= Fraction(4, 5), "[A] d0^3 >= 4/5")
    # pairsum <= 6 (Lemma P): with b_{J*} >= b_min >= b_max - 1,
    # gap_max <= (2744 + 49*6)/(3375 (b_max-1)) < 1/b_max for b_max >= 60.
    ok(Fraction(2744 + 49 * 6, 3375 * 59) < Fraction(1, 60),
       "[A] gap_max <= 3038/(3375 (b_max-1)) < 1/b_max at b_max = 60")
    # Using only b_min >= b_max/2 on both terms gives 6076/3375 > 1, so the
    # sharper equal-partition fact is needed.
    ok(Fraction((2744 + 49 * 6) * 2, 3375) == Fraction(6076, 3375)
       and Fraction(6076, 3375) > 1,
       "[A] the b_max/2 route alone gives 6076/3375 > 1")
    # Bernoulli variances at p in {1/60, 19/20}
    v_lo = y0 * (1 - y0)   # 59/3600
    v_hi = x0 * (1 - x0)   # 19/400
    ok(v_lo == Fraction(59, 3600), "[A] v(1/60) = 59/3600")
    ok(v_hi == Fraction(19, 400) and v_lo < v_hi, "[A] v(19/20) = 19/400 > v(1/60)")
    ok(v_lo ** 3 == Fraction(205379, 46656000000), "[A] (59/3600)^3")

    # [B] certified bracket 69/100 < ln 2 < 7/10 by atanh(1/3) series:
    # ln 2 = 2 * sum_{j>=0} (1/(2j+1)) (1/3)^(2j+1); tail ratio <= 1/9.
    m = 12
    part = sum(Fraction(2, 2 * j + 1) * Fraction(1, 3) ** (2 * j + 1)
               for j in range(m))
    first_tail = Fraction(2, 2 * m + 1) * Fraction(1, 3) ** (2 * m + 1)
    tail_hi = first_tail * Fraction(9, 8)  # geometric with ratio 1/9
    ok(part > Fraction(69, 100), "[B] ln2 partial sum > 69/100")
    ok(part + tail_hi < Fraction(7, 10), "[B] ln2 < partial + tail < 7/10")
    ok(Fraction(32 * 7, 5) >= 44 and Fraction(32 * 7, 5) <= 45,
       "[B] 32*ln4 bound: 224/5 in (44,45]")

    # [C] variance lower-bound constant c1 (note Lemma VL)
    c1 = Fraction(19, 10) * v_lo ** 3
    ok(2 - Fraction(6, 60) == Fraction(19, 10), "[C] 2-6/60 = 19/10")
    ok(c1 == Fraction(3902201, 466560000000), "[C] c1 = 3902201/466560000000")
    ok(Fraction(1, 524288) < c1, "[C] c1 > 1/524288 (improves imported constant)")

    # [D] variance upper-bound contributions at b_min = 45 (note Lemma VU);
    # total Var(D_r) <= (L/b_max) * S, S <= 4 =: c2.
    deg3 = 32 * v_hi ** 3
    deg2na = 16 * Fraction(38, 5) ** 2 * v_hi ** 2
    coeff_anchor = Fraction(15, 2)          # 6*d0 + 2*(19/20) = 15/2
    deg2a = coeff_anchor ** 2 * v_hi ** 2 * 2 / 45
    role12 = 2 * Fraction(133, 25)          # 2*(19/20)*6*d0 = 2*133/25 per unit 1/b_min
    role3 = 2 * Fraction(1083, 200)         # 2*6*(361/400)
    coeff_deg1 = role12 + role3             # <= 22
    ok(6 * d0 + 2 * Fraction(19, 20) == coeff_anchor,
       "[D] anchor-pair coefficient bound 15/2")
    ok(8 * Fraction(19, 20) == Fraction(38, 5),
       "[D] non-anchor pair coefficient bound 38/5")
    ok(coeff_deg1 == Fraction(2147, 100) and coeff_deg1 <= 22,
       "[D] degree-1 coefficient bound 2147/100 <= 22")
    deg1 = coeff_deg1 ** 2 * v_hi * 2 / 45  # (b_max/b_min^2) <= 2/b_min factor included via /45*(b ratio<=2): see note
    # deg1 contribution factor: (22^2)*(19/400)*2/45 with 22 in place of 2147/100:
    deg1b = Fraction(22) ** 2 * v_hi * 2 / 45
    total = deg3 + deg2na + deg2a + deg1b
    ok(deg3 == Fraction(219488, 64000000), "[D] deg3 contribution")
    ok(total <= 4, f"[D] total upper-bound sum {total} <= 4 = c2 at b_min=45")
    ok(deg3 + deg2na + deg2a + deg1 <= 4, "[D] total with exact deg1 coeff <= 4")

    # [E] finite instances: distance set, pairsum <= 6, mirrors in R1 (L=10000)
    L = 10000
    c0 = L - 3009
    Dset = sorted({9, 3000, 3009, L - 3009, L - 3000, L - 9})
    ok(Dset == [9, 3000, 3009, L - 3009, L - 3000, L - 9] and len(Dset) == 6,
       "[E] directed C-distance set has 6 distinct values at L=10000")
    ok(3000 + 9 == 3009 and (L - 3009) + 9 == L - 3000,
       "[E] distance clusters {3000,3009} and {L-3009,L-3000} span 9")
    # Exhaustive: every interval of length b in A9 (consecutive lags) at
    # L=10000, b = ceil(log2 L) = 14, meets Dset in <= 3 points (and the
    # shifted copy likewise), so pairsum <= 6 (here <= 4).
    s = L.bit_length()  # ceil(log2 L) for non-power-of-two: 14
    ok(2 ** (s - 1) < L <= 2 ** s, "[E] ceil(log2 10000) = 14")
    A9 = [a for a in range(1, L) if a != L - 9]
    worst1 = worst2 = 0
    Dset_s = set(Dset)
    for start in range(0, len(A9) - s + 1, 1):
        J = A9[start:start + s]
        worst1 = max(worst1, sum(1 for a in J if a in Dset_s))
        worst2 = max(worst2, sum(1 for a in J if (9 + a) % L in Dset_s))
    ok(worst1 <= 3 and worst2 <= 3 and worst1 + worst2 <= 6,
       f"[E] exhaustive intervals at L=10000: pairsum <= {worst1 + worst2} <= 6")
    # R1 gaps for mirrors
    ok(9 <= 2000 < 3000 < L - 2000 and 2000 < c0 < L - 2000,
       "[E] mirror gaps in (B0, L-B0) at L=10000")
    # primitivity spot check: no nontrivial shift preserves either C-set
    for Cset in ({0, 9, 3009}, {0, 9, L - 3000}):
        pres = any({(x + t) % L for x in Cset} == Cset for t in range(1, L))
        ok(not pres, f"[E] C-set {sorted(Cset)} has no nontrivial stabiliser at L=10000")
        ok(sum(1 for c in Cset if (c + 9) % L in Cset) == 1,
           f"[E] C-set {sorted(Cset)}: N_pair(9) = 1 (the common pair term)")

    # [F] ratio / concentration / CCK algebra at labelled instances
    # (C_s = 1; c_S = 1 for (L4), c_S = 1/4 for (L5); the note carries
    # c_S, C_CCK symbolically).
    # B1 coefficient: 4096/(3 c1^2) with c2=4, at c_S = 1.
    B1coeff = Fraction(4096, 3) / c1 ** 2
    ok(Fraction(10) ** 13 < B1coeff < Fraction(3) * 10 ** 13,
       "[F] instance c_S=1: 4096/(3 c1^2) in (10^13, 3*10^13)")
    # at c_S = 1/4 the same threshold carries a factor 16.
    ok(Fraction(3) * 10 ** 14 < 16 * B1coeff < Fraction(33, 10) * 10 ** 14,
       "[F] instance c_S=1/4: 16*4096/(3 c1^2) in (3*10^14, 3.3*10^14)")
    ok(not (Fraction(10) ** 13 < 16 * B1coeff < Fraction(3) * 10 ** 13),
       "[F] the c_S=1/4 (L4) value is not the c_S=1 value (factor 16)")
    # general-corollary coefficient: 8192/(3 c1^2) (c2=4 folded in: 2048*c2/3)
    Gcoeff = Fraction(8192, 3) / c1 ** 2
    ok(Fraction(2) * 10 ** 13 < Gcoeff < Fraction(6) * 10 ** 13,
       "[F] instance c_S=1: 8192/(3 c1^2) in (2*10^13, 6*10^13)")
    # concentration: lnL >= 360/(c_S^2 c1); at c_S=1/4: 5760/c1
    conc = Fraction(360 * 16, 1) / c1
    ok(Fraction(6) * 10 ** 8 < conc < Fraction(7) * 10 ** 8,
       "[F] instance c_S=1/4: 5760/c1 in (6*10^8, 7*10^8)")
    # CCK: 14^(7/2) <= 10976 (sqrt14 < 4); (10976*20000)^(1/3) <= 604
    ok(14 ** 3 * 4 == 10976, "[F] 14^3 * 4 = 10976 >= 14^(7/2)")
    ok(604 ** 3 >= 10976 * 20000, "[F] 604^3 >= 10976*20000")
    ok(16 * 604 == 9664,
       "[F] 16*604 = 9664 (the superseded (L6) constant; R-T3 replaces it)")
    # final probabilities
    ok(Fraction(3, 4) - Fraction(1, 16) == Fraction(11, 16)
       and Fraction(5, 16) < Fraction(7, 8), "[F] 11/16 failure, 5/16 < 7/8 success cap")

    # [G] partition / Q-size finite instances (labelled instances only)
    for (Lv, sv) in ((10 ** 8, 27), (10 ** 12, 40)):
        ok(2 ** (sv - 1) < Lv <= 2 ** sv, f"[G] ceil(log2 {Lv}) = {sv}")
        Mv = -(-(Lv - 2) // sv)
        ok((Mv - 13) ** 2 >= Lv,
           f"[G] at L={Lv}: (M-13)^2 >= L, i.e. Q >= sqrt(L)")
    ok(Fraction(1400, 69) <= 21, "[G] 1400/69 <= 21")
    ok(2 ** 27 >= 84, "[G] 2^27 >= 84 (s <= sqrt(L)/3 step at L>=2^64)")

    print(f"OK: all x10-r1-argmax checks passed ({N} checks)")


if __name__ == "__main__":
    main()
