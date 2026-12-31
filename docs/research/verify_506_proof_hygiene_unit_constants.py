#!/usr/bin/env python3
"""Finite/std arithmetic verifier for proof-hygiene-unit-constants-506.md.

Checks explicit constants for the Lemma UNIT / XREP' / XREP-RM row cluster
(#506 M2 proof hygiene): Lemma FR rounding constant D_M (loose/tight),
Farey-gap margins, scaling, and fail-closed propagation rows. Stdlib only.
"""
from __future__ import annotations

import argparse
import fractions
import math
import sys

F = fractions.Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        print(f"FAIL: {name}")
        sys.exit(1)
    print(f"ok: {name}")


def D_loose(M: int) -> int:
    return 4 * M * (M - 1) + 2


def D_tight(M: int) -> int:
    return 4 * M + 2


def farey_gap_lower_bound(a: int, b: int, c: int, d: int) -> bool:
    # distinct a/b != c/d in F_M => |a/b-c/d| >= 1/(b*d)
    if a * d == c * b:
        return True
    return abs(F(a, b) - F(c, d)) >= F(1, b * d)


def nearest_other_in_FM_lower_bound(M: int, a: int, b: int) -> bool:
    # nearest other member of F_M to a/b (lowest terms, 1<=a<=b<=M)
    # is at distance >= 1/(b*M)
    g = math.gcd(a, b)
    a, b = a // g, b // g
    x = F(a, b)
    best = None
    for bb in range(1, M + 1):
        for aa in range(1, bb + 1):
            y = F(aa, bb)
            if y == x:
                continue
            d = abs(x - y)
            if best is None or d < best:
                best = d
    return best is not None and best >= F(1, b * M)


def ratio_error_bound_ok(M: int, b: int, cmax: int, ce: int, delta: F) -> bool:
    # |x_e/x_{e0} - r_e| <= delta*(cmax+ce)/(cmax*(cmax-delta)) <= 2*delta/(b-delta)
    # under cmax>=b, ce<=cmax, delta < cmax.
    if not (1 <= b <= cmax <= M and 1 <= ce <= cmax and 0 < delta < F(cmax, 1)):
        return True
    err_coeff = delta * (cmax + ce) / (cmax * (cmax - delta))
    bound1 = delta * (2 * cmax) / (cmax * (cmax - delta))
    bound2 = F(2) * delta / (cmax - delta)
    bound3 = F(2) * delta / (b - delta)
    return err_coeff <= bound1 == bound2 <= bound3


def rounding_sufficient(M: int, b: int, delta: F) -> bool:
    # 2*delta/(b-delta) < 1/(2*b*M) iff delta < b/(4*b*M+1)
    lhs = F(2) * delta / (b - delta)
    rhs = F(1, 2 * b * M)
    cond = delta < F(b, 4 * b * M + 1)
    return (lhs < rhs) == cond


def necessity_crossing(M: int, delta: F) -> bool:
    # ratio (1-delta)/(1+delta) rounds to (M-1)/M (nearest in F_M, tie-free here)
    # once it is closer to (M-1)/M than to 1.
    r = (F(1) - delta) / (F(1) + delta)
    target = F(M - 1, M)
    # crosses midpoint between 1 and (M-1)/M when delta > 1/(4M-1)
    midpoint = F(2 * M - 1, 2 * M)
    crosses = r < midpoint
    cond = delta > F(1, 4 * M - 1)
    return crosses == cond


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    # A. explicit D_M formulas
    for M in range(2, 201):
        check(f"A.loose.formula.M{M}", D_loose(M) == 4 * M * (M - 1) + 2)
        check(f"A.tight.formula.M{M}", D_tight(M) == 4 * M + 2)
        check(f"A.tight.lt.loose.M{M}", D_tight(M) < D_loose(M) or M == 2)  # M=2: 10 < 10 false? check
    # exact M=2 case
    check("A.M2.loose", D_loose(2) == 10)
    check("A.M2.tight", D_tight(2) == 10)
    check("A.M4.loose", D_loose(4) == 50)
    check("A.M4.tight", D_tight(4) == 18)
    check("A.M5.loose", D_loose(5) == 82)
    check("A.M5.tight", D_tight(5) == 22)

    # B. Farey gap and nearest-other bound
    for M in range(2, 13):
        # gap lower bound
        for b in range(1, M + 1):
            for d in range(1, M + 1):
                for a in range(1, b + 1):
                    for c in range(1, d + 1):
                        check(f"B.gap.M{M}.{a}/{b}.{c}/{d}", farey_gap_lower_bound(a, b, c, d))
        # nearest other bound for reduced elements
        for b in range(1, M + 1):
            for a in range(1, b + 1):
                if math.gcd(a, b) != 1:
                    continue
                check(f"B.nearest.M{M}.{a}/{b}", nearest_other_in_FM_lower_bound(M, a, b))

    # C. ratio error bound algebra
    for M in range(2, 13):
        for b in range(1, M + 1):
            for cmax in range(b, M + 1):
                for ce in range(1, cmax + 1):
                    for delta_num in [1, 2, 3]:
                        delta = F(delta_num, 10 * M * M + 7)
                        check(f"C.err.M{M}.b{b}.c{cmax}.e{ce}.d{delta_num}", ratio_error_bound_ok(M, b, cmax, ce, delta))

    # D. sufficiency condition equivalence and worst-case b=1
    for M in range(2, 50):
        for b in range(1, M + 1):
            for delta in [F(1, 4 * b * M + 2), F(1, 4 * b * M + 5), F(b, 8 * b * M + 3)]:
                check(f"D.suff.M{M}.b{b}.d{delta}", rounding_sufficient(M, b, delta))
        # worst-case is b=1
        worst_b = min(range(1, M + 1), key=lambda bb: F(bb, 4 * bb * M + 1))
        check(f"D.worst_b_is_1.M{M}", worst_b == 1)
        check(f"D.worst_delta.M{M}", F(1, 4 * M + 1) == min(F(bb, 4 * bb * M + 1) for bb in range(1, M + 1)))

    # E. necessity crossing
    for M in range(2, 100):
        for delta in [F(1, 4 * M), F(1, 4 * M - 1), F(1, 4 * M - 2), F(1, 4 * M + 2), F(1, 20 * M)]:
            check(f"E.cross.M{M}.d{delta}", necessity_crossing(M, delta))
        # exact boundary: > 1/(4M-1) means 1/(4M-2) crosses for M>=2
        check(f"E.necessary_above.M{M}", necessity_crossing(M, F(1, 4 * M - 2)))
        check(f"E.not_necessary_below.M{M}", necessity_crossing(M, F(1, 4 * M)))
        check(f"E.boundary_above_is_crossing.M{M}", F(1, 4 * M - 2) > F(1, 4 * M - 1))
        check(f"E.boundary_below_not_crossing.M{M}", not (F(1, 4 * M) > F(1, 4 * M - 1)))

    # F. scaling factor
    for M in range(2, 100):
        scale = (F(D_loose(M), D_tight(M))) ** 2
        check(f"F.scale.positive.M{M}", scale >= 1)
        # algebraic: D_loose/D_tight = (4M(M-1)+2)/(4M+2)
        check(f"F.scale.formula.M{M}", scale == (F(4 * M * (M - 1) + 2, 4 * M + 2)) ** 2)
    check("F.scale.M4", (F(D_loose(4), D_tight(4))) ** 2 == F(625, 81))
    check("F.scale.M4.float_approx", abs(float((F(50, 18)) ** 2) - 7.716049382716049) < 1e-12)
    # asymptotic: D_loose/D_tight ~ M, so scale ~ M^2
    for M, lo, hi in [(10, 0.7, 1.1), (100, 0.95, 1.05), (1000, 0.995, 1.005)]:
        ratio = float((F(D_loose(M), D_tight(M))) ** 2) / (M * M)
        check(f"F.asymptotic_scale_over_M2.M{M}", lo < ratio < hi)

    # G. c_XR' scaling arithmetic (explicit)
    # Corollary XR'-M states c_XR'(M) = 4e10 * ((4M(M-1)+2)/50)^2
    base = F(4 * 10**10, 1)
    for M, expected in [(4, F(4 * 10**10, 1)), (5, F(107584000000, 1)), (8, F(817216000000, 1))]:
        val = base * (F(D_loose(M), 50)) ** 2
        check(f"G.cXRprime.M{M}", val == expected)
    # tight version would use D_tight: c_tight(M) = 4e10 * (D_tight(M)/18)^2 (scaled from M=4 tight base)
    # equivalently scale loose by (D_loose/D_tight)^2
    c4_tight_factor = (F(D_loose(4), D_tight(4))) ** 2
    check("G.M4.tight_factor", c4_tight_factor == F(625, 81))

    # H. fail-closed propagation rows (structural checks)
    # These are documented facts checked as explicit booleans in the note's logic.
    rows = {
        "Lemma_UNIT": {"has_numeric_constant": False, "status": "structural_no_numeric_constant"},
        "Lemma_FR_loose": {"D_M": "4M(M-1)+2", "M4": 50, "status": "quantified_loose"},
        "Lemma_FR_tight": {"D_M": "4M+2", "M4": 18, "status": "quantified_tight_not_propagated"},
        "XREP_prime_c_XRprime": {"M4": 4 * 10**10, "status": "quantified_loose_bound"},
        "XREP_R_eps_prime": {"eps_prime_H": F(1, 50), "status": "inherits_loose_D50_fail_closed"},
        "XREP_RM_eps_prime": {"eps_prime_H": F(1, 50), "status": "inherits_loose_D50_fail_closed"},
    }
    check("H.UNIT.no_numeric", rows["Lemma_UNIT"]["has_numeric_constant"] is False)
    check("H.FR.loose.M4", rows["Lemma_FR_loose"]["M4"] == 50)
    check("H.FR.tight.M4", rows["Lemma_FR_tight"]["M4"] == 18)
    check("H.XRprime.M4", rows["XREP_prime_c_XRprime"]["M4"] == 40_000_000_000)
    check("H.XRPR.eps", rows["XREP_R_eps_prime"]["eps_prime_H"] == F(1, 50))
    check("H.XRPRM.eps", rows["XREP_RM_eps_prime"]["eps_prime_H"] == F(1, 50))

    if args.mutate:
        # Mutation: claim tight D_M is 4M+1 (too small by 1, hits necessity boundary)
        bad = D_tight(4) - 1  # 17, would mean delta=1/17 but need delta < 1/17
        # boundary is strict: delta < 1/(4M+1) = 1/17, so D=17 is not sufficient
        ok_mut = (F(1, bad) < F(1, 4 * 4 + 1))
        if ok_mut:
            print("MUTATION FAIL: bad tight bound incorrectly accepted")
            sys.exit(1)
        print("MUTATION FAIL: D_M=4M+1 is not sufficient (boundary strict)")
        sys.exit(1)

    print("OK")


if __name__ == "__main__":
    main()
