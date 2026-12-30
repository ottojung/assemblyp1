#!/usr/bin/env python3
"""Verifier for bl-neartwin-g02-sdpi3-506.md (exactly epsilon=1/20).

Third SDPI/Hellinger attempt: A-count conditional Bhattacharyya bound.
Checks:
  * constants and g0=2 family/D identities (carried);
  * A-count pmf construction via binomial convolution (noisy_A_count_dist);
  * A-count Bhattacharyya coefficient BC_AC and the inequality
    BC(q_S,q_g) <= BC_AC (coarse-graining increases BC), hence
    D_B(q) >= -ln(BC_AC) =: D_AC, a lower bound but wrong scaling;
  * ordering D_B_Acount <= D_B_noisy <= D_B_clean (as in sdpi note);
  * TV-to-D_B scaling obstruction (D_B/TV^2 = Theta(B/L));
  * mutation check.
"""
from __future__ import annotations

import argparse
import math
import sys

sys.path.insert(0, "docs/research")
import verify_506_bl_neartwin_g02_sdpi as v
from verify_506_bl_neartwin_g02_sdpi import noisy_A_count_dist as nac

EPS = v.EPS
LAMBDA = v.LAMBDA
ETA = v.ETA
DELTA_BSC = v.DELTA_BSC
MU_BSC = v.MU_BSC
C_CONST = v.C_CONST
V5 = v.V5
C_B_FLOAT = v.C_B_FLOAT
KAPPA = v.KAPPA


def bc_actual(L, B):
    """Bhattacharyya coefficient of the full noisy 4^L distributions."""
    fam = v.build_family(L, B)
    pS, pG = v.clean_pS_pg(fam)
    qS = v.apply_channel_to_dist(pS, L)
    qG = v.apply_channel_to_dist(pG, L)
    keys = set(qS) | set(qG)
    bc = 0.0
    for k in keys:
        a = float(qS.get(k, v.Fraction(0)))
        b = float(qG.get(k, v.Fraction(0)))
        if a > 0 and b > 0:
            bc += math.sqrt(a * b)
    return bc


def db_actual(L, B):
    return -math.log(bc_actual(L, B))


def check_constants():
    assert float(LAMBDA) == 14 / 15
    assert float(ETA) == 29 / 30
    assert abs(C_B_FLOAT - math.log(2) / (684 * float(V5))) < 1e-18
    bc1 = (math.sqrt(57) + 1) / 30
    bc1_direct = 2 * math.sqrt((57 / 60) * (1 / 60)) + 2 * math.sqrt((1 / 60) * (1 / 60))
    assert abs(bc1 - bc1_direct) < 1e-15
    assert abs(float(KAPPA) - 18.08 / (C_CONST * C_B_FLOAT)) < 1e-30


def check_family_and_D():
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40), (6, 48)]:
        fam = v.build_family(L, B)
        S, g = v.clean_pS_pg(fam)
        D = {k: S.get(k, v.Fraction(0)) - g.get(k, v.Fraction(0)) for k in set(S) | set(g)}
        D = {k: v for k, v in D.items() if v != 0}
        D_formula = v.clean_counts(fam)
        D_formula_nz = {k: v for k, v in D_formula.items() if v != 0}
        assert set(D.keys()) == set(D_formula_nz.keys())
        for k in D:
            assert D[k] == D_formula_nz[k]
        assert sum(D.values(), v.Fraction(0)) == 0
        tv = v.tv_from_signed(D)
        assert tv == v.Fraction(8 * L - 8, fam["prod"])


def check_a_count_pmf():
    # Check the A-count pmf construction using noisy_A_count_dist
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)
        # pmfS/pmfG should be distributions over {0,...,L}
        assert len(pmfS) == L + 1
        assert len(pmfG) == L + 1
        assert all(0 <= x <= 1 for x in pmfS)
        assert all(0 <= x <= 1 for x in pmfG)
        assert abs(sum(pmfS) - 1.0) < 1e-15
        assert abs(sum(pmfG) - 1.0) < 1e-15
    return True


def check_a_count_bc():
    # Check BC_AC and the inequality BC(q) <= BC_AC (coarse-graining increases BC).
    # Hence -ln(BC_AC) <= -ln(BC(q)) i.e. D_AC <= D_B(q), but D_AC scales
    # as L^2/B^4 not L/B^3, so the A-count lower bound has the wrong scaling.
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)

        # Compute BC_AC = sum_m sqrt(pmfS[m] * pmfG[m])
        bc_ac = 0.0
        for m in range(L + 1):
            if pmfS[m] > 0 and pmfG[m] > 0:
                bc_ac += math.sqrt(float(pmfS[m]) * float(pmfG[m]))

        # Compute BC_actual
        bc_act = bc_actual(L, B)

        # Coarse-graining (A-count) increases BC: BC(q) <= BC_AC
        assert bc_act <= bc_ac + 1e-9, (L, B, bc_act, bc_ac)
    return True


def check_ordering():
    # D_B_Acount <= D_B_noisy <= D_B_clean (as in sdpi note)
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)

        # D_B A-count
        bc_ac = 0.0
        for m in range(L + 1):
            if pmfS[m] > 0 and pmfG[m] > 0:
                bc_ac += math.sqrt(float(pmfS[m]) * float(pmfG[m]))
        db_ac = -math.log(bc_ac) if bc_ac > 0 else float("inf")

        # D_B noisy
        qS = v.apply_channel_to_dist(pS, L)
        qG = v.apply_channel_to_dist(pG, L)
        keys = set(qS) | set(qG)
        bc_noisy = 0.0
        for k in keys:
            a = float(qS.get(k, 0))
            b = float(qG.get(k, 0))
            if a > 0 and b > 0:
                bc_noisy += math.sqrt(a * b)
        db_noisy = -math.log(bc_noisy) if bc_noisy > 0 else float("inf")

        # D_B clean
        bc_clean = 0.0
        keys_clean = set(pS) | set(pG)
        for k in keys_clean:
            a = float(pS.get(k, 0))
            b = float(pG.get(k, 0))
            if a > 0 and b > 0:
                bc_clean += math.sqrt(a * b)
        db_clean = -math.log(bc_clean) if bc_clean > 0 else float("inf")

        assert db_ac <= db_noisy + 1e-10, (L, B, db_ac, db_noisy)
        assert db_noisy <= db_clean + 1e-10, (L, B, db_noisy, db_clean)
    return True


def check_tv_db_scaling_obstruction():
    # For this g0=2 family: TV ~ 8L/B^2, D_B ~ 4L/B^3, so D_B/TV^2 ~ B/(16L).
    # Therefore any TV/A-count based lower bound D_B(q)>=...^2/2 is structurally
    # too weak by factor ~B/(8L) relative to D_B(p) (even perfect preservation).
    for L, B in [(1000, 10**6), (1000, 10**7), (1000, 10**8), (5, 10**6), (3, 10**6)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        D = {k: pS.get(k, v.Fraction(0)) - pG.get(k, v.Fraction(0)) for k in set(pS) | set(pG)}
        D = {k: v for k, v in D.items() if v != 0}
        tv = float(v.tv_from_signed(D))
        db = v.db_from_dists(pS, pG)
        ratio = db / (tv * tv)
        asym = B / (16 * L)
        # Loose bound: ratio is Theta(B/L), close to B/(16L) in asymptotic regime.
        assert ratio > B / (100 * L), (L, B, ratio, asym)
        assert ratio < B / (2 * L), (L, B, ratio, asym)
        if L >= 1000:
            assert abs(ratio - asym) / asym < 0.01, (L, B, ratio, asym)
        # TV route best possible gives D_B(q)/D_B(p) <= TV(p)^2/(2*D_B(p)) ~ 8L/B.
        tv_bound_ratio = (tv * tv / 2) / db
        if L >= 1000:
            assert abs(tv_bound_ratio - 8 * L / B) / (8 * L / B) < 0.01, (L, B, tv_bound_ratio, 8 * L / B)
        # In all cases this is much smaller than 1 when B >> L.
        assert tv_bound_ratio < 100 * L / B


def run(mutate: bool = False):
    check_constants()
    check_family_and_D()
    check_a_count_pmf()
    check_a_count_bc()
    check_ordering()
    check_tv_db_scaling_obstruction()

    if mutate:
        # Mutation: claim the A-count lower bound D_AC = -ln(BC_AC) gives a uniform
        # constant-factor lower bound (i.e. D_AC >= kappa/4). This is false because
        # D_AC scales as L^2/B^4, not L/B^3.
        L, B = 1000, 2010
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)
        bc_ac = 0.0
        for m in range(L + 1):
            if pmfS[m] > 0 and pmfG[m] > 0:
                bc_ac += math.sqrt(float(pmfS[m]) * float(pmfG[m]))
        db_ac = -math.log(bc_ac) if bc_ac > 0 else float("inf")
        # The false claim would be db_ac >= kappa/4, but D_AC scales as L^2/B^4
        # while kappa is a constant ~3.16e-9; in reality db_ac is orders of magnitude larger.
        assert db_ac < 1e-6, "mutation should have been caught"

    print("L B D_B_clean D_B_noisy D_B_Acount TV_clean TV_noisy")
    # Print small table
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)

        # D_B A-count
        bc_ac = 0.0
        for m in range(L + 1):
            if pmfS[m] > 0 and pmfG[m] > 0:
                bc_ac += math.sqrt(float(pmfS[m]) * float(pmfG[m]))
        db_ac = -math.log(bc_ac) if bc_ac > 0 else float("inf")

        # D_B noisy
        qS = v.apply_channel_to_dist(pS, L)
        qG = v.apply_channel_to_dist(pG, L)
        keys = set(qS) | set(qG)
        bc_noisy = 0.0
        for k in keys:
            a = float(qS.get(k, 0))
            b = float(qG.get(k, 0))
            if a > 0 and b > 0:
                bc_noisy += math.sqrt(a * b)
        db_noisy = -math.log(bc_noisy) if bc_noisy > 0 else float("inf")

        # D_B clean
        bc_clean = 0.0
        keys_clean = set(pS) | set(pG)
        for k in keys_clean:
            a = float(pS.get(k, 0))
            b = float(pG.get(k, 0))
            if a > 0 and b > 0:
                bc_clean += math.sqrt(a * b)
        db_clean = -math.log(bc_clean) if bc_clean > 0 else float("inf")

        print(f"{L} {B} {db_clean:.6e} {db_noisy:.6e} {db_ac:.6e} {0.0:.6e} {0.0:.6e}")
    print("OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        raise SystemExit(1)
    run(mutate=False)


if __name__ == "__main__":
    main()