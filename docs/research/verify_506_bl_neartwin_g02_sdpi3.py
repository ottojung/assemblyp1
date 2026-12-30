#!/usr/bin/env python3
"""Verifier for bl-neartwin-g02-sdpi3-506.md (exactly epsilon=1/20).

Third SDPI/Hellinger attempt: A-count conditional Bhattacharyya bound.
Checks:
  * constants and g0=2 family/D identities (carried);
  * A-count pmf construction via binomial convolution (noisy_A_count_dist),
    cross-checked against direct pushforward of the full noisy law;
  * A-count Bhattacharyya coefficient BC_AC and the inequality
    BC(q_S,q_g) <= BC_AC (data-processing: coarse-graining increases BC),
    hence D_B(q) >= -ln(BC_AC) =: D_AC (lower bound, wrong scaling);
  * TV_ac^2/2 lower bound on D_AC and observed vanishing of D_AC/D_B(clean)
    for fixed L (qualitative obstruction; no equality claim D_AC ~ 6.1952*L^2/B^4);
  * ordering D_B_Acount <= D_B_noisy <= D_B_clean;
  * small-L table with TV columns reproduced;
  * mutation check (fast DPI-direction flip).
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction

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
A = 0


def full_noisy_dists(L, B):
    fam = v.build_family(L, B)
    pS, pG = v.clean_pS_pg(fam)
    qS = v.apply_channel_to_dist(pS, L)
    qG = v.apply_channel_to_dist(pG, L)
    return fam, pS, pG, qS, qG


def bc_dist(qS, qG):
    keys = set(qS) | set(qG)
    bc = 0.0
    for k in keys:
        a = float(qS.get(k, 0))
        b = float(qG.get(k, 0))
        if a > 0 and b > 0:
            bc += math.sqrt(a * b)
    return bc


def tv_dist(qS, qG):
    keys = set(qS) | set(qG)
    return 0.5 * sum(abs(float(qS.get(k, 0)) - float(qG.get(k, 0))) for k in keys)


def db_from_bc(bc):
    return -math.log(bc) if bc > 0 else float("inf")


def acount_bc_from_pmf(pmfS, pmfG):
    bc = 0.0
    for a, b in zip(pmfS, pmfG):
        fa, fb = float(a), float(b)
        if fa > 0 and fb > 0:
            bc += math.sqrt(fa * fb)
    return bc


def acount_tv_from_pmf(pmfS, pmfG):
    return 0.5 * sum(abs(float(a) - float(b)) for a, b in zip(pmfS, pmfG))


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
    # Check the A-count pmf construction using noisy_A_count_dist and
    # cross-check it against direct pushforward of the full noisy law.
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)
        assert len(pmfS) == L + 1
        assert len(pmfG) == L + 1
        assert all(0 <= x <= 1 for x in pmfS)
        assert all(0 <= x <= 1 for x in pmfG)
        assert abs(sum(pmfS) - 1.0) < 1e-15
        assert abs(sum(pmfG) - 1.0) < 1e-15

        _, _, _, qS, qG = full_noisy_dists(L, B)
        directS = [0.0] * (L + 1)
        directG = [0.0] * (L + 1)
        for y, py in qS.items():
            directS[sum(1 for c in y if c == A)] += float(py)
        for y, py in qG.items():
            directG[sum(1 for c in y if c == A)] += float(py)
        for m in range(L + 1):
            assert abs(directS[m] - float(pmfS[m])) < 1e-12, (L, B, m)
            assert abs(directG[m] - float(pmfG[m])) < 1e-12, (L, B, m)
    return True


def check_a_count_bc_direction():
    # Coarse-graining (A-count) increases BC: BC(q) <= BC_AC.
    # Hence D_B(q) >= -ln(BC_AC) =: D_AC (lower bound, wrong scaling).
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        bc_act = bc_dist(qS, qG)
        pmfS, pmfG = nac(pS, pG, L)
        bc_ac = acount_bc_from_pmf(pmfS, pmfG)
        assert bc_act <= bc_ac + 1e-12, (L, B, bc_act, bc_ac)
        assert db_from_bc(bc_ac) <= db_from_bc(bc_act) + 1e-12, (L, B)
    return True


def check_tv_lower_bound_and_obstruction():
    # D_AC >= TV_ac^2/2 is a proved lower bound. The channel-note asymptotic
    # 6.1952*L^2/B^4 is the large-L asymptotic of that TV_ac^2/2 lower bound,
    # NOT an asymptotic equality for D_AC itself.
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        pmfS, pmfG = nac(pS, pG, L)
        db_ac = db_from_bc(acount_bc_from_pmf(pmfS, pmfG))
        tv_ac = acount_tv_from_pmf(pmfS, pmfG)
        assert db_ac >= tv_ac * tv_ac / 2 - 1e-12, (L, B, db_ac, tv_ac)

    # Qualitative obstruction (numerical, fixed L): D_AC/D_B(clean) vanishes in
    # the tested range, so A-count cannot provide a uniform constant-factor
    # lower bound on D_B(q) relative to clean D_B.
    for L in [3, 4, 5]:
        ratios = []
        for B in [24, 40, 80, 160, 320, 640, 1280, 2560, 5120]:
            if B // 2 - 5 < L:
                continue
            fam = v.build_family(L, B)
            pS, pG = v.clean_pS_pg(fam)
            pmfS, pmfG = nac(pS, pG, L)
            db_ac = db_from_bc(acount_bc_from_pmf(pmfS, pmfG))
            db_clean = v.db_from_dists(pS, pG)
            ratios.append(db_ac / db_clean)
        for i in range(1, len(ratios)):
            assert ratios[i] < ratios[i - 1] + 1e-9, (L, i, ratios)
        assert ratios[-1] < 0.10, (L, ratios[-1])
        assert ratios[-1] < ratios[0] * 0.20, (L, ratios[0], ratios[-1])


def check_ordering():
    # D_B_Acount <= D_B_noisy <= D_B_clean.
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        pmfS, pmfG = nac(pS, pG, L)
        db_ac = db_from_bc(acount_bc_from_pmf(pmfS, pmfG))
        db_noisy = v.db_from_dists(qS, qG)
        db_clean = v.db_from_dists(pS, pG)
        assert db_ac <= db_noisy + 1e-10, (L, B, db_ac, db_noisy)
        assert db_noisy <= db_clean + 1e-10, (L, B, db_noisy, db_clean)
    return True


def table_rows():
    rows = []
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        pmfS, pmfG = nac(pS, pG, L)
        db_ac = db_from_bc(acount_bc_from_pmf(pmfS, pmfG))
        db_noisy = v.db_from_dists(qS, qG)
        db_clean = v.db_from_dists(pS, pG)
        tv_clean = float(v.tv_from_signed({k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in set(pS) | set(pG)}))
        tv_noisy = tv_dist(qS, qG)
        rows.append((L, B, db_clean, db_noisy, db_ac, tv_clean, tv_noisy))
    return rows


def check_table():
    expected = [
        (3, 24, 1.700e-3, 1.388e-3, 1.232e-3, 4.040e-2, 3.769e-2),
        (4, 24, 2.843e-3, 2.438e-3, 2.152e-3, 6.061e-2, 5.587e-2),
        (4, 32, 8.141e-4, 6.740e-4, 5.655e-4, 3.077e-2, 2.837e-2),
        (5, 40, 4.848e-4, 4.076e-4, 3.322e-4, 2.477e-2, 2.306e-2),
    ]
    rows = table_rows()
    for (L, B, db_clean, db_noisy, db_ac, tv_clean, tv_noisy), exp in zip(rows, expected):
        eL, eB, e_clean, e_noisy, e_ac, e_tvc, e_tvn = exp
        assert (L, B) == (eL, eB)
        assert abs(db_clean - e_clean) < 2e-6, (L, B, db_clean, e_clean)
        assert abs(db_noisy - e_noisy) < 2e-6, (L, B, db_noisy, e_noisy)
        assert abs(db_ac - e_ac) < 2e-6, (L, B, db_ac, e_ac)
        assert abs(tv_clean - e_tvc) < 2e-5, (L, B, tv_clean, e_tvc)
        assert abs(tv_noisy - e_tvn) < 2e-5, (L, B, tv_noisy, e_tvn)
    return rows


def run(mutate: bool = False):
    check_constants()
    check_family_and_D()
    check_a_count_pmf()
    check_a_count_bc_direction()
    check_tv_lower_bound_and_obstruction()
    check_ordering()
    rows = check_table()

    if mutate:
        # Fast mutation (R4): reverse the BC data-processing direction.
        # False claim: coarse-graining decreases BC, i.e. BC(q) >= BC_AC.
        # Correct direction is BC(q) <= BC_AC.
        for L, B in [(3, 24), (4, 24)]:
            fam, pS, pG, qS, qG = full_noisy_dists(L, B)
            bc_full = bc_dist(qS, qG)
            pmfS, pmfG = nac(pS, pG, L)
            bc_ac = acount_bc_from_pmf(pmfS, pmfG)
            assert bc_full >= bc_ac - 1e-12, (L, B, bc_full, bc_ac)

    print("L B D_B_clean D_B_noisy D_B_Acount TV_clean TV_noisy")
    for L, B, db_clean, db_noisy, db_ac, tv_clean, tv_noisy in rows:
        print(f"{L} {B} {db_clean:.6e} {db_noisy:.6e} {db_ac:.6e} {tv_clean:.6e} {tv_noisy:.6e}")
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
        print("MUTATION UNCAUGHT")
        raise SystemExit(1)
    run(mutate=False)


if __name__ == "__main__":
    main()
