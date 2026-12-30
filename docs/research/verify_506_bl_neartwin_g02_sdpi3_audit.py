#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-g02-sdpi3-506.md.

Checks (independent of the note's verifier where practical):
  - A-count is a deterministic coarsening of the 4^L output and
    BC(q_S,q_g) <= BC_AC (data processing / Hellinger monotonicity).
  - D_B(q_S,q_g) >= D_AC = -ln(BC_AC) (lower bound, correct direction).
  - D_AC is NOT equal to the TV^2/2 asymptotic 6.1952*L^2/B^4; that value is
    a lower bound on D_AC (for large L), not D_AC itself.
  - The actual D_AC / D_B(p_S,p_g) ratio vanishes as B grows for fixed L
    (numerical), so the A-count route gives no uniform constant-factor D_B
    lower bound. This is the scaling obstruction, but the rate is not the
    TV^2/2 rate.
  - Small-L table including TV columns is reproduced.
  - Mutation: swapping BC inequality direction is caught.
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction

sys.path.insert(0, "docs/research")
import verify_506_bl_neartwin_g02_sdpi as v
from verify_506_bl_neartwin_g02_sdpi import noisy_A_count_dist as nac

A, Cc = 0, 1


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


def check_data_processing_direction():
    # Explicit coarsening: A-count map T(y)=number of A symbols.
    # BC(q_S,q_g) <= BC(T q_S, T q_G) by Cauchy-Schwarz on fibers.
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        bc_full = bc_dist(qS, qG)
        pmfS, pmfG = nac(pS, pG, L)
        bc_ac = acount_bc_from_pmf(pmfS, pmfG)
        assert bc_full <= bc_ac + 1e-12, (L, B, bc_full, bc_ac)
        # Lower bound direction
        db_full = db_from_bc(bc_full)
        db_ac = db_from_bc(bc_ac)
        assert db_ac <= db_full + 1e-12, (L, B, db_ac, db_full)
        # Also confirm A-count is a true marginal of the full noisy law.
        # (nac computes it via source histogram + binomial convolution, which
        # is an equivalent formula; cross-check by direct pushforward.)
        direct = [0.0] * (L + 1)
        for y, py in qS.items():
            m = sum(1 for c in y if c == A)
            direct[m] += float(py)
        for m in range(L + 1):
            assert abs(direct[m] - float(pmfS[m])) < 1e-12, (L, B, m, direct[m], pmfS[m])


def check_tv_lower_bound_on_dac():
    # D_AC >= TV_ac^2/2 always holds; this means TV^2/2 is a lower bound on D_AC,
    # not an asymptotic equality for D_AC.
    for L, B in [(3, 24), (4, 24), (5, 40), (3, 160), (4, 160), (5, 160)]:
        fam = v.build_family(L, B)
        pS, pG = v.clean_pS_pg(fam)
        pmfS, pmfG = nac(pS, pG, L)
        bc_ac = acount_bc_from_pmf(pmfS, pmfG)
        tv_ac = acount_tv_from_pmf(pmfS, pmfG)
        db_ac = db_from_bc(bc_ac)
        assert db_ac >= tv_ac * tv_ac / 2 - 1e-12, (L, B, db_ac, tv_ac)
        # The note's formula 6.1952*L^2/B^4 is the large-L TV-asymptotic lower bound,
        # not D_AC. For small L the actual D_AC is much larger than this bound.
        # We only sanity-check that D_AC is positive and below clean D_B.
        db_clean = v.db_from_dists(pS, pG)
        assert 0 < db_ac <= db_clean + 1e-12


def check_scaling_obstruction_ratio_vanishes():
    # The actual obstruction relevant to the note: D_AC / D_B(p_S,p_g) -> 0 as B
    # grows (fixed L), so A-count cannot give a uniform constant-factor lower
    # bound on D_B(q) relative to clean D_B. This is weaker than claiming
    # D_AC ~ L^2/B^4.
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
        # Ratio decreases monotonically in this range and becomes small.
        for i in range(1, len(ratios)):
            assert ratios[i] < ratios[i - 1] + 1e-9, (L, i, ratios)
        assert ratios[-1] < 0.10, (L, ratios[-1])
        assert ratios[-1] < ratios[0] * 0.20, (L, ratios[0], ratios[-1])


def check_note_table():
    # Reproduce the note's small-L table, including TV columns.
    expected = [
        (3, 24, 1.700e-3, 1.388e-3, 1.232e-3, 4.040e-2, 3.769e-2),
        (4, 24, 2.843e-3, 2.438e-3, 2.152e-3, 6.061e-2, 5.587e-2),
        (4, 32, 8.141e-4, 6.740e-4, 5.655e-4, 3.077e-2, 2.837e-2),
        (5, 40, 4.848e-4, 4.076e-4, 3.322e-4, 2.477e-2, 2.306e-2),
    ]
    rows = []
    for L, B, e_clean, e_noisy, e_ac, e_tvc, e_tvn in expected:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        db_clean = v.db_from_dists(pS, pG)
        db_noisy = v.db_from_dists(qS, qG)
        pmfS, pmfG = nac(pS, pG, L)
        db_ac = db_from_bc(acount_bc_from_pmf(pmfS, pmfG))
        tv_clean = float(v.tv_from_signed({k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in set(pS) | set(pG)}))
        tv_noisy = tv_dist(qS, qG)
        rows.append((L, B, db_clean, db_noisy, db_ac, tv_clean, tv_noisy))
        assert abs(db_clean - e_clean) < 2e-6, (L, B, db_clean, e_clean)
        assert abs(db_noisy - e_noisy) < 2e-6, (L, B, db_noisy, e_noisy)
        assert abs(db_ac - e_ac) < 2e-6, (L, B, db_ac, e_ac)
        assert abs(tv_clean - e_tvc) < 2e-5, (L, B, tv_clean, e_tvc)
        assert abs(tv_noisy - e_tvn) < 2e-5, (L, B, tv_noisy, e_tvn)
    return rows


def run_checks():
    check_data_processing_direction()
    check_tv_lower_bound_on_dac()
    check_scaling_obstruction_ratio_vanishes()
    return check_note_table()


def run_mutation():
    # False mutation: claim coarse-graining DECREASES BC (reversed DPI),
    # i.e. BC(q_S,q_g) >= BC_AC. This is the wrong direction.
    for L, B in [(3, 24), (4, 24)]:
        fam, pS, pG, qS, qG = full_noisy_dists(L, B)
        bc_full = bc_dist(qS, qG)
        pmfS, pmfG = nac(pS, pG, L)
        bc_ac = acount_bc_from_pmf(pmfS, pmfG)
        assert bc_full >= bc_ac - 1e-12, (L, B, bc_full, bc_ac)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    rows = run_checks()

    if args.mutate:
        try:
            run_mutation()
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("MUTATION UNCAUGHT")
        raise SystemExit(1)

    print("L B D_B_clean D_B_noisy D_B_Acount TV_clean TV_noisy")
    for L, B, db_clean, db_noisy, db_ac, tv_clean, tv_noisy in rows:
        print(f"{L} {B} {db_clean:.6e} {db_noisy:.6e} {db_ac:.6e} {tv_clean:.6e} {tv_noisy:.6e}")
    print("AUDIT OK")


if __name__ == "__main__":
    main()
