#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-g02-sdpi3-506.md (epsilon=1/20).

Audits repaired packet commit 7915d4783 (bl-neartwin-g02-sdpi3-506.md +
verify_506_bl_neartwin_g02_sdpi3.py) against original R1-R4 issues.

Checks (independent of repaired verifier, imports only the shared sdpi base):
  R1: D_AC is a lower bound on D_B(q) via BC data processing, but the
      channel-note asymptotic 6.1952*L^2/B^4 is a TV^2/2 lower-bound asymptotic,
      NOT an equality for D_AC.  We verify D_AC >= TV_ac^2/2 and also that
      D_AC/(TV_ac^2/2) > 1 on table cases (so D_AC is strictly above TV^2/2).
  R2: proved lower bound (D_AC >= TV_ac^2/2) is separated from observed fixed-L
      decay of D_AC/D_B(clean); both are checked.
  R3: TV columns are nonzero and match the reproduced table.
  R4: mutation is fast and meaningful (reversed DPI direction).

Also rechecks: constants, family/D identities, A-count pmf by independent
convolution cross-checked against direct full noisy pushforward, BC ordering,
D_B ordering, and the note's small-L table.

Scope: exactly epsilon=1/20, g0=2 family, M2 obstruction note only. No closure.
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction

sys.path.insert(0, "docs/research")
import verify_506_bl_neartwin_g02_sdpi as v

EPS = Fraction(1, 20)
A = 0
Cc = 1
KAPPA = 18.08 / (3 * 10**14 * (math.log(2) / (684 * float(Fraction(45472, 855)))))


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


def acount_from_full(q, L):
    out = [0.0] * (L + 1)
    for y, py in q.items():
        out[sum(1 for c in y if c == A)] += float(py)
    s = sum(out)
    assert abs(s - 1.0) < 1e-12
    return out


def binom_pmf(n, p):
    # rational-free float pmf is fine for audit cross-check; also build exact
    pmf = [Fraction(0)] * (n + 1)
    pmf[0] = Fraction(1, 1)
    q = Fraction(1, 1) - p
    for _ in range(n):
        new = [Fraction(0)] * (n + 1)
        for k, v in enumerate(pmf):
            if v == 0:
                continue
            new[k] += v * q
            new[k + 1] += v * p
        pmf = new
    return pmf


def convolve(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va == 0:
            continue
        for j, vb in enumerate(b):
            out[i + j] += va * vb
    return out


def acount_pmf_independent(pS, pG, L):
    def hist(dist):
        h = [Fraction(0)] * (L + 1)
        for w, pw in dist.items():
            h[sum(1 for c in w if c == A)] += pw
        return h

    hS, hG = hist(pS), hist(pG)
    # per-source-A-count output law: Bin(r,57/60)+Bin(L-r,1/60)
    outS = [Fraction(0)] * (L + 1)
    outG = [Fraction(0)] * (L + 1)
    for r in range(L + 1):
        pr = binom_pmf(r, Fraction(57, 60))
        pc = binom_pmf(L - r, Fraction(1, 60))
        px = convolve(pr, pc)
        assert len(px) == L + 1
        for m in range(L + 1):
            outS[m] += hS[r] * px[m]
            outG[m] += hG[r] * px[m]
    assert sum(outS) == 1
    assert sum(outG) == 1
    return outS, outG


def bc_pmf(a, b):
    bc = 0.0
    for x, y in zip(a, b):
        fx, fy = float(x), float(y)
        if fx > 0 and fy > 0:
            bc += math.sqrt(fx * fy)
    return bc


def tv_pmf(a, b):
    return 0.5 * sum(abs(float(x) - float(y)) for x, y in zip(a, b))


def check_constants():
    assert float(v.LAMBDA) == 14 / 15
    assert float(v.ETA) == 29 / 30
    assert abs(v.C_B_FLOAT - math.log(2) / (684 * float(Fraction(45472, 855)))) < 1e-18
    assert abs(float(v.KAPPA) - KAPPA) < 1e-30


def check_family():
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40), (6, 48)]:
        fam = v.build_family(L, B)
        S, g = v.clean_pS_pg(fam)
        D = {k: S.get(k, Fraction(0)) - g.get(k, Fraction(0)) for k in set(S) | set(g)}
        D = {k: val for k, val in D.items() if val != 0}
        Df = {k: val for k, val in v.clean_counts(fam).items() if val != 0}
        assert D == Df
        assert sum(D.values(), Fraction(0)) == 0
        assert v.tv_from_signed(D) == Fraction(8 * L - 8, fam["prod"])


def case_data(L, B):
    fam = v.build_family(L, B)
    pS, pG = v.clean_pS_pg(fam)
    qS = v.apply_channel_to_dist(pS, L)
    qG = v.apply_channel_to_dist(pG, L)
    pmfS_i, pmfG_i = acount_pmf_independent(pS, pG, L)
    pmfS_d = acount_from_full(qS, L)
    pmfG_d = acount_from_full(qG, L)
    # cross-check independent convolution against direct pushforward
    for m in range(L + 1):
        assert abs(float(pmfS_i[m]) - pmfS_d[m]) < 1e-12, (L, B, m, "S")
        assert abs(float(pmfG_i[m]) - pmfG_d[m]) < 1e-12, (L, B, m, "G")
    # cross-check against dependency's noisy_A_count_dist
    pmfS_dep, pmfG_dep = v.noisy_A_count_dist(pS, pG, L)
    for m in range(L + 1):
        assert abs(float(pmfS_dep[m]) - pmfS_d[m]) < 1e-12
        assert abs(float(pmfG_dep[m]) - pmfG_d[m]) < 1e-12

    bc_full = bc_dist(qS, qG)
    bc_ac = bc_pmf(pmfS_i, pmfG_i)
    db_clean = v.db_from_dists(pS, pG)
    db_noisy = db_from_bc(bc_full)
    db_ac = db_from_bc(bc_ac)
    tv_clean = float(v.tv_from_signed({k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in set(pS) | set(pG)}))
    tv_noisy = tv_dist(qS, qG)
    tv_ac = tv_pmf(pmfS_i, pmfG_i)
    return {
        "L": L, "B": B, "prod": fam["prod"],
        "bc_full": bc_full, "bc_ac": bc_ac,
        "db_clean": db_clean, "db_noisy": db_noisy, "db_ac": db_ac,
        "tv_clean": tv_clean, "tv_noisy": tv_noisy, "tv_ac": tv_ac,
    }


def check_r1_bc_direction_and_not_equality():
    # R1: BC direction is correct (D_B(q) >= D_AC), but D_AC is NOT equal to
    # the TV^2/2 asymptotic 6.1952*L^2/B^4. The latter is only a TV-lower-bound
    # asymptotic.
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        d = case_data(L, B)
        # correct DPI direction
        assert d["bc_full"] <= d["bc_ac"] + 1e-12, ("BC direction", d)
        assert d["db_noisy"] >= d["db_ac"] - 1e-12, ("D_B >= D_AC", d)
        # TV lower bound holds
        tv_lb = d["tv_ac"] * d["tv_ac"] / 2
        assert d["db_ac"] >= tv_lb - 1e-12, ("D_AC >= TV_ac^2/2", d)
        # but D_AC is strictly above TV^2/2 (not equality) in these cases
        assert d["db_ac"] / tv_lb > 1.40, ("R1: D_AC should be > TV^2/2", L, B, d["db_ac"] / tv_lb)
        # and far above the nominal 6.1952*L^2/B^4 expression on small cases
        asym = 6.1952 * L * L / (B ** 4)
        assert d["db_ac"] / asym > 5.0, ("R1: D_AC not equal to 6.1952*L^2/B^4", L, B, d["db_ac"] / asym)
        # asym is below D_AC (it's a lower-bound asymptotic, not D_AC)
        # (not asserting asym <= db_ac for tiny L where asymptotic regime doesn't apply,
        # but we assert the "equality" claim is false)
    print("R1 OK: BC direction correct; D_AC >= TV_ac^2/2; D_AC != 6.1952*L^2/B^4")


def check_r2_separation():
    # R2: proved lower bound separated from observed decay.
    # Proved lower bound: D_AC >= TV_ac^2/2.
    # Observed: D_AC/D_B(clean) decreases in tested fixed-L ranges.
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        d = case_data(L, B)
        assert d["db_ac"] >= d["tv_ac"] ** 2 / 2 - 1e-12
    for L in [3, 4, 5]:
        ratios = []
        for B in [24, 40, 80, 160, 320, 640, 1280, 2560, 5120]:
            if B // 2 - 5 < L:
                continue
            fam = v.build_family(L, B)
            pS, pG = v.clean_pS_pg(fam)
            pmfS, pmfG = v.noisy_A_count_dist(pS, pG, L)
            db_ac = db_from_bc(bc_pmf(pmfS, pmfG))
            db_clean = v.db_from_dists(pS, pG)
            ratios.append(db_ac / db_clean)
        for i in range(1, len(ratios)):
            assert ratios[i] < ratios[i - 1] + 1e-9, (L, i, ratios)
        assert ratios[-1] < 0.10
        assert ratios[-1] < ratios[0] * 0.20
    print("R2 OK: TV lower bound holds; fixed-L D_AC/D_B(clean) decay observed")


def check_r3_table():
    # R3: table/verifier TV columns must be present and match.
    expected = [
        (3, 24, 1.700e-3, 1.388e-3, 1.232e-3, 4.040e-2, 3.769e-2),
        (4, 24, 2.843e-3, 2.438e-3, 2.152e-3, 6.061e-2, 5.587e-2),
        (4, 32, 8.141e-4, 6.740e-4, 5.655e-4, 3.077e-2, 2.837e-2),
        (5, 40, 4.848e-4, 4.076e-4, 3.322e-4, 2.477e-2, 2.306e-2),
    ]
    for eL, eB, e_clean, e_noisy, e_ac, e_tvc, e_tvn in expected:
        d = case_data(eL, eB)
        assert abs(d["db_clean"] - e_clean) < 2e-6, (eL, eB, d["db_clean"], e_clean)
        assert abs(d["db_noisy"] - e_noisy) < 2e-6, (eL, eB, d["db_noisy"], e_noisy)
        assert abs(d["db_ac"] - e_ac) < 2e-6, (eL, eB, d["db_ac"], e_ac)
        # R3 core: TV columns are nonzero and match
        assert d["tv_clean"] > 0.01
        assert d["tv_noisy"] > 0.01
        assert abs(d["tv_clean"] - e_tvc) < 2e-5, (eL, eB, d["tv_clean"], e_tvc)
        assert abs(d["tv_noisy"] - e_tvn) < 2e-5, (eL, eB, d["tv_noisy"], e_tvn)
    print("R3 OK: table reproduced including nonzero TV columns")


def check_ordering():
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        d = case_data(L, B)
        assert d["db_ac"] <= d["db_noisy"] + 1e-10
        assert d["db_noisy"] <= d["db_clean"] + 1e-10
    print("Ordering OK: D_B_Acount <= D_B_noisy <= D_B_clean")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_constants()
    check_family()
    check_r1_bc_direction_and_not_equality()
    check_r2_separation()
    check_r3_table()
    check_ordering()

    if args.mutate:
        # R4/R1 mutation: reversed DPI direction (false). This is fast and
        # would catch the original direction confusion / broken mutation.
        # Also serves as the R3-style guard: a mutation claiming TV columns are
        # zero is caught by normal checks; this mutation checks the BC direction.
        try:
            for L, B in [(3, 24), (4, 24)]:
                d = case_data(L, B)
                # FALSE: coarse-graining decreases BC (i.e. BC_full >= BC_AC)
                assert d["bc_full"] >= d["bc_ac"] - 1e-12, "should fail"
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("MUTATION UNCAUGHT")
        raise SystemExit(1)

    print("AUDIT PASS")


if __name__ == "__main__":
    main()
