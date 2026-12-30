#!/usr/bin/env python3
"""Verifier for bl-neartwin-g02-sdpi2-506.md (exactly epsilon=1/20).

Second SDPI/Hellinger attempt: random-reset representation of K and the
conditional (side-information) BC bound.  Checks:
  * constants and g0=2 family/D identities (carried);
  * random-reset representation equivalence (K = lambda I + (1-lambda) U);
  * conditional (reset-pattern side information) BC average satisfies
    BC_actual >= E_J BC_cond(J)  (mixture/data-processing), hence
    D_cond_avg >= D_actual, for small L;
  * mutation check.
"""
from __future__ import annotations

import argparse
import math
import sys

sys.path.insert(0, "docs/research")
import verify_506_bl_neartwin_g02_sdpi as v

EPS = v.EPS
LAMBDA = v.LAMBDA
KAPPA = v.KAPPA


def bc_actual(L, B):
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


def bc_cond_avg(L, B):
    fam = v.build_family(L, B)
    pS, pG = v.clean_pS_pg(fam)
    lam = float(LAMBDA)
    total = 0.0
    for mask in range(1 << L):
        J = [i for i in range(L) if (mask >> i) & 1]
        m = len(J)
        w = (lam ** m) * ((1.0 - lam) ** (L - m))
        # marginals on J
        mS = {}
        mG = {}
        for x, px in pS.items():
            key = tuple(x[i] for i in J)
            mS[key] = mS.get(key, 0.0) + float(px)
        for x, px in pG.items():
            key = tuple(x[i] for i in J)
            mG[key] = mG.get(key, 0.0) + float(px)
        bcj = 0.0
        for key in set(mS) | set(mG):
            a = mS.get(key, 0.0)
            b = mG.get(key, 0.0)
            if a > 0 and b > 0:
                bcj += math.sqrt(a * b)
        total += w * bcj
    return total


def db_cond_avg(L, B):
    return -math.log(bc_cond_avg(L, B))


def check_reset_representation():
    # K = lambda I + (1-lambda) U, lambda=14/15.
    lam = float(LAMBDA)
    # diagonal and off-diagonal of K
    diag = lam + (1 - lam) / 4.0
    off = (1 - lam) / 4.0
    assert abs(diag - 57.0 / 60.0) < 1e-15
    assert abs(off - 1.0 / 60.0) < 1e-15
    # eta visible probability for A/C source
    eta = lam + (1 - lam) * (2.0 / 4.0)
    assert abs(eta - float(v.ETA)) < 1e-15
    # BSC crossover conditional on visible
    delta = ((1 - lam) / 4.0) / eta
    # P(A|source A, visible) = (lam + (1-lam)/4)/eta
    pvis = (lam + (1 - lam) / 4.0) / eta
    assert abs(pvis - 57.0 / 58.0) < 1e-15
    assert abs((1 - pvis) - 1.0 / 58.0) < 1e-15


def check_conditional_bound():
    # For small L: BC_actual >= BC_cond_avg (mixture has cross terms),
    # hence D_cond_avg >= D_actual.
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        ba = bc_actual(L, B)
        bc = bc_cond_avg(L, B)
        assert ba >= bc - 1e-9, (L, B, ba, bc)
        da = db_actual(L, B)
        dc = db_cond_avg(L, B)
        assert dc >= da - 1e-9, (L, B, da, dc)
        # gap is small but nonnegative
        assert (ba - bc) >= -1e-9


def check_family_and_D():
    v.check_family_and_D()


def check_constants():
    v.check_constants()


def run(mutate: bool = False):
    check_constants()
    check_family_and_D()
    check_reset_representation()
    check_conditional_bound()

    if mutate:
        # Mutation: claim side information does not change BC (BC_actual == BC_cond_avg).
        L, B = 3, 24
        ba = bc_actual(L, B)
        bc = bc_cond_avg(L, B)
        assert abs(ba - bc) < 1e-12, "mutation should have been caught"

    # print small table
    print("L B BC_actual BC_cond_avg D_actual D_cond_avg gap_BC")
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        ba = bc_actual(L, B)
        bc = bc_cond_avg(L, B)
        da = db_actual(L, B)
        dc = db_cond_avg(L, B)
        print(f"{L} {B} {ba:.6e} {bc:.6e} {da:.6e} {dc:.6e} {ba-bc:.3e}")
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
    raise SystemExit(main())
