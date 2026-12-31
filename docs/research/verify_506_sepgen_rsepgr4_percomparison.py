#!/usr/bin/env python3
"""Self-contained check for docs/research/sepgen-rsepgr4-percomparison-506.md.

Hygiene packet for R-SEPG-4 (#506 M2): sepgen per-comparison wrong-minimizer
bound for every relevant L>=2. Rechecks the explicit quantitative claims made
in the note (constants, vacuity, binding bound, global-maximum certificate).
Uses the same Chernoff formula as verify_506_sepgen_r4.py / r4close.py.
Does not replace the cited proof-chain verifiers.
"""
from __future__ import annotations

import argparse
import math
import os

P0 = 29.0 / 300.0
LAM = 14.0 / 15.0
LAM2 = 196.0 / 225.0
Q1 = 871.0 / 900.0
VAR0 = P0 * (1.0 - P0)
U0 = 0.8639675295472267


def tau0(L: int) -> int:
    # Integer-safe enough here via float for checked ranges; values match notes.
    return (
        math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355))
        + math.ceil(math.log(8 * L) / 1.255)
    )


def kl_bernoulli(a: float, p: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - p)
    if a >= 1.0:
        return -math.log(p)
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def p_cmp(L: int, D: int):
    # Same formula as sepgen-r4/r4close verifiers.
    eps = LAM2 * D / (2.0 * L)
    a_c = P0 + eps
    Ec = L * kl_bernoulli(a_c, P0)
    s = LAM2 * D / (2.0 * L * VAR0)
    T = L * P0 + 0.5 * LAM2 * D
    Ew = (-s * T
          - D * math.log(1.0 - Q1 + Q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - P0 + P0 * math.exp(-s)))
    return math.exp(-Ec) + L * math.exp(-Ew), Ec, Ew


def F_of(u: float) -> float:
    s = (LAM2 / (2.0 * VAR0)) * u
    t = P0 + LAM2 * u / 2.0
    return -s * t - u * math.log(1.0 - Q1 + Q1 * math.exp(-s)) - (1.0 - u) * math.log(1.0 - P0 + P0 * math.exp(-s))


def c1() -> float:
    return kl_bernoulli(P0 + LAM2 * U0 / 2.0, P0)


def c2() -> float:
    return F_of(1.0)


def check_constants() -> None:
    assert abs(P0 - 29 / 300) < 1e-15
    assert abs(LAM - 14 / 15) < 1e-15
    assert abs(LAM2 - 196 / 225) < 1e-15
    assert abs(Q1 - 871 / 900) < 1e-15
    assert abs(Q1 - (P0 + LAM2)) < 1e-15
    assert abs(VAR0 - P0 * (1 - P0)) < 1e-15
    assert tau0(30) == 24
    assert tau0(31) == 24
    assert tau0(35) == 25
    assert math.isclose(c1(), 0.46698802509868087, rel_tol=0, abs_tol=1e-12)
    assert math.isclose(c2(), 0.5940813249926151, rel_tol=0, abs_tol=1e-12)
    assert math.isclose(F_of(U0), 0.6502328050741092, rel_tol=0, abs_tol=1e-12)


def check_vacuous() -> None:
    for L in range(2, 31):
        avg = 3 * L * L / (4 * (L - 1))
        assert tau0(L) > avg, (L, tau0(L), avg)
    # boundary stated in note
    assert tau0(30) == 24 and 24 > 2700 / 116
    assert tau0(31) == 24 and 24 < 2883 / 120


def check_binding(max_L: int = 50000):
    worst = -1.0
    worst_L = -1
    worst_D = -1
    for L in range(31, max_L + 1):
        D = tau0(L)
        v, Ec, Ew = p_cmp(L, D)
        assert Ec > 0 and Ew > 0, (L, D, Ec, Ew)
        prod = v * L
        if prod > worst:
            worst = prod
            worst_L = L
            worst_D = D
        assert v <= 1 / (1000 * L), (L, D, v, 1 / (1000 * L))
    return worst, worst_L, worst_D


def check_global_max_small(max_L: int = 400) -> int:
    # Compact all-D recheck; cited r4close does 31..2000 exhaustively.
    n = 0
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        p0d, _, _ = p_cmp(L, D0)
        for D in range(D0, L + 1):
            n += 1
            pD, _, _ = p_cmp(L, D)
            assert pD <= p0d + 1e-15, (L, D0, D, pD, p0d)
    return n


def check_region_ii_certificate(max_L: int = 50000) -> None:
    c1v = c1()
    c2v = c2()
    # linear inequalities at boundary (and therefore for all larger L)
    assert c1v * 31 >= 3 * math.log(31) + math.log(2)
    assert c2v * 31 >= 4 * math.log(31) + math.log(2)
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        B = math.exp(-c1v * L) + L * math.exp(-c2v * L)
        p0d, _, _ = p_cmp(L, D0)
        assert B <= 1 / (L ** 3) + 1e-18, (L, B, 1 / (L ** 3))
        assert B <= p0d + 1e-15, (L, B, p0d)
    # Large-L tail ingredient cited in note: Ec(D0) <= 3 ln L for L>=50000.
    for L in [50000, 100000, 200000, 10 ** 6]:
        D0 = tau0(L)
        _, Ec, _ = p_cmp(L, D0)
        assert Ec <= 3 * math.log(L), (L, Ec, 3 * math.log(L))
        # D0/L envelope used in note
        assert D0 / L <= 0.024
    assert tau0(50000) / 50000 <= 0.024


def check_cited_files() -> None:
    base = os.path.dirname(__file__)
    for name in [
        "sepgen-506-review.md",
        "sepgen-r4-506.md",
        "sepgen-r4close-506.md",
        "verify_506_sepgen_r4.py",
        "verify_506_sepgen_r4close.py",
        "near-power-proposer-506.md",
        "sepgen-npow0-percmp-506.md",
    ]:
        path = os.path.join(base, name)
        assert os.path.exists(path), path


def run_mutation_checks() -> None:
    global P0, LAM, LAM2, Q1, VAR0
    old = (P0, LAM, LAM2, Q1, VAR0)

    # mutation 1: wrong p0 breaks binding bound.
    P0 = 0.2
    Q1 = P0 + LAM2
    VAR0 = P0 * (1 - P0)
    try:
        check_binding(200)
        raise SystemExit("mutate failed: wrong p0")
    except AssertionError:
        pass
    P0, LAM, LAM2, Q1, VAR0 = old

    # mutation 2: wrong lambda breaks binding bound.
    LAM = 0.5
    LAM2 = LAM * LAM
    Q1 = P0 + LAM2
    try:
        check_binding(200)
        raise SystemExit("mutate failed: wrong lambda")
    except AssertionError:
        pass
    P0, LAM, LAM2, Q1, VAR0 = old

    # mutation 3: weakened separation (bad tau0) breaks binding/vacuity.
    bad = False
    for L in range(31, 120):
        D = max(1, tau0(L) - 10)
        v, _, _ = p_cmp(L, D)
        if v > 1 / (1000 * L):
            bad = True
            break
    assert bad, "mutate failed: reduced tau0 should violate binding bound"

    # mutation 4: wrong U0 breaks Region-II certificate.
    global U0
    old_u0 = U0
    U0 = 0.5
    try:
        check_region_ii_certificate(2000)
        raise SystemExit("mutate failed: wrong U0")
    except AssertionError:
        pass
    U0 = old_u0

    # mutation 5: target too strong should fail.
    ok = True
    for L in range(31, 120):
        D = tau0(L)
        v, _, _ = p_cmp(L, D)
        if not (v <= 1 / (10000 * L)):
            ok = False
            break
    assert not ok, "mutate failed: impossible stronger target should fail"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_constants()
    check_vacuous()
    worst, worst_L, worst_D = check_binding(50000)
    n_small = check_global_max_small(400)
    check_region_ii_certificate(50000)
    check_cited_files()

    if args.mutate:
        run_mutation_checks()
        print("OK sepgen-rsepgr4-percomparison: mutation checks caught 5/5")
        return

    print(
        "OK sepgen-rsepgr4-percomparison: constants/vacuity L<=30; "
        f"binding p_cmp(L,tau0(L))<=1/(1000L) exhaustive 31..50000 "
        f"(worst p_cmp*L={worst:.9g} at L={worst_L}, D={worst_D}); "
        f"global max-at-D0 exhaustive D for 31..400 ({n_small} checks); "
        "Region-II B(L)<=1/L^3 and B(L)<=p_cmp(L,D0) checked 31..50000; "
        "c1/c2/U0/tail-envelope inequalities checked; cited files present."
    )


if __name__ == "__main__":
    main()
