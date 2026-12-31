#!/usr/bin/env python3
"""Independent audit verifier for sepgen-rsepgr4-percomparison-506 (#506 M2).

Checks the audit note's concrete claims:
- scope lock / no-M2-closure markers present in audit note;
- cited r4close source is marked unaudited on this base;
- packet overclaim strings are identified in the audit note;
- independent recomputation of the per-comparison constants/bounds packaged by
  the packet (vacuity, binding 31..50000, small all-D max-at-D0 check,
  Region-II B(L) certificate, tail envelope).

Stdlib only.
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


def read(name: str) -> str:
    base = os.path.dirname(__file__)
    with open(os.path.join(base, name), encoding="utf-8") as f:
        return f.read()


def check_audit_note() -> None:
    note = read("sepgen-rsepgr4-percomparison-audit-506.md")
    for needle in [
        "Verdict",
        "FAIL",
        "epsilon = 1/20",
        "B = L",
        "h = L",
        "no milestone-2 closure",
        "r4close",
        "unaudited",
        "Proved bound",
        "gap is closed",
        "Concrete repair",
    ]:
        assert needle in note, needle
    # must not itself claim M2 closure
    lowered = note.lower()
    for bad in ["milestone 2 is closed", "milestone 2 is complete", "closes milestone 2", "m2 is closed"]:
        assert bad not in lowered, bad


def check_cited_status_lines() -> None:
    r4close = read("sepgen-r4close-506.md")
    assert "unaudited" in r4close.lower(), "r4close should be marked unaudited"
    r4 = read("sepgen-r4-506.md")
    assert "R-SEPG-4" in r4
    # packet note, if present in this checkout, should carry scope markers
    pkt = os.path.join(os.path.dirname(__file__), "sepgen-rsepgr4-percomparison-506.md")
    if os.path.exists(pkt):
        text = open(pkt, encoding="utf-8").read()
        for needle in ["epsilon = 1/20", "B = L", "h = L", "No new theorem, no milestone-2 claim"]:
            assert needle in text, needle
        # the overclaim pattern the audit flags
        assert "Proved bound" in text
        assert "gap is closed" in text.lower()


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


def check_global_max_small(max_L: int = 300) -> int:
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
    assert c1v * 31 >= 3 * math.log(31) + math.log(2)
    assert c2v * 31 >= 4 * math.log(31) + math.log(2)
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        B = math.exp(-c1v * L) + L * math.exp(-c2v * L)
        p0d, _, _ = p_cmp(L, D0)
        assert B <= 1 / (L ** 3) + 1e-18, (L, B, 1 / (L ** 3))
        assert B <= p0d + 1e-15, (L, B, p0d)
    for L in [50000, 100000, 200000, 10 ** 6]:
        D0 = tau0(L)
        _, Ec, _ = p_cmp(L, D0)
        assert Ec <= 3 * math.log(L), (L, Ec, 3 * math.log(L))
        assert D0 / L <= 0.024
    assert tau0(50000) / 50000 <= 0.024


def run_mutation_checks() -> None:
    note = read("sepgen-rsepgr4-percomparison-audit-506.md")
    assert "FAIL" in note
    assert "unaudited" in note.lower()

    global P0, LAM, LAM2, Q1, VAR0
    old = (P0, LAM, LAM2, Q1, VAR0)
    P0 = 0.2
    Q1 = P0 + LAM2
    VAR0 = P0 * (1 - P0)
    try:
        check_binding(200)
        raise SystemExit("mutate failed: wrong p0")
    except AssertionError:
        pass
    P0, LAM, LAM2, Q1, VAR0 = old

    LAM = 0.5
    LAM2 = LAM * LAM
    Q1 = P0 + LAM2
    try:
        check_binding(200)
        raise SystemExit("mutate failed: wrong lambda")
    except AssertionError:
        pass
    P0, LAM, LAM2, Q1, VAR0 = old

    bad = False
    for L in range(31, 120):
        D = max(1, tau0(L) - 10)
        v, _, _ = p_cmp(L, D)
        if v > 1 / (1000 * L):
            bad = True
            break
    assert bad, "mutate failed: reduced tau0 should violate"

    # mutation: if r4close were not marked unaudited, audit note would be wrong
    r4close = read("sepgen-r4close-506.md")
    assert "unaudited" in r4close.lower()


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_audit_note()
    check_cited_status_lines()
    check_constants()
    check_vacuous()
    worst, worst_L, worst_D = check_binding(50000)
    n_small = check_global_max_small(300)
    check_region_ii_certificate(50000)

    if args.mutate:
        run_mutation_checks()
        print("OK sepgen-rsepgr4-percomparison-audit: mutation checks caught 4/4")
        return

    print(
        "OK sepgen-rsepgr4-percomparison-audit: audit note markers present; "
        "r4close cited as unaudited; constants/vacuity/binding 31..50000 "
        f"(worst p_cmp*L={worst:.9g} at L={worst_L},D={worst_D}); "
        f"max-at-D0 exhaustive D for 31..300 ({n_small} checks); "
        "Region-II B(L)<=1/L^3 and B(L)<=p_cmp(L,D0) checked 31..50000."
    )


if __name__ == "__main__":
    main()
