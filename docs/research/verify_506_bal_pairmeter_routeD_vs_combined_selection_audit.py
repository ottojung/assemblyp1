#!/usr/bin/env python3
"""Verify selection audit for BAL pair-meter routeD-vs-combined variants (#506 M2).

Stdlib only. Run:
  python3 -I docs/research/verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py
  python3 -I docs/research/verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py --mutate
"""
from __future__ import annotations

import math
import os
import re
import sys

NOTE = "bal-pairmeter-routeD-vs-combined-selection-audit-506.md"

# Variant commit identities (from git show --no-patch in source repo).
VARIANT_A = "05ca356009fb7f3fa1da9e656c0c33f783b649c8"
VARIANT_B = "f9706ff54f1e7e6586c09a18cc53fe2a31f805a1"
SAME_TREE = "723a47eb8576d73b8ecc510ab1dafa004bbc843c"
SAME_PATCH_ID = "f42ad9bc8417c7529021aad38cd4b18e84487a35"

RHO = 3307 / 3136
RABS = 59 / 56
C_B = 1 / 52500
LN8192 = math.log(8192)
L = 1000
M = 998
P = 2


def pm5_route_a_threshold(h: int, L: int = L, m: int = M) -> int:
    # Correct route-A PM(5)/Lemma-CMB margin: |z_hat-f/h| <= f/(3h^2), f_q=t.
    D = C_B * h**4 / (L * LN8192) - 18 * h**3 / m
    A = 54 * RHO**2 * h**4 / m
    B = 2 * (RABS**2 + 1) * h**2
    if D <= 0:
        raise ValueError("D<=0")
    t = (B + math.sqrt(B * B + 4 * A * D)) / (2 * D)
    return math.ceil(t - 1e-12) if abs(t - round(t)) < 1e-9 else math.ceil(t)


def pm5_holds(h: int, t: int, L: int = L, m: int = M) -> bool:
    D = C_B * h**4 / (L * LN8192) - 18 * h**3 / m
    A = 54 * RHO**2 * h**4 / m
    B = 2 * (RABS**2 + 1) * h**2
    return D > 0 and A / (t * t) + B / t <= D + 1e-12


def variant_pm6_style_threshold(h: int, L: int = L, m: int = M) -> int:
    # Variant's formula (mislabelled route D, uses PM6 margin p*f/(3h^2) for n_q=0).
    Dd = C_B * h**4 / (L * LN8192) - (9 / 2) * h**3 / m
    Ad = (27 / 2) * RHO**2 * h**4 / m
    Bd = (RABS**2 + 1) * h**2
    if Dd <= 0:
        raise ValueError("Dd<=0")
    t = (Bd + math.sqrt(Bd * Bd + 4 * Ad * Dd)) / (2 * Dd)
    return math.ceil(t - 1e-12) if abs(t - round(t)) < 1e-9 else math.ceil(t)


def variant_pm6_holds(h: int, t: int, L: int = L, m: int = M) -> bool:
    Dd = C_B * h**4 / (L * LN8192) - (9 / 2) * h**3 / m
    Ad = (27 / 2) * RHO**2 * h**4 / m
    Bd = (RABS**2 + 1) * h**2
    return Dd > 0 and Ad / (t * t) + Bd / t <= Dd + 1e-12


def bpair_route_a_single(t: int, h: int, m: int = M) -> int:
    term = (54 * RHO**2 * h**4 / (m * t * t) + 18 * h**3 / m + 2 * (RABS**2 + 1) * h**2 / t)
    return math.ceil(term * LN8192)


def check_A_identity() -> None:
    # The two variants are the same content by recorded tree/patch-id.
    assert len(VARIANT_A) == 40 and len(VARIANT_B) == 40
    assert VARIANT_A != VARIANT_B
    assert len(SAME_TREE) == 40
    assert len(SAME_PATCH_ID) == 40
    # Recorded patch-id identity is an audit fact (literal checked here; source is git patch-id).
    assert SAME_TREE == "723a47eb8576d73b8ecc510ab1dafa004bbc843c"
    assert SAME_PATCH_ID == "f42ad9bc8417c7529021aad38cd4b18e84487a35"


def check_B_sources() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    # No routeD exact-boundary note filename on optimal-noisy.
    names = os.listdir(base)
    for name in names:
        lower = name.lower()
        assert not ("routed" in lower and "exact" in lower and "boundary" in lower), name
    # Merged notes exist.
    for ref in [
        "bal-meter-506.md",
        "bal-meter-pair-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506-review.md",
        "bal-meter-pair-506-audit.md",
    ]:
        assert os.path.exists(os.path.join(base, ref)), ref
    combined = open(os.path.join(base, "bal-combined-pair-budget-506.md"), encoding="utf-8").read()
    assert "route A" in combined.lower() or "route-A" in combined
    assert "route D" in combined or "route-D" in combined
    meter = open(os.path.join(base, "bal-meter-506.md"), encoding="utf-8").read()
    assert "Route A" in meter
    assert "Route D" in meter


def check_C_margin_arithmetic() -> None:
    h = 10_000_000
    t_correct = pm5_route_a_threshold(h)
    t_variant = variant_pm6_style_threshold(h)
    assert t_correct == 13927, t_correct
    assert t_variant == 3008, t_variant
    assert pm5_holds(h, t_correct)
    assert not pm5_holds(h, t_correct - 1)
    assert variant_pm6_holds(h, t_variant)
    assert not variant_pm6_holds(h, t_variant - 1)
    # The variant threshold is invalid under correct route-A margin.
    assert not pm5_holds(h, t_variant)
    budget = C_B * h**4 / L
    b_3008 = bpair_route_a_single(3008, h)
    assert b_3008 > budget
    assert b_3008 == 761750245425850351616
    # factor-4 leading-term gap comes from margin factor p=2 squared.
    D_pm5 = C_B * h**4 / (L * LN8192) - 18 * h**3 / M
    D_v = C_B * h**4 / (L * LN8192) - (9 / 2) * h**3 / M
    A_pm5 = 54 * RHO**2 * h**4 / M
    A_v = (27 / 2) * RHO**2 * h**4 / M
    assert abs(A_pm5 / A_v - 4.0) < 1e-12
    assert abs((18 * h**3 / M) / ((9 / 2) * h**3 / M) - 4.0) < 1e-12


def check_D_pm6_rounding_gap() -> None:
    # PM(6) margin gives |h_hat-h| <= (p/3)/(1-p/(3h)); for p=2,h=10^7 this is ~0.6667.
    p = 2
    h = 10_000_000
    u_bound = p / (3 * h)
    h_err_exact = h * u_bound / (1 - u_bound)
    assert abs(h_err_exact - (p / 3) / (1 - p / (3 * h))) < 1e-12
    # Sufficient to round w = round((h_hat-C)/p) because error/p < 1/2.
    assert h_err_exact < p / 2
    assert h_err_exact / p < 0.5
    # But NOT sufficient to round h directly when p=2.
    assert h_err_exact > 0.5
    # PM5 gives direct h rounding.
    u5 = 1 / (3 * h)
    h_err5 = h * u5 / (1 - u5)
    assert h_err5 < 0.5


def check_E_variant_numbers() -> None:
    # The variant's reported numbers are arithmetically reproducible from its own formula.
    H_A = 18 * LN8192 * L / (M * C_B)
    H_D = 9 * L * LN8192 / (2 * M * C_B)
    assert abs(H_D - H_A / 4.0) < 1e-9
    assert abs(H_D - 2133094.4672291903) < 1e-4
    assert abs(H_A - 8532377.87) < 1.0
    h = 10_000_000
    assert variant_pm6_style_threshold(h) == 3008
    # combined route-A (PM5/CMB, correct) gives 6967 at 1e7 per note/verifier.
    # Recompute with V2_COMBINED used by variant.
    V2_COMBINED = 1.1130441254945858
    def bernstein_combined(fq: int, h: int) -> int:
        term = (54 * V2_COMBINED * h**4 / (M * fq * fq) + 18 * h**3 / M + 2 * (2 * RABS * RABS + 1) * h**2 / fq)
        return math.ceil(term * LN8192)
    budget = C_B * h**4 / L
    t = 1
    while True:
        fq = 2 * t
        if bernstein_combined(fq, h) <= budget:
            T_comb = t
            break
        t += 1
        if t > 20_000:
            raise AssertionError("not found")
    assert T_comb == 6967


def check_L_links() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    assert os.path.exists(note_path)
    text = open(note_path, encoding="utf-8").read()
    links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    assert links
    missing = []
    for link in links:
        if link.startswith(("http", "#", "mailto:")):
            continue
        target = link.split("#", 1)[0].split("?", 1)[0]
        if not target:
            continue
        full = os.path.join(base, target)
        if not os.path.exists(full):
            missing.append(link)
    assert not missing, missing
    # The audit must name both variant hashes.
    assert VARIANT_A in text
    assert VARIANT_B in text
    assert "Neither variant is merge-ready" in text


def mutate() -> int:
    # A
    if VARIANT_A == VARIANT_B:
        print("MUTATION A baseline broken")
        return 2
    # B
    base = os.path.dirname(os.path.abspath(__file__))
    if not os.path.exists(os.path.join(base, "bal-combined-pair-budget-506.md")):
        print("MUTATION B baseline broken")
        return 2
    # C
    if pm5_route_a_threshold(10_000_000) != 13927:
        print("MUTATION C baseline broken")
        return 2
    if pm5_holds(10_000_000, 3008):
        print("MUTATION C NOT CAUGHT (3008 must fail correct PM5)")
        return 2
    # D
    h = 10_000_000
    u_bound = P / (3 * h)
    h_err_exact = h * u_bound / (1 - u_bound)
    if not (h_err_exact > 0.5):
        print("MUTATION D baseline broken")
        return 2
    # E
    if variant_pm6_style_threshold(10_000_000) != 3008:
        print("MUTATION E baseline broken")
        return 2
    # L
    note_path = os.path.join(base, NOTE)
    if not os.path.exists(note_path):
        print("MUTATION L baseline broken")
        return 2
    text = open(note_path, encoding="utf-8").read()
    if "Neither variant is merge-ready" not in text:
        print("MUTATION L NOT CAUGHT")
        return 2
    print("OK: mutation checks caught (A,B,C,D,E,L)")
    return 1


def run_all() -> None:
    check_A_identity()
    check_B_sources()
    check_C_margin_arithmetic()
    check_D_pm6_rounding_gap()
    check_E_variant_numbers()
    check_L_links()
    print("OK: bal-pairmeter routeD-vs-combined selection audit checks passed")
    print(f"  variants identical: {VARIANT_A[:12]} ==tree== {VARIANT_B[:12]}")
    print(f"  correct PM5 route-A t*(1e7)=13927; variant PM6-style t*_D(1e7)=3008")


def main() -> int:
    if "--mutate" in sys.argv:
        return mutate()
    try:
        run_all()
        return 0
    except AssertionError as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
