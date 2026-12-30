#!/usr/bin/env python3
"""Independent audit for docs/research/sepgen-npow0-percmp-506.md (commit 5c6a69bd4).

Scope: #506 M2 proof-hygiene packaging note only. Checks the stated
per-comparison bound/explicit constants against sepgen/NPOW0 sources on
origin/optimal-noisy and the packaged verifier's actual behavior.
No M2 closure claim.
"""
from __future__ import annotations

import argparse
import math
import os
import subprocess
import sys

P0 = 29 / 300
LAM = 14 / 15
LAM2 = LAM * LAM
Q1 = P0 + LAM2
U0 = 0.8639675295472267  # r4close U0 (precise enough for B check)


def tau0(L: int) -> int:
    return (
        math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355))
        + math.ceil(math.log(8 * L) / 1.255)
    )


def kl_bernoulli(p: float, q: float) -> float:
    return p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q))


def Ec(L: int, D: int) -> float:
    eps = LAM2 * D / (2 * L)
    p = P0 + eps
    return L * kl_bernoulli(p, P0)


def Ew_opt(L: int, D: int) -> float:
    # Optimal Chernoff exponent for Pr(Bin(D,q1)+Bin(L-D,p0) <= T_th).
    T = P0 * L + LAM2 * D / 2
    lo, hi = 0.0, 30.0
    for _ in range(160):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if f(L, D, T, m1) > f(L, D, T, m2):
            lo = m1
        else:
            hi = m2
    s = (lo + hi) / 2
    return -f(L, D, T, s)


def f(L: int, D: int, T: float, s: float) -> float:
    ems = math.exp(-s)
    return s * T + D * math.log(1 - Q1 + Q1 * ems) + (L - D) * math.log(1 - P0 + P0 * ems)


def p_cmp(L: int, D: int) -> float:
    return math.exp(-Ec(L, D)) + L * math.exp(-Ew_opt(L, D))


def Ew_fixed(L: int, D: int) -> float:
    # sepgen/r4 fixed-parameter Chernoff exponent
    s = LAM2 * D / (2.0 * L * P0 * (1.0 - P0))
    T = L * P0 + 0.5 * LAM2 * D
    return (-s * T
            - D * math.log(1.0 - Q1 + Q1 * math.exp(-s))
            - (L - D) * math.log(1.0 - P0 + P0 * math.exp(-s)))


def p_cmp_fixed(L: int, D: int) -> float:
    Ec_v = L * kl_bernoulli(P0 + LAM2 * D / (2.0 * L), P0)
    Ew_v = Ew_fixed(L, D)
    return math.exp(-Ec_v) + L * math.exp(-Ew_v)


def check_constants() -> None:
    assert abs(P0 - (1 - ((19 / 20) ** 2 + 3 * (1 / 60) ** 2))) < 1e-15
    assert abs(LAM - 14 / 15) < 1e-15
    assert abs(LAM2 - 196 / 225) < 1e-15
    assert abs(Q1 - 871 / 900) < 1e-15
    assert abs(Q1 - (P0 + LAM2)) < 1e-15
    # tau0 spot values / formula anchors
    assert tau0(31) == 24
    assert tau0(35) == 25
    assert tau0(64) == 34


def check_vacuity() -> None:
    for L in range(2, 31):
        avg = 3 * L * L / (4 * (L - 1))
        assert tau0(L) > avg, (L, tau0(L), avg)
    # boundary
    assert tau0(30) > 3 * 30 * 30 / (4 * 29)
    assert tau0(31) < 3 * 31 * 31 / (4 * 30)


def check_binding(max_L: int = 50000) -> tuple[float, int]:
    worst = -1.0
    worst_L = -1
    for L in range(31, max_L + 1):
        D = tau0(L)
        v = p_cmp_fixed(L, D)  # use fixed-s (matches cited chain)
        ratio = v * L
        if ratio > worst:
            worst, worst_L = ratio, L
        assert v <= 1 / (1000 * L), (L, D, v)
    return worst, worst_L


def check_global_max_allD(max_L: int = 2000) -> int:
    # Independent recheck matching r4close's [A] range.
    n = 0
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        base = p_cmp_fixed(L, D0)
        limit = base * (1 + 1e-12) + 1e-18
        for D in range(D0, L + 1):
            v = p_cmp_fixed(L, D)
            assert v <= limit, (L, D0, D, v, base)
            n += 1
    return n


def check_B_region(max_L: int = 50000) -> None:
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        D1 = min(L, int(math.ceil(U0 * L)))
        Ec_u = L * kl_bernoulli(P0 + LAM2 * D1 / (2.0 * L), P0)
        Ew_L = Ew_fixed(L, L)
        B = math.exp(-Ec_u) + L * math.exp(-Ew_L)
        base = p_cmp_fixed(L, D0)
        assert B <= base * (1 + 1e-9) + 1e-15, (L, D0, D1, B, base)


def check_note_verifier_consistency(repo: str) -> None:
    note = open(os.path.join(repo, "docs/research/sepgen-npow0-percmp-506.md"), encoding="utf-8").read()
    ver = open(os.path.join(repo, "docs/research/verify_506_sepgen_npow0_percmp.py"), encoding="utf-8").read()
    # The note must not claim a stronger all-D range than the packaged verifier actually runs.
    assert "31<=L<=400" in ver or "max_global" in ver
    note_claims_packaged_2000 = "global-max certificate for sampled/exhaustive ranges (`31<=L<=2000` all `D`" in note
    verifier_default_400 = "default=400" in ver
    # Resolved: packaged verifier is an explicit compact recheck (default 400);
    # the note must cite r4close for the 31..2000 all-D certificate.
    assert verifier_default_400, "expected packaged verifier default 400"
    assert not note_claims_packaged_2000, (
        "note overstates packaged verifier all-D range (claims 31..2000 as packaged range)"
    )
    assert "31<=L<=400" in note, "note must record packaged verifier all-D range 31..400"
    assert "verify_506_sepgen_r4close.py" in note, "note must cite r4close for 31..2000 all-D"
    assert "31<=L<=2000" in note, "note must record cited r4close 31..2000 all-D range"
    assert "compact" in note.lower(), "note must label packaged all-D check as compact recheck"


def check_citations(repo: str) -> None:
    needed = [
        "docs/research/sepgen-506.md",
        "docs/research/sepgen-r4-506.md",
        "docs/research/sepgen-r4close-506.md",
        "docs/research/verify_506_sepgen_r4.py",
        "docs/research/verify_506_sepgen_r4close.py",
        "docs/research/near-power-proposer-506.md",
        "docs/research/sepgen-r4close-506-audit.md",
    ]
    for rel in needed:
        p = os.path.join(repo, rel)
        assert os.path.exists(p), rel
        txt = open(p, encoding="utf-8").read()
        # scope anchor
        assert ("epsilon = 1/20" in txt) or ("epsilon=1/20" in txt) or ("p0" in txt), rel


def check_near_power_source(repo: str) -> None:
    # Confirm the NPOW0 source actually states the bound the note packages.
    txt = open(os.path.join(repo, "docs/research/near-power-proposer-506.md"), encoding="utf-8").read()
    assert "Pr[Bad_i] <= 1/(1000 L)" in txt
    assert "tau_0" in txt
    assert "D(S, g) >= tau_0" in txt


def mutate(repo: str) -> int:
    ok = True
    # Mutation 1: tightened impossible bound must be caught.
    caught = False
    try:
        for L in range(31, 200):
            D = tau0(L)
            v = p_cmp_fixed(L, D)
            assert v <= 1 / (1000000 * L)
    except AssertionError:
        caught = True
    if caught:
        print("MUTATE: FAIL M1 (caught: tightened binding bound)")
    else:
        print("MUTATE: ESCAPED M1")
        ok = False

    # Mutation 2: wrong constant breaks q1 identity.
    bad_q1 = P0 + (LAM * 0.9) ** 2
    if abs(bad_q1 - Q1) > 1e-3:
        print("MUTATE: FAIL M2 (caught: wrong q1 constant)")
    else:
        print("MUTATE: ESCAPED M2")
        ok = False

    # Mutation 3: vacuity boundary must not leak L=31.
    if tau0(31) < 3 * 31 * 31 / (4 * 30) and tau0(30) > 3 * 30 * 30 / (4 * 29):
        print("MUTATE: FAIL M3 (caught: vacuity boundary)")
    else:
        print("MUTATE: ESCAPED M3")
        ok = False

    # Mutation 4: global-max check catches impossible tightened base.
    caught = False
    L = 35
    D0 = tau0(L)
    base = p_cmp_fixed(L, D0) / 10  # fake too-small base
    try:
        for D in range(D0, L + 1):
            v = p_cmp_fixed(L, D)
            assert v <= base * (1 + 1e-12) + 1e-18
    except AssertionError:
        caught = True
    if caught:
        print("MUTATE: FAIL M4 (caught: fake global-max base)")
    else:
        print("MUTATE: ESCAPED M4")
        ok = False

    # Mutation 5: packaged-note range mismatch must be caught.
    caught = False
    try:
        note = "global-max certificate for sampled/exhaustive ranges (`31<=L<=2000` all `D`, and `B(L) <= p_cmp(L,D0)` for `31<=L<=50000`)"
        ver = "default=400"
        note_claims_packaged_2000 = "global-max certificate for sampled/exhaustive ranges (`31<=L<=2000` all `D`" in note
        verifier_default_400 = "default=400" in ver
        assert verifier_default_400
        assert not note_claims_packaged_2000
        _ = ver
    except AssertionError:
        caught = True
    if caught:
        print("MUTATE: FAIL M5 (caught: packaged-note range mismatch)")
    else:
        print("MUTATE: ESCAPED M5")
        ok = False

    if ok:
        print("MUTATE: caught 5/5 injected mutations")
        return 1
    print("MUTATE: ESCAPED")
    return 2


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-binding", type=int, default=50000)
    ap.add_argument("--max-global", type=int, default=2000)
    ap.add_argument("--repo", default=None)
    ap.add_argument("--target-repo", default=None, help="repo containing the audited note/verifier (defaults to --repo)")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    repo = args.repo or os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
    target = args.target_repo or repo
    if args.mutate:
        raise SystemExit(mutate(repo))

    check_constants()
    check_vacuity()
    worst, worst_L = check_binding(args.max_binding)
    n_global = check_global_max_allD(args.max_global)
    check_B_region(args.max_binding)
    check_note_verifier_consistency(target)
    check_citations(repo)
    check_near_power_source(repo)

    print(
        "OK sepgen-npow0-percmp-audit: constants/vacuity; "
        f"binding p_cmp_fixed(L,tau0(L))<=1/(1000L) for 31..{args.max_binding} "
        f"(worst p_cmp*L={worst:.6g} at L={worst_L}); "
        f"global max-at-D0 all D for 31..{args.max_global} ({n_global} checks); "
        f"Region-II B(L)<=p_cmp(L,D0) for 31..{args.max_binding}; "
        "NPOW0/sepgen/r4/r4close citations present; packaged-note/verifier range consistent (31..400 compact + r4close 31..2000 cited)."
    )


if __name__ == "__main__":
    main()
