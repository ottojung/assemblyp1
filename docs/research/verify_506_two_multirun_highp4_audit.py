#!/usr/bin/env python3
"""Independent audit for the TWO multirun/high-period followup4 packet (#506 M2).

Audited packet:
  note:     docs/research/two-multirun-highp4-506.md
  verifier: docs/research/verify_506_two_multirun_highp4.py
  source commit: 9d33460844fcec8f1c39676510df21d2a5d8ff4e
  (`research: TWO multirun/high-period followup4 (#506 M2)`)

Base for this audit branch: origin/optimal-noisy tip
6950bc2d8330e6d2e8afdcc24540fa6d97369f6a (>= 5a6b0bbf14).

Scope: #506 M2 only. Independently reconstructs the concrete witness and
rechecks the high-threshold boundary, the WM winding-invariant identity, and
the O-TWO-LCM fail-closed obstruction. Stdlib only.

Run:
  python3 -I docs/research/verify_506_two_multirun_highp4_audit.py
  python3 -I docs/research/verify_506_two_multirun_highp4_audit.py --mutate
  python3 -I docs/research/verify_506_two_multirun_highp4_audit.py --note PATH
"""
from __future__ import annotations

import argparse
import math
import os
import random
import sys
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402
import verify_506_highp_witness as VHP  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

ALPH = "ACGT"


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


# ---------------------------------------------------------------------------
# Independent reconstruction of the audited witness (same seeds/geometry)
# ---------------------------------------------------------------------------


def make_witness():
    rng = random.Random(50642)
    base = VPR.rnd_word(rng, 4000)
    while True:
        P300 = VPR.rnd_word(rng, 300)
        if VPR.is_prim(P300):
            break
    rng2 = random.Random(99991)
    while True:
        P251 = VPR.rnd_word(rng2, 251)
        if VPR.is_prim(P251):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1400)
    run251 = VPR.periodic(P251, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run300 = VPR.periodic(P300, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run251 + filler2 + run300 + filler3
    return S, P251, P300, L


# ---------------------------------------------------------------------------
# [A] construction / parameters / counts / primitivity / dmin
# ---------------------------------------------------------------------------


def block_A(mutate: bool):
    B = "A"
    S, P251, P300, L = make_witness()
    h = len(S)
    ok(B, h == 5600, f"h == 5600 (got {h})")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P251) == 251 and VPR.is_prim(P251), "P251 primitive length 251")
    ok(B, len(P300) == 300 and VPR.is_prim(P300), "P300 primitive length 300")
    ok(B, VPR.is_prim(S), "S primitive")

    # stated counts
    c1 = Counter(P251)
    c2 = Counter(P300)
    ok(B, c1 == Counter({"A": 53, "C": 60, "G": 78, "T": 60}), f"P251 counts (got {dict(c1)})")
    ok(B, c2 == Counter({"A": 71, "C": 83, "G": 82, "T": 64}), f"P300 counts (got {dict(c2)})")
    ok(B, all(c1[b] > 0 for b in ALPH), "P251 uses all 4 letters")
    ok(B, all(c2[b] > 0 for b in ALPH), "P300 uses all 4 letters")
    ok(B, set(P251) | set(P300) == set(ALPH), "union of run-word alphabets is full")
    ok(B, all(Counter(S)[b] > 0 for b in ALPH), "S uses all 4 letters")

    # planted run locations / lengths
    ok(B, S[1400:2500] == VPR.periodic(P251, 0, 1100), "P251 run at [1400,2500)")
    ok(B, S[3000:4100] == VPR.periodic(P300, 0, 1100), "P300 run at [3000,4100)")

    # high-period range
    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < 251 <= pH, "p1=251 in high-period range")
    ok(B, pR < 300 <= pH, "p2=300 in high-period range")

    # dmin
    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 109, f"dmin == 109 (got {dmin}, shift={shift}, start={start})")
    ok(B, shift == 251, f"dmin witness shift == 251 (got {shift})")
    ok(B, start == 1393, f"dmin witness start == 1393 (got {start})")
    ok(B, dmin > 0, "no identical cyclic L-windows")

    if mutate:
        ok(B, dmin == 110, "MUT: dmin")


# ---------------------------------------------------------------------------
# [B] low/high threshold boundary
# ---------------------------------------------------------------------------


def block_B(mutate: bool):
    B = "B"
    S, P251, P300, L = make_witness()
    h = len(S)
    k = VPR.kS(h, L)
    ok(B, k == 38, f"k_S(5600,1000) == 38 (got {k})")

    low = VPR.rr_analysis(S, L, VPR.p_low(L), k, need_c506=False)
    high = VPR.rr_analysis(S, L, VPR.p_high(L), k, need_c506=False)

    ok(B, low["J"] == 0, f"low-threshold J == 0 (got {low['J']})")
    ok(B, low.get("member") is False, f"low-threshold member False (got {low.get('member')})")

    ok(B, high["J"] == 2, f"high-threshold J == 2 (got {high['J']})")
    ok(B, high.get("member") is True, f"high-threshold member True (got {high.get('member')})")
    ok(B, high.get("gap") is True, "high-threshold gap True")
    ok(B, high.get("dom") is True, "high-threshold dom True")
    ok(B, high.get("r1") is True, "high-threshold r1 True")
    ok(B, high.get("r2") is True, "high-threshold r2 True")
    ok(B, high.get("r5") is True, "high-threshold r5 True")
    ok(B, high.get("r6") is True, "high-threshold r6 True")
    ok(B, high.get("gcd_nc") == 1, f"high-threshold gcd_nc == 1 (got {high.get('gcd_nc')})")

    classes = high.get("classes", {})
    periods = sorted(len(P) for P in classes.keys())
    ok(B, periods == [251, 300], f"high-threshold class periods == [251,300] (got {periods})")

    Omega = high.get("Omega")
    Dp = high.get("Dp")
    Ptot = high.get("Ptot", high.get("P"))
    ok(B, Dp == 3471, f"Dp == 3471 (got {Dp})")
    ok(B, Ptot == 551, f"Ptot == 551 (got {Ptot})")
    Om = Fraction(Omega).limit_denominator() if not isinstance(Omega, Fraction) else Omega
    ok(B, Om == Fraction(586264, 871221), f"Omega == 586264/871221 (got {Omega})")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")
    ok(B, high.get("c506") is None, "c506 not requested (got None)")

    if mutate:
        ok(B, high["J"] == 1, "MUT: J")


# ---------------------------------------------------------------------------
# [C] WM winding-invariant identity + LCM fail-closed obstruction
# ---------------------------------------------------------------------------


def block_C(mutate: bool):
    B = "C"
    S, P251, P300, L = make_witness()
    h = len(S)
    f = Counter(S)
    n1 = Counter(P251)
    n2 = Counter(P300)
    p1, p2 = 251, 300

    v = (-2, 8, -2, 11, -11)  # (v0,vA,vC,vG,vT)
    v0, vA, vC, vG, vT = v
    A1 = v0 * p1 + vA * n1["A"] + vC * n1["C"] + vG * n1["G"] + vT * n1["T"]
    A2 = v0 * p2 + vA * n2["A"] + vC * n2["C"] + vG * n2["G"] + vT * n2["T"]
    ok(B, A1 == 0, f"A_{{v,1}} == 0 (got {A1})")
    ok(B, A2 == 0, f"A_{{v,2}} == 0 (got {A2})")

    Dv = v0 * h + vA * f["A"] + vC * f["C"] + vG * f["G"] + vT * f["T"]
    ok(B, Dv == -1120, f"D_v == -1120 (got {Dv})")

    # WM(1) winding identity on random decompositions
    rng = random.Random(5064)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {b: rng.randint(-5000, 5000) for b in ALPH}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {b: Fall[b] + n1[b] * w1 + n2[b] * w2 for b in ALPH}
        left = v0 * hh + sum(v[i + 1] * ff[b] for i, b in enumerate(ALPH))
        Dv0 = v0 * C0 + sum(v[i + 1] * Fall[b] for i, b in enumerate(ALPH))
        right = Dv0 + A1 * w1 + A2 * w2
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    # O-TWO-LCM fail-closed obstruction
    Lcm = lcm(p1, p2)
    ok(B, Lcm == 75300, f"lcm(251,300) == 75300 (got {Lcm})")
    ok(B, Lcm > L, "lcm(251,300) > L so no common multiple L' <= L exists")
    ok(B, not any(m % p1 == 0 and m % p2 == 0 for m in range(1, L + 1)),
       "no common multiple of p1,p2 in {1,..,L}")
    ok(B, p1 * (L // p1) == 753 and 753 <= L, "p1 has multiple 753 <= L")
    ok(B, p2 * (L // p2) == 900 and 900 <= L, "p2 has multiple 900 <= L")

    if mutate:
        ok(B, Lcm == 7530, "MUT: lcm")


# ---------------------------------------------------------------------------
# [D] scope / overclaim guards + base link targets
# ---------------------------------------------------------------------------


def block_D(mutate: bool, note_path: str | None):
    B = "D"
    root = os.path.dirname(HERE)  # docs
    # base link targets that must exist in this worktree
    for name in [
        "research/two-meter-506.md",
        "research/xreprm-remaining-506.md",
        "research/periodic-run-counts-506.md",
        "research/highp-witness-506.md",
        "research/joint-input-linear-goal-506.md",
        "research/verify_506_periodic_run_counts.py",
        "research/verify_506_highp_witness.py",
    ]:
        ok(B, os.path.exists(os.path.join(root, name)), f"missing base link target {name}")

    # scope/overclaim guards on a note when available
    candidates = []
    if note_path:
        candidates.append(note_path)
    candidates.append(os.path.join(HERE, "two-multirun-highp4-audit-506.md"))
    candidates.append(os.path.join(HERE, "two-multirun-highp4-506.md"))
    text = None
    used = None
    for pth in candidates:
        if pth and os.path.exists(pth):
            text = open(pth, encoding="utf-8").read()
            used = pth
            break
    if text is None:
        print("WARN D: no note found locally; scope-text checks skipped")
        if mutate:
            raise AssertionError("mutate requested but no note found")
        return
    low = " ".join(text.lower().split())
    forbidden = [
        "closes milestone 2",
        "milestone 2 is closed",
        "m2 is closed",
        "proves m2",
        "proves a general lower bound",
        "m2 complete",
        "milestone complete",
        "milestone 2 complete",
    ]
    for bad in forbidden:
        ok(B, bad not in low, f"forbidden overclaim present: {bad}")
    required = [
        "no closure claim",
        "fail-closed",
        "not a proof that no other statistic works",
        "not an m2 closure claim",
        "no new xrep-rm branch",
        "no change to `c_rm`",
    ]
    for needle in required:
        ok(B, needle in low, f"required guard missing: {needle}")

    if mutate:
        ok(B, "closes milestone 2" in low, "MUT: overclaim")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--note", default=None, help="Path to a note for scope checks")
    args = ap.parse_args()

    checks = [
        ("A_construction_params_counts_dmin", lambda m: block_A(m)),
        ("B_low_high_threshold_boundary", lambda m: block_B(m)),
        ("C_wm_identity_lcm_obstruction", lambda m: block_C(m)),
        ("D_scope_overclaim_links", lambda m: block_D(m, args.note)),
    ]
    for name, fn in checks:
        fn(args.mutate)
        print(f"OK {name}")
    if BAD:
        for b, w in BAD:
            print(f"FAIL [{b}] {w}")
        print(f"FAILED: {len(BAD)} checks failed, {N_OK[0]} passed")
        return 1
    print(f"ALL OK: {N_OK[0]} checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
