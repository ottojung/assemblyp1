#!/usr/bin/env python3
"""Independent audit for docs/research/two-multirun-highp3-506.md (commit 1a1f698b0).

Scope: #506 M2 only. Independently recomputes the S3HP boundary case and checks
the fail-closed WM(4) common-period obstruction claims. Stdlib only.

Run:
  python3 -I docs/research/verify_506_two_multirun_highp3_audit.py
  python3 -I docs/research/verify_506_two_multirun_highp3_audit.py --mutate
  python3 -I docs/research/verify_506_two_multirun_highp3_audit.py --note PATH
"""
from __future__ import annotations

import argparse
import math
import os
from collections import Counter

ALPH = "ACGT"
Q0 = 1 / 60
K = 19 / 20
KQ = K - Q0  # 14/15

L = 60
P1 = "AACAC"        # p=5
P2 = "AAGGAAG"      # p=7
P3 = "CCTTCCTTCCT"  # p=11
R1 = "TGTAGCACTCGAT"  # 13
R2 = "GATCGTAGCTG"    # 11
R3 = "TAGCTAGCTAGC"   # 12
K1, K2, K3 = 24, 17, 5
S3HP = P1 * K1 + R1 + P2 * K2 + R2 + P3 * K3 + R3

V0 = 0
V = {"A": 30, "C": -45, "G": -40, "T": 54}
PERIODS = [5, 7, 11]
CLASSES = [P1, P2, P3]


def is_primitive(s: str) -> bool:
    return len(s) > 0 and (s + s).find(s, 1) == len(s)


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def lcm_many(xs):
    r = 1
    for x in xs:
        r = lcm(r, x)
    return r


def counts(s: str):
    c = Counter(s)
    return {b: c.get(b, 0) for b in ALPH}


def A_vj(v0, v, P):
    c = counts(P)
    return v0 * len(P) + sum(v[b] * c[b] for b in ALPH)


def D_v(v0, v, S):
    c = counts(S)
    return v0 * len(S) + sum(v[b] * c[b] for b in ALPH)


def g_seq(v, P):
    return [v[x] for x in P]


def phase_fluctuation(v, P, Lp):
    p = len(P)
    g = g_seq(v, P)
    mean = sum(v[b] * P.count(b) for b in ALPH) / p
    worst = 0.0
    for r in range(p):
        s = sum(g[(r + i) % p] for i in range(Lp)) / Lp
        d = abs(s - mean)
        if d > worst:
            worst = d
    return worst


def mean_identity_lhs(v, S):
    # algebraic mean E Z_v = q0*sum v_b + (K-q0)*sum_b v_b f_b/h
    h = len(S)
    c = counts(S)
    return Q0 * sum(v[b] for b in ALPH) + KQ * sum(v[b] * c[b] for b in ALPH) / h


def mean_identity_rhs(v0, v, S):
    h = len(S)
    D = D_v(v0, v, S)
    return Q0 * sum(v[b] for b in ALPH) + KQ * (D - v0 * h) / h


def check_A_structure(mutate: bool):
    S = S3HP
    assert len(S) == 330
    assert L == 60
    assert len(S) >= L >= 2
    assert S == P1 * 24 + R1 + P2 * 17 + R2 + P3 * 5 + R3
    assert is_primitive(S)
    assert [len(P1), len(P2), len(P3)] == [5, 7, 11]
    assert is_primitive(P1) and is_primitive(P2) and is_primitive(P3)
    # residuals fixed as stated
    assert len(R1) == 13 and len(R2) == 11 and len(R3) == 12
    assert R1 == "TGTAGCACTCGAT"
    assert R2 == "GATCGTAGCTG"
    assert R3 == "TAGCTAGCTAGC"
    # class contents
    assert P1 == "AACAC" and counts(P1) == {"A": 3, "C": 2, "G": 0, "T": 0}
    assert P2 == "AAGGAAG" and counts(P2) == {"A": 4, "C": 0, "G": 3, "T": 0}
    assert P3 == "CCTTCCTTCCT" and counts(P3) == {"A": 0, "C": 6, "G": 0, "T": 5}
    # alphabet union and occurrence
    assert (set(P1) | set(P2) | set(P3)) == set(ALPH)
    c = counts(S)
    assert all(c[b] > 0 for b in ALPH)
    # explicit counts
    assert c == {"A": 148, "C": 86, "G": 61, "T": 35}
    assert sum(c.values()) == 330
    # run/residual mass
    run_mass = len(P1) * 24 + len(P2) * 17 + len(P3) * 5
    residual = len(R1) + len(R2) + len(R3)
    assert run_mass == 294
    assert residual == 36
    assert residual < len(S) / 4
    # lcm
    assert lcm_many(PERIODS) == 385
    assert 385 > L
    if mutate:
        assert counts(S)["A"] == 149


def check_B_winding_and_D(mutate: bool):
    S = S3HP
    # equations
    assert A_vj(V0, V, P1) == 3 * 30 + 2 * (-45) == 0
    assert A_vj(V0, V, P2) == 4 * 30 + 3 * (-40) == 0
    assert A_vj(V0, V, P3) == 6 * (-45) + 5 * 54 == 0
    # D_v
    c = counts(S)
    D = D_v(V0, V, S)
    assert D == 30 * c["A"] - 45 * c["C"] - 40 * c["G"] + 54 * c["T"]
    assert D == 30 * 148 - 45 * 86 - 40 * 61 + 54 * 35
    assert D == 4440 - 3870 - 2440 + 1890
    assert D == 20
    assert D != 0
    # mean identity
    lhs = mean_identity_lhs(V, S)
    rhs = mean_identity_rhs(V0, V, S)
    assert abs(lhs - rhs) < 1e-12
    # explicit mean identity form in note (v0=0)
    rhs_note = Q0 * sum(V[b] for b in ALPH) + KQ * D / len(S)
    assert abs(lhs - rhs_note) < 1e-12
    # non-constant on every class
    for P, p in zip(CLASSES, PERIODS):
        vals = {V[x] for x in P}
        assert len(vals) >= 2, (p, vals)
    # v* is nonzero
    assert V0 != 0 or any(v != 0 for v in V.values())
    if mutate:
        assert D_v(V0, V, S) == 0


def check_C_obstruction(mutate: bool):
    # no common multiple <= L
    admissible = [Lp for Lp in range(1, L + 1) if all(Lp % p == 0 for p in PERIODS)]
    assert admissible == []
    # each period individually has multiples <= L
    for p in PERIODS:
        assert any(Lp % p == 0 for Lp in range(1, L + 1))
    # for every L'<=L some non-dividing class has nonzero fluctuation for v*
    for Lp in range(1, L + 1):
        nondiv = [(P, p) for P, p in zip(CLASSES, PERIODS) if Lp % p != 0]
        assert nondiv, f"L'={Lp} divides all periods but lcm=385>L"
        bad = []
        for P, p in nondiv:
            fl = phase_fluctuation(V, P, Lp)
            if fl > 1e-9:
                bad.append((p, fl))
        assert bad, f"L'={Lp} has no nonzero fluctuation among non-dividing classes"
    # boundary witnesses
    assert 55 % 5 == 0 and 55 % 11 == 0 and 55 % 7 != 0
    f2_55 = phase_fluctuation(V, P2, 55)
    f1_55 = phase_fluctuation(V, P1, 55)
    f3_55 = phase_fluctuation(V, P3, 55)
    assert abs(f1_55 - 0.0) < 1e-12
    assert abs(f3_55 - 0.0) < 1e-12
    assert abs(f2_55 - 8 / 11) < 1e-12  # 0.727272...

    assert 35 % 5 == 0 and 35 % 7 == 0 and 35 % 11 != 0
    f3_35 = phase_fluctuation(V, P3, 35)
    assert abs(f3_35 - 108 / 35) < 1e-12  # 3.085714...

    assert 56 % 7 == 0 and 56 % 5 != 0 and 56 % 11 != 0
    f1_56 = phase_fluctuation(V, P1, 56)
    f3_56 = phase_fluctuation(V, P3, 56)
    assert abs(f1_56 - 45 / 56) < 1e-12  # 0.803571...
    assert abs(f3_56 - 54 / 56) < 1e-12  # 0.964285...
    if mutate:
        assert phase_fluctuation(V, P2, 55) == 0.0


def check_D_scope_and_links(mutate: bool, note_path: str | None):
    root = os.path.dirname(__file__)
    # base links that must exist in this worktree
    for name in [
        "two-meter-506.md",
        "two-multirun-meter-cert-506.md",
        "two-weighted-multirun-meter-candidate-506.md",
        "xreprm-remaining-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        assert os.path.exists(os.path.join(root, name)), name

    # scope/overclaim guards on the audited note when available
    candidates = []
    if note_path:
        candidates.append(note_path)
    candidates.append(os.path.join(root, "two-multirun-highp3-506.md"))
    candidates.append("/tmp/opencode/two-multirun-highp3-506.md")
    text = None
    for pth in candidates:
        if pth and os.path.exists(pth):
            text = open(pth, encoding="utf-8").read().lower()
            break
    if text is None:
        print("WARN D_scope_and_links: audited note not found locally; scope-text checks skipped")
        if mutate:
            raise AssertionError("mutate requested but no note found")
        return
    forbidden = [
        "closes milestone 2",
        "milestone 2 is closed",
        "m2 is closed",
        "proves m2",
        "proves a general lower bound",
    ]
    for bad in forbidden:
        assert bad not in text, bad
    required = [
        "no closure claim",
        "fail-closed obstruction",
        "no other statistic works",
        "not an m2 closure claim",
        "singleton-fibre not audited",
        "singleton-fibre status are not audited",
        "no change to `c_rm`",
        "no new xrep-rm branch",
    ]
    norm = " ".join(text.split())
    for needle in required:
        assert needle in norm, needle
    if mutate:
        assert "closes milestone 2" in text


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--note", default=None, help="Path to audited note for scope checks")
    args = ap.parse_args()
    checks = [
        ("A_structure_counts_primitivity", lambda m: check_A_structure(m)),
        ("B_winding_invariant_D_mean", lambda m: check_B_winding_and_D(m)),
        ("C_lcm_no_common_multiple_fluctuation", lambda m: check_C_obstruction(m)),
        ("D_scope_and_links", lambda m: check_D_scope_and_links(m, args.note)),
    ]
    for name, fn in checks:
        fn(args.mutate)
        print(f"OK {name}")
    print("ALL OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
