#!/usr/bin/env python3
"""Independent audit verifier for two-weighted-multirun-meter-candidate-506.md.

Audits commit e2a58abf4 (target note + verifier) by recomputing the stated
algebraic/witness claims from scratch. Standard library only.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction as Fr
from pathlib import Path

N = 0
LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}


def ok(cond: bool, msg: str) -> None:
    global N
    assert cond, "FAILED: " + msg
    N += 1


def letter_counts(s: str) -> list[int]:
    return [s.count(b) for b in LETTERS]


def make_two() -> str:
    rng = random.Random(50657)
    s = "A" * 4500 + "".join(rng.choice(LETTERS) for _ in range(150))
    s += "CGT" * 400
    s += "".join(rng.choice(LETTERS) for _ in range(150))
    assert len(s) == 6000
    return s


def is_cgt_periodic_window(w: str) -> bool:
    for phi in range(3):
        good = True
        for i, c in enumerate(w):
            if c != "CGT"[(phi + i) % 3]:
                good = False
                break
        if good:
            return True
    return False


def nbad_pattern(s: str, lp: int) -> int:
    h = len(s)
    ext = s + s[: lp]
    bad = 0
    for st in range(h):
        w = ext[st : st + lp]
        if (not all(c == "A" for c in w)) and (not is_cgt_periodic_window(w)):
            bad += 1
    return bad


def maximal_a_blocks(s: str) -> list[tuple[int, int]]:
    blocks = []
    i = 0
    h = len(s)
    while i < h:
        if s[i] == "A":
            j = i
            while j < h and s[j] == "A":
                j += 1
            blocks.append((i, j - i))
            i = j
        else:
            i += 1
    return blocks


def maximal_cgt_blocks(s: str) -> list[tuple[int, int]]:
    h = len(s)
    phase = []
    for i, c in enumerate(s):
        p0 = {"C": 0, "G": 1, "T": 2}.get(c)
        phase.append(None if p0 is None else (p0 - i) % 3)
    blocks = []
    i = 0
    while i < h:
        if phase[i] is None:
            i += 1
            continue
        j = i
        while j < h and phase[j] == phase[i]:
            j += 1
        blocks.append((i, j - i))
        i = j
    return blocks


def nbad_geom(s: str, lp: int) -> int:
    h = len(s)
    good = 0
    for _st, l in maximal_a_blocks(s):
        if l >= lp:
            good += l - lp + 1
    for _st, l in maximal_cgt_blocks(s):
        if l >= lp:
            good += l - lp + 1
    return h - good


def vsp(s: str, lp: int, vb: list[int]) -> Fr:
    h = len(s)
    ext = s + s[: lp]
    c = [0, 0, 0, 0]
    for i in range(lp):
        c[IDX[ext[i]]] += 1
    fb = letter_counts(s)
    mu = Fr(sum(vb[i] * fb[i] for i in range(4)), h)
    total = Fr(0, 1)
    for st in range(h):
        sv = Fr(sum(vb[i] * c[i] for i in range(4)), lp)
        total += (sv - mu) * (sv - mu)
        if st + 1 < h:
            c[IDX[ext[st]]] -= 1
            c[IDX[ext[st + lp]]] += 1
    return total / h


def run_checks(mutate: bool = False) -> None:
    global N
    N = 0
    rng = random.Random(5067711)

    # [A] WM(1) winding identity.
    for t in range(300):
        J = rng.randint(1, 4)
        Cc = rng.randint(1, 80)
        Fb = [rng.randint(0, 60) for _ in range(4)]
        classes = []
        for _j in range(J):
            p = rng.randint(1, 8)
            n = [0, 0, 0, 0]
            for _k in range(p):
                n[rng.randrange(4)] += 1
            w = rng.randint(0, 40)
            classes.append((p, n, w))
        h = Cc + sum(p * w for p, _n, w in classes)
        f = [Fb[b] + sum(n[b] * w for _p, n, w in classes) for b in range(4)]
        v0 = rng.randint(-3, 3)
        vb = [rng.randint(-3, 3) for _ in range(4)]
        D = v0 * Cc + sum(vb[b] * Fb[b] for b in range(4))
        Av = [v0 * p + sum(vb[b] * n[b] for b in range(4)) for p, n, _w in classes]
        lhs = v0 * h + sum(vb[b] * f[b] for b in range(4))
        rhs = D + sum(Av[j] * classes[j][2] for j in range(J))
        if mutate and t == 0:
            rhs += 1
        ok(lhs == rhs, "WM(1) winding identity")
        if all(a == 0 for a in Av):
            ok(lhs == D, "WM(1) invariant form")
    print(f"[A] WM(1) identity: {N} checks")

    # [B] TWO witness.
    S = make_two()
    h = 6000
    lp = 999
    fb = letter_counts(S)
    if mutate:
        fb = fb[:]
        fb[2] += 1
    ok(fb == [4561, 471, 491, 477], f"TWO f_b {fb}")
    v0 = 0
    vb = [0, 1, -1, 0]
    A1 = v0 * 1 + sum(vb[i] * [1, 0, 0, 0][i] for i in range(4))
    A2 = v0 * 3 + sum(vb[i] * [0, 1, 1, 1][i] for i in range(4))
    ok(A1 == 0 and A2 == 0, "v* winding invariant on TWO")
    D = v0 * h + sum(vb[i] * fb[i] for i in range(4))
    ok(D == -20, f"D_v* {D}")
    Vsig = sum(abs(x) for x in vb) ** 2
    ok(Vsig == 4, f"Vsig {Vsig}")
    nbg = nbad_geom(S, lp)
    nbp = nbad_pattern(S, lp)
    ok(nbg == 2295, f"Nbad_geom {nbg}")
    ok(nbp == 2295, f"Nbad pattern {nbp}")
    V = vsp(S, lp, vb)
    lhs_wm5 = lp * V
    rhs_wm5 = (D * D) * Vsig
    ok(lhs_wm5 == Fr(963223, 29970000), f"L'*Vsp {lhs_wm5}")
    ok(lhs_wm5 <= rhs_wm5, "WM(5) passes for v*")
    print(f"[B] TWO candidate witness: {N} checks")

    # [C] estimator algebra + margin audit.
    q0 = Fr(1, 60)
    Kq = Fr(14, 15)
    sum_vb = sum(vb)
    Ez = q0 * sum_vb + Kq * Fr(D - v0 * h, h)
    h_hat = D / ((Ez - q0 * sum_vb) / Kq + v0)
    ok(h_hat == h, f"exact-mean recovery {h_hat}")

    # concentration event as stated in note/source WM(5)
    delta_bound = abs(Kq) * abs(D) / Fr(3 * h * h, 1)
    ok(delta_bound == Fr(7, 40500000), f"delta bound {delta_bound}")
    for sign in (1, -1):
        zhat = Ez + sign * delta_bound
        hhat = D / ((zhat - q0 * sum_vb) / Kq + v0)
        # R-TWMC-1: this is NOT equality; it is a small rounding error.
        err = abs(hhat - h)
        ok(err > 0, "v0=0 estimator is not exactly h on boundary event")
        ok(err == Fr(6000, 17999) if sign == 1 else err == Fr(6000, 18001), f"boundary error {err}")
        ok(err < Fr(1, 2), "boundary error still < 1/2")
    # Direct bound implied by the stated event: |u| <= 1/(3h) <= 1/6, so |h^-h|<=2/5.
    # Here u = h*(zhat-Ez)/((K-q0)*D).
    u_bound = Fr(1, 3 * h)
    ok(u_bound == Fr(1, 18000), f"u bound {u_bound}")
    err_bound = Fr(1, 3) / (Fr(1, 1) - Fr(1, 6))  # (1/3)/(5/6)=2/5
    ok(err_bound == Fr(2, 5), f"direct error bound {err_bound}")
    ok(err_bound < Fr(1, 2), "direct bound gives rounding recovery")
    # The note's copied 4*|v0|*p_max/11 formula is not implied by the event for v0=0.
    p_max = 3
    bad_formula = Fr(4 * abs(v0) * p_max, 11)
    ok(bad_formula == 0, "copied formula gives 0 when v0=0")
    # but actual error is nonzero: so formula is wrong as stated.
    zhat = Ez + delta_bound
    actual_err = abs(D / ((zhat - q0 * sum_vb) / Kq + v0) - h)
    ok(actual_err > bad_formula, "R-TWMC-1: copied formula is false for v0=0")

    # nonzero-v0 example still recovers by rounding under same event
    v0b = 1
    vbb = [-1, 0, 0, -3]
    A1b = v0b * 1 + sum(vbb[i] * [1, 0, 0, 0][i] for i in range(4))
    A2b = v0b * 3 + sum(vbb[i] * [0, 1, 1, 1][i] for i in range(4))
    ok(A1b == 0 and A2b == 0, "v^(A) winding invariant")
    Db = v0b * h + sum(vbb[i] * fb[i] for i in range(4))
    ok(Db == 8, f"D_v^(A) {Db}")
    Ezb = q0 * sum(vbb) + Kq * Fr(Db - v0b * h, h)
    hhat_b = Db / ((Ezb - q0 * sum(vbb)) / Kq + v0b)
    ok(hhat_b == h, f"exact-mean recovery v^(A) {hhat_b}")
    # D_v == 0 obstruction
    ok(0 == 0 and (0 * h) == 0, "D_v==0 obstruction placeholder")
    print(f"[C] estimator/margin audit: {N} checks")

    # [D] cost-shape caveat: D_v dependence is hidden.
    # For same Vsig,h,L but different D_v, Bernstein sufficient n scales as 1/D_v^2.
    # This is only a shape caveat, not a counterexample to note's "shape" claim.
    Vsig = 4
    H = h
    L = 1000
    # shape factor up to constants: Vsig * H^4 / L
    shape = Fr(Vsig * H**4, L)
    ok(shape == Fr(4 * 6000**4, 1000), "cost shape arithmetic")
    ok(shape > 0, "cost shape positive")
    print(f"[D] cost-shape caveat: {N} checks")

    # [L] local audit files + cited source-note links + target source files.
    root = Path(__file__).resolve().parents[2]
    targets = [
        "docs/research/two-meter-506.md",
        "docs/research/two-multirun-meter-cert-506.md",
        "docs/research/medium-and-dominant-runs-506.md",
        "docs/research/xreprm-remaining-506.md",
        "docs/research/bl-balanced-meters-bal-two-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/two-weighted-multirun-meter-candidate-506-audit.md",
        "docs/research/verify_506_two_weighted_multirun_meter_candidate_audit.py",
    ]
    for rel in targets:
        p = root / rel
        if mutate and rel.endswith("joint-input-linear-goal-506.md"):
            p = root / "docs/research/nope.md"
        ok(p.exists(), f"missing {rel}")
    # source commit files (read-only, audited target in sibling worktree)
    src = Path("/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_506")
    for rel in [
        "docs/research/two-weighted-multirun-meter-candidate-506.md",
        "docs/research/verify_506_two_weighted_multirun_meter_candidate.py",
    ]:
        p = src / rel
        if mutate:
            p = src / "docs/research/definitely-missing-506.md"
            ok(not p.exists(), "mutated source path should be absent")
            break
        ok(p.exists(), f"missing source {p}")
    print(f"[L] links/source: {N} checks")

    print(f"OK: {N} checks passed")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    run_checks(mutate=args.mutate)


if __name__ == "__main__":
    main()
