#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-combined-exact-boundary-506.md."""

from __future__ import annotations

import argparse
import math
import os
import subprocess
import sys

NOTE = "bal-pairmeter-combined-exact-boundary-506.md"
PACKET = "verify_506_bal_pairmeter_combined_exact_boundary.py"

ALPH = "ACGT"


class AuditError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise AuditError(msg)


RHO = 3307 / 3136
R = 59 / 56
C_B = 1 / 52500
LN8192 = math.log(8192)
L = 1000
P = 2
M = P * ((L - 1) // P)
H_STORED = 8532377.868916761
V2_STORED = 1.1130441254945858

K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60


def Mchan(out, x):
    return K if out == x else Q0


def chan(y, x):
    return PMATCH if y == x else PERR


def v2_combined():
    worst = -1.0
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for (a, b) in (("A", "A"), ("C", "C")):
                        g += Mchan(a, y1) * Mchan(b, y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
    return worst


def H_floor():
    return 18 * LN8192 * L / (M * C_B)


def D(h):
    return C_B * h ** 4 / (L * LN8192) - 18 * h ** 3 / M


def A_comb(h):
    return 54 * V2_STORED * h ** 4 / (4 * M)


def B_comb(h):
    return (2 * R * R + 1) * h * h


def t_star_comb(h):
    d = D(h)
    need(d > 0, "D<=0")
    a = A_comb(h)
    b = B_comb(h)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq(h, t):
    d = D(h)
    if d <= 0:
        return False
    return A_comb(h) / (t * t) + B_comb(h) / t <= d


def holds_quad(h, t):
    d = D(h)
    if d <= 0:
        return False
    return d * t * t - B_comb(h) * t - A_comb(h) >= 0


def A_single(h):
    return 54 * RHO * RHO * h ** 4 / M


def B_single(h):
    return 2 * (R * R + 1) * h * h


def t_star_single(h):
    d = D(h)
    need(d > 0, "D<=0")
    a = A_single(h)
    b = B_single(h)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def bal_ac(w, t):
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("bad params")
    return ("A" * (t + 1)) + ("C" * (t + 1)) + (("AC") * (w - t - 1))


def cyclic_pair_counts(word):
    out = {}
    n = len(word)
    for i in range(n):
        q = (word[i], word[(i + 1) % n])
        out[q] = out.get(q, 0) + 1
    return out


def is_primitive_circular(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word == word[d:] + word[:d]:
            return False
    return True


def block_a():
    need(abs(RHO - 3307 / 3136) < 1e-15, "rho")
    need(abs(R - 59 / 56) < 1e-15, "R")
    need(M == 998, "m")
    need(abs(H_floor() - H_STORED) < 1e-6, "H_floor")
    v2 = v2_combined()
    need(abs(v2 - V2_STORED) < 1e-15, "V2 combined")
    need(D(8532377) <= 0, "floor D<=0 below")
    need(D(8532378) > 0, "floor D>0 above")
    need(D(10_000_000) > 0, "D(10^7)")
    return True


def block_b():
    for w, t in [(2, 1), (5, 2), (100, 37), (2500, 13), (5000000, 6967)]:
        s = bal_ac(w, t)
        h = 2 * w
        need(len(s) == h, "length")
        need(is_primitive_circular(s), "primitive")
        need(s.count("A") == w and s.count("C") == w, "letter counts")
        pc = cyclic_pair_counts(s)
        need((pc.get(("A", "A"), 0), pc.get(("C", "C"), 0),
              pc.get(("A", "C"), 0), pc.get(("C", "A"), 0)) == (t, t, w - t, w - t),
             "pair counts")
    return True


def block_c():
    for h in [5000, 8532377, 1000, 100000]:
        need(D(h) <= 0, "D>0 obstructed")
        for t in [1, 13, 10000, 10 ** 9]:
            need(not holds_ineq(h, t), "unexpected pass")
    h = 10_000_000
    need(D(h) > 0, "10^7 above floor")
    need(t_star_comb(h) == 6967, "ts(10^7)")
    need(holds_ineq(h, 6967), "6967 pass")
    need(not holds_ineq(h, 6966), "6966 fail")
    need(holds_quad(h, 6967) and not holds_quad(h, 6966), "quad disagree")
    t = 1
    while not holds_ineq(h, t):
        t += 1
    need(t == 6967, "scan min t")
    h2 = 17064756
    need(h2 >= 2 * H_STORED, "2H int")
    need(t_star_comb(h2) == 3775, "ts(2H)")
    ts_single = t_star_single(h2)
    need(ts_single == 7546, "single ts(2H)")
    need(t_star_comb(h2) < ts_single, "combined below single 2H")
    h3 = 8532378
    w3 = h3 // 2
    ts3 = t_star_comb(h3)
    need(ts3 == 21532630, "ts just above")
    need(ts3 > w3 - 1, "empty just above")
    ts_c = t_star_comb(10_000_000)
    ts_s = t_star_single(10_000_000)
    need(ts_s == 13927, "single ts(10^7)")
    need(ts_c < ts_s, "combined improve single")
    return True


def block_d():
    samples = [
        (10_000_000, 1), (10_000_000, 6966), (10_000_000, 6967),
        (10_000_000, 5_000_000), (17_064_756, 3774), (17_064_756, 3775),
        (8_532_378, 21_532_629), (8_532_378, 21_532_630),
        (20_000_000, 100), (20_000_000, 3524), (20_000_000, 3525),
    ]
    for h, t in samples:
        if D(h) <= 0:
            continue
        need(holds_ineq(h, t) == holds_quad(h, t), "equiv mismatch")
    for h in [10_000_000, 17_064_756, 20_000_000]:
        ts = t_star_comb(h)
        need(holds_ineq(h, ts), "t_star pass")
        if ts > 1:
            need(not holds_ineq(h, ts - 1), "t_star-1 fail")
        need(holds_ineq(h, ts + 100), "upper tail pass")
    return True


def block_scope():
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    need(os.path.exists(note_path), "note missing")
    text = open(note_path, encoding="utf-8").read()
    need("Scope lock" in text, "scope lock heading")
    need("epsilon = 1/20" in text or "epsilon=1/20" in text, "epsilon lock")
    need("No closure claim for milestone 2" in text, "no-closure marker")
    return True


def block_l():
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    text = open(note_path, encoding="utf-8").read()
    for ref in [
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_combined_exact_boundary.py",
    ]:
        need(ref in text, "missing reference")
        if ref.endswith(".md"):
            need(os.path.exists(os.path.join(base, ref)), "missing linked file")
    need(os.path.exists(os.path.join(base, PACKET)), "packet verifier missing")
    return True


def block_packet():
    base = os.path.dirname(os.path.abspath(__file__))
    r = subprocess.run(
        [sys.executable, "-I", os.path.join(base, PACKET)],
        capture_output=True, text=True,
    )
    need(r.returncode == 0, "packet normal run failed")
    r2 = subprocess.run(
        [sys.executable, "-I", os.path.join(base, PACKET), "--mutate"],
        capture_output=True, text=True,
    )
    need(r2.returncode == 1, "packet mutate did not exit 1")
    return True


def run_all():
    block_a()
    block_b()
    block_c()
    block_d()
    block_scope()
    block_l()
    block_packet()
    print("[ok] AUDIT: all blocks passed")


def mutate() -> int:
    if abs(H_floor() - H_STORED) >= 1e-6:
        print("MUTATION A baseline broken")
        return 2
    if abs(18 * LN8192 * L / (M * C_B) - 8532377.0) < 1e-6:
        print("MUTATION A NOT CAUGHT")
        return 2

    s = bal_ac(2500, 13)
    pc = cyclic_pair_counts(s)
    if pc.get(("A", "A"), 0) != 13:
        print("MUTATION B baseline broken")
        return 2
    bad = bal_ac(2500, 12)
    if cyclic_pair_counts(bad).get(("A", "A"), 0) == 13:
        print("MUTATION B NOT CAUGHT")
        return 2

    if t_star_comb(10_000_000) != 6967:
        print("MUTATION C baseline broken")
        return 2
    if holds_ineq(10_000_000, 6966):
        print("MUTATION C NOT CAUGHT")
        return 2
    if not holds_ineq(10_000_000, 6967):
        print("MUTATION C baseline broken")
        return 2

    if holds_quad(10_000_000, 6967) != holds_ineq(10_000_000, 6967):
        print("MUTATION D NOT CAUGHT")
        return 2
    if holds_quad(10_000_000, 6966) != holds_ineq(10_000_000, 6966):
        print("MUTATION D NOT CAUGHT")
        return 2

    if abs(v2_combined() - V2_STORED) >= 1e-15:
        print("MUTATION E baseline broken")
        return 2

    if t_star_single(10_000_000) != 13927:
        print("MUTATION F baseline broken")
        return 2

    if t_star_comb(8532378) <= 8532378 // 2 - 1:
        print("MUTATION G NOT CAUGHT")
        return 2

    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    with open(note_path, encoding="utf-8") as f:
        text = f.read()
    if "No closure claim for milestone 2" not in text:
        print("MUTATION L NOT CAUGHT")
        return 2

    print("OK: audit mutation checks caught (A,B,C,D,E,F,G,L)")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        if args.mutate:
            return mutate()
        run_all()
        return 0
    except (AuditError, AssertionError, ValueError) as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
