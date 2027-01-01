#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary33-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary33-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


# ---------------------------------------------------------------------------
# Channel V2 finite evaluation (same finite channel as bal-meter/PM notes)
# ---------------------------------------------------------------------------

K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> tuple[float, tuple[str, str]]:
    worst = -1.0
    worst_r = ("", "")
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for q in Qpairs:
                        g += M(q[0], y1) * M(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
                worst_r = (r1, r2)
    return worst, worst_r


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    v2 = {}
    for name, pairs in [
        ("AA", ["AA"]),
        ("CC", ["CC"]),
        ("AC", ["AC"]),
        ("CA", ["CA"]),
        ("AA,CC", ["AA", "CC"]),
        ("AC,CA", ["AC", "CA"]),
        ("AA,AC", ["AA", "AC"]),
        ("AA,CA", ["AA", "CA"]),
        ("CC,AC", ["CC", "AC"]),
        ("CC,CA", ["CC", "CA"]),
        ("AA,CC,AC", ["AA", "CC", "AC"]),
        ("AA,CC,CA", ["AA", "CC", "CA"]),
        ("AA,AC,CA", ["AA", "AC", "CA"]),
        ("CC,AC,CA", ["CC", "AC", "CA"]),
        ("ALL", ["AA", "CC", "AC", "CA"]),
    ]:
        v2[name], _ = v2_for_set(pairs)
    return {"rho": rho, "R": R, "c_B": c_B, "ln8192": ln8192, "L": L, "p": p, "m": m, "v2": v2}


# ---------------------------------------------------------------------------
# BAL P=AC class helpers (Lemma BAL-PAC-EXH)
# ---------------------------------------------------------------------------

PAIRS = ["AA", "AC", "CA", "CC"]


def class_counts(w: int, t: int) -> dict[str, int]:
    # whole BAL P=AC class: f_AA=f_CC=t, f_AC=f_CA=w-t, h=2w
    return {"AA": t, "CC": t, "AC": w - t, "CA": w - t}


def n_q(q: str) -> int:
    # run word P=AC: AC,CA appear once per period; AA,CC absent
    return 1 if q in ("AC", "CA") else 0


def delta_Q(pairs: list[str], w: int, t: int, p: int = 2) -> tuple[int, int, int]:
    h = 2 * w
    f = sum(class_counts(w, t)[q] for q in pairs)
    n = sum(n_q(q) for q in pairs)
    delta = p * f - n * h
    return f, n, delta


# ---------------------------------------------------------------------------
# [A] constants / V2
# ---------------------------------------------------------------------------


def check_a(c: dict, mutate: str | None) -> None:
    if c["p"] != 2:
        fail("A", "p")
    if c["L"] != 1000:
        fail("A", "L")
    if c["m"] != 998:
        fail("A", "m!=998")
    if not (1.1120 < c["v2"]["AC"] < 1.1121):
        fail("A", f"V2(AC) unexpected {c['v2']['AC']}")
    if not (1.1120 < c["v2"]["CA"] < 1.1121):
        fail("A", f"V2(CA) unexpected {c['v2']['CA']}")
    if not (1.1120 < c["v2"]["AA"] < 1.1121):
        fail("A", f"V2(AA) unexpected {c['v2']['AA']}")
    if not (1.1120 < c["v2"]["CC"] < 1.1121):
        fail("A", f"V2(CC) unexpected {c['v2']['CC']}")
    # mixed channels are non-degenerate (finite, positive)
    for name in ["AA,AC", "AA,CA", "CC,AC", "CC,CA"]:
        v = c["v2"][name]
        if not (0.5 < v < 5.0):
            fail("A", f"V2({name}) degenerate/unexpected {v}")
    # 3-pair and full
    for name in ["AA,CC,AC", "AA,CC,CA", "AA,AC,CA", "CC,AC,CA", "ALL"]:
        v = c["v2"][name]
        if not (0.0 < v < 10.0):
            fail("A", f"V2({name}) unexpected {v}")
    # sanity: V2(AA,CC) and V2(AC,CA) positive
    if not (c["v2"]["AA,CC"] > 0 and c["v2"]["AC,CA"] > 0):
        fail("A", "combined channel V2")
    if mutate == "a":
        if not (c["v2"]["AA,AC"] < 0):  # false
            fail("A", "mutated")
    ok("A: constants and finite V2 evaluations (singletons + mixed + 3-pair + full)")


# ---------------------------------------------------------------------------
# [B] class identities and complete 2-pair table
# ---------------------------------------------------------------------------


def check_b(c: dict, mutate: str | None) -> None:
    p = c["p"]
    samples = [
        (2, 1),
        (3, 1),
        (3, 2),
        (5, 1),
        (5, 2),
        (5, 4),
        (10, 3),
        (100, 1),
        (100, 50),
        (100, 99),
        (5_000_000, 1),
        (5_000_000, 3022),
        (5_000_000, 4_999_999),
        (1065548, 1065547),
    ]
    for w, t in samples:
        h = 2 * w
        if not (w >= 2 and 1 <= t <= w - 1):
            fail("B", f"bad sample {w,t}")
        counts = class_counts(w, t)
        # BAL-PAC-EXH identities
        if counts["AA"] != t or counts["CC"] != t:
            fail("B", "AA/CC!=t")
        if counts["AC"] != w - t or counts["CA"] != w - t:
            fail("B", "AC/CA!=w-t")
        if sum(counts.values()) != h:
            fail("B", "sum!=h")
        if counts["AA"] + counts["AC"] != w:
            fail("B", "f_A!=w")
        if counts["CC"] + counts["CA"] != w:
            fail("B", "f_C!=w")
        # n_Q values
        if n_q("AA") != 0 or n_q("CC") != 0 or n_q("AC") != 1 or n_q("CA") != 1:
            fail("B", "n_q")

        # 2-pair table
        f, n, d = delta_Q(["AA", "CC"], w, t, p)
        if (f, n, d) != (2 * t, 0, 4 * t):
            fail("B", f"AA,CC at {w,t}")
        f, n, d = delta_Q(["AC", "CA"], w, t, p)
        if (f, n, d) != (h - 2 * t, 2, -4 * t):
            fail("B", f"AC,CA at {w,t}")
        for qset in (["AA", "AC"], ["AA", "CA"], ["CC", "AC"], ["CC", "CA"]):
            f, n, d = delta_Q(qset, w, t, p)
            if (f, n, d) != (w, 1, 0):
                fail("B", f"mixed {qset} at {w,t}: {(f,n,d)}")
    if mutate == "b":
        f, n, d = delta_Q(["AA", "AC"], 5, 2, p)
        if (f, n, d) != (5, 1, 1):  # false
            fail("B", "mutated")
    ok("B: whole-class BAL-PAC identities + complete 2-pair delta table (sampled)")


# ---------------------------------------------------------------------------
# [C] mixed obstruction and non-mixed nonzero deltas
# ---------------------------------------------------------------------------


def check_c(c: dict, mutate: str | None) -> None:
    p = c["p"]
    mixed = [["AA", "AC"], ["AA", "CA"], ["CC", "AC"], ["CC", "CA"]]
    nonmixed = [["AA", "CC"], ["AC", "CA"]]
    for w, t in [(2, 1), (5, 2), (100, 37), (5_000_000, 3022), (1065548, 7)]:
        h = 2 * w
        for qset in mixed:
            f, n, d = delta_Q(qset, w, t, p)
            # delta obstruction
            if d != 0:
                fail("C", f"mixed delta nonzero {qset} {w,t}")
            if n == 0:
                fail("C", f"mixed n_Q==0 {qset} {w,t}")
            # mean equals pure-periodic mean n_Q/p
            mean = f / h
            pure_mean = n / p
            if abs(mean - pure_mean) > 1e-15:
                fail("C", f"mean mismatch {qset} {w,t}: {mean} {pure_mean}")
            if abs(mean - 0.5) > 1e-15:
                fail("C", f"mean not 1/2 {qset} {w,t}")
            # route-A inapplicable, route-D inapplicable
            route_a = (n == 0)
            route_d = (d != 0)
            if route_a or route_d:
                fail("C", f"mixed should be obstructed {qset} {w,t}")
        for qset in nonmixed:
            f, n, d = delta_Q(qset, w, t, p)
            if d == 0:
                fail("C", f"nonmixed delta zero {qset} {w,t}")
            if abs(d) != 4 * t:
                fail("C", f"nonmixed delta magnitude {qset} {w,t}")
    # explicit witness
    w, t = 5_000_000, 3022
    f, n, d = delta_Q(["AA", "AC"], w, t, p)
    if (f, n, d) != (5_000_000, 1, 0):
        fail("C", f"explicit witness bad {(f,n,d)}")
    _, _, d_aacc = delta_Q(["AA", "CC"], w, t, p)
    _, _, d_acca = delta_Q(["AC", "CA"], w, t, p)
    if d_aacc != 12088 or d_acca != -12088:
        fail("C", f"explicit nonmixed {d_aacc} {d_acca}")
    if mutate == "c":
        f, n, d = delta_Q(["AA", "AC"], 10, 3, p)
        if d != 1:
            fail("C", "mutated")
    ok("C: mixed 2-pair delta obstruction + explicit witness + nonmixed nonzero deltas")


# ---------------------------------------------------------------------------
# [D] 3-pair / 4-pair
# ---------------------------------------------------------------------------


def check_d(c: dict, mutate: str | None) -> None:
    p = c["p"]
    samples = [(2, 1), (5, 2), (100, 37), (5_000_000, 3022)]
    for w, t in samples:
        h = 2 * w
        f, n, d = delta_Q(["AA", "CC", "AC"], w, t, p)
        if (f, n, d) != (w + t, 1, 2 * t):
            fail("D", f"AA,CC,AC {w,t}")
        f, n, d = delta_Q(["AA", "CC", "CA"], w, t, p)
        if (f, n, d) != (w + t, 1, 2 * t):
            fail("D", f"AA,CC,CA {w,t}")
        f, n, d = delta_Q(["AA", "AC", "CA"], w, t, p)
        if (f, n, d) != (h - t, 2, -2 * t):
            fail("D", f"AA,AC,CA {w,t}")
        f, n, d = delta_Q(["CC", "AC", "CA"], w, t, p)
        if (f, n, d) != (h - t, 2, -2 * t):
            fail("D", f"CC,AC,CA {w,t}")
        f, n, d = delta_Q(["AA", "CC", "AC", "CA"], w, t, p)
        if (f, n, d) != (h, 2, 0):
            fail("D", f"ALL {w,t}")
        # 3-pair nonzero
        for qset in [["AA", "CC", "AC"], ["AA", "CC", "CA"], ["AA", "AC", "CA"], ["CC", "AC", "CA"]]:
            _, _, d = delta_Q(qset, w, t, p)
            if d == 0:
                fail("D", f"3-pair delta zero {qset}")
    if mutate == "d":
        _, _, d = delta_Q(["AA", "CC", "AC"], 5, 2, p)
        if d != 99:
            fail("D", "mutated")
    ok("D: 3-pair/4-pair delta table (3-pair nonzero, full zero)")


# ---------------------------------------------------------------------------
# [L] links / markers
# ---------------------------------------------------------------------------


def check_links(c: dict, mutate: str | None) -> None:
    base = os.path.dirname(__file__)
    for rel in [
        NOTE,
        "bal-pairmeter-boundary32-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary30-506.md",
        "bal-pairmeter-boundary29-506.md",
        "bal-pairmeter-routeD-exact-boundary-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        path = os.path.join(base, rel)
        if not os.path.exists(path):
            fail("L", f"missing {rel}")
    note = open(os.path.join(base, NOTE), encoding="utf-8").read()
    for marker in [
        "No closure claim for milestone 2",
        "delta_Q=0",
        "FAIL-CLOSED",
        "Lemma PM route A fails",
        "Lemma PM route D fails",
        "{AA,AC}",
        "{AA,CA}",
        "{CC,AC}",
        "{CC,CA}",
        "12088",
    ]:
        if marker not in note:
            fail("L", f"missing marker: {marker}")
    if mutate == "l":
        if "NOT PRESENT" not in note:
            fail("L", "mutated")
    ok("L: local links and no-closure / obstruction markers present")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", choices=["a", "b", "c", "d", "l"], default=None)
    args = ap.parse_args()
    c = constants()
    check_a(c, args.mutate)
    check_b(c, args.mutate)
    check_c(c, args.mutate)
    check_d(c, args.mutate)
    check_links(c, args.mutate)
    print("verify_506_bal_pairmeter_boundary33: PASS")


if __name__ == "__main__":
    main()
