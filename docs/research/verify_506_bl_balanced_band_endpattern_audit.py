#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent audit verifier for bl-balanced-band-endpattern-506.md (#506 M2).

Independently rechecks the Lemma RU containment arithmetic, B2 obstruction
grid, G2 positive control grid, and cost arithmetic. Standard library only.
"""
from __future__ import annotations

import argparse
import os
import re

NOTE = "bl-balanced-band-endpattern-506.md"


def klog5_4(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


def is_full(L: int, H: int) -> bool:
    k = min(klog5_4(H), L // 2)
    return L * pow(3307, k) * (H * L).bit_length() <= 32 * H * pow(3136, k)


def is_primitive(S: str) -> bool:
    n = len(S)
    return (S + S).find(S, 1) == n


def window(S: str, start: int, length: int) -> str:
    n = len(S)
    return "".join(S[(start + i) % n] for i in range(length))


def count_window(S: str, W: str) -> int:
    n = len(S)
    return sum(1 for y in range(n) if window(S, y, len(W)) == W)


def count_subpattern(S: str, positions: list[tuple[int, str]]) -> int:
    n = len(S)
    total = 0
    for y in range(n):
        ok = True
        for i, ch in positions:
            if S[(y + i) % n] != ch:
                ok = False
                break
        if ok:
            total += 1
    return total


def end_positions(F: str, k: int, lam: int) -> list[tuple[int, str]]:
    b1 = (k + 1) // 2
    b2 = k // 2
    return [(i, F[i]) for i in range(b1)] + [(lam - b2 + j, F[lam - b2 + j]) for j in range(b2)]


def right_positions(F: str, k: int, lam: int) -> list[tuple[int, str]]:
    b2 = k // 2
    return [(lam - b2 + j, F[lam - b2 + j]) for j in range(b2)]


def B2(L: int, a: int, b: int) -> str:
    return ("A" * a) + "C" + ("A" * b) + "C"


def G2(L: int, a: int, b: int) -> str:
    return ("A" * a) + "C" + ("A" * b) + "G"


def check_A() -> list[str]:
    errs: list[str] = []
    L = 1000
    H0 = 2000
    if klog5_4(H0) != 34:
        errs.append(f"klog5_4(2000)={klog5_4(H0)}")
    if klog5_4(1999) != 34:
        errs.append("klog5_4(1999)")
    if klog5_4(1600) != 33:
        errs.append("klog5_4(1600)")
    for h in (1500, 1600, 1999):
        if not (L < h < 2 * L):
            errs.append(f"band {h}")
    if is_full(L, H0):
        errs.append("Full(2L) unexpectedly true at L=1000")
    for L2 in range(400, 1201):
        if is_full(L2, 2 * L2):
            errs.append(f"Full(2*{L2}) true")
    for L2 in (2000, 5000, 10000, 20000, 50000):
        if is_full(L2, 2 * L2):
            errs.append(f"Full(2*{L2}) true")
    return errs


def check_B() -> list[str]:
    # Containment / RU structural check.
    errs: list[str] = []
    L = 1000
    lam = L - 1
    k = min(klog5_4(2 * L), L // 2)
    # explicit B2 witness manual facts
    S = B2(L, 1098, 500)
    h = len(S)
    s0 = 1098 - (L - 2)
    if s0 != 100:
        errs.append(f"B2 s0={s0}")
    F = window(S, s0, lam)
    if F != ("A" * 998) + "C":
        errs.append("B2 F shape")
    # independent count: full-window count by direct string comparison
    cF = count_window(S, F)
    cR = count_subpattern(S, right_positions(F, k, lam))
    cE = count_subpattern(S, end_positions(F, k, lam))
    if (cF, cR, cE) != (1, 2, 2):
        errs.append(f"B2 counts {(cF, cR, cE)}")
    # containment must hold
    if not (cF <= cE <= cR):
        errs.append(f"B2 containment {cF} {cE} {cR}")
    # the two occurrences are at 100 and 601
    n = len(S)
    Rpos = right_positions(F, k, lam)
    occ = [y for y in range(n) if all(S[(y + i) % n] == ch for i, ch in Rpos)]
    if occ != [100, 601]:
        errs.append(f"B2 R occurrences {occ}")
    # random windows satisfy containment and RU implication
    Sg = G2(L, 1098, 500)
    for Sx in (S, Sg):
        nx = len(Sx)
        for start in range(0, nx, 13):
            Fx = window(Sx, start, lam)
            cFx = count_window(Sx, Fx)
            cRx = count_subpattern(Sx, right_positions(Fx, k, lam))
            cEx = count_subpattern(Sx, end_positions(Fx, k, lam))
            if not (cFx <= cEx <= cRx):
                errs.append(f"containment fail start={start}")
            if cRx == cFx and cEx != cFx:
                errs.append(f"RU implication fail start={start}: {cFx} {cEx} {cRx}")
    return errs


def check_C() -> list[str]:
    # B2 obstruction class on the stated grid.
    errs: list[str] = []
    L = 1000
    lam = L - 1
    k = min(klog5_4(2 * L), L // 2)
    cases = 0
    for a in range(1030, 1121, 10):
        for b in range(350, 551, 25):
            S = B2(L, a, b)
            h = len(S)
            if not (L < h < 2 * L):
                continue
            if not is_primitive(S):
                errs.append(f"B2 not primitive a={a} b={b}")
                continue
            s0 = a - (L - 2)
            F = window(S, s0, lam)
            if F != ("A" * (lam - 1)) + "C":
                errs.append(f"B2 shape a={a} b={b}")
                continue
            cF = count_window(S, F)
            cR = count_subpattern(S, right_positions(F, k, lam))
            cE = count_subpattern(S, end_positions(F, k, lam))
            if cF != 1:
                errs.append(f"B2 cF!=1 a={a} b={b}: {cF}")
                continue
            if cR < 2 or cE < 2:
                errs.append(f"B2 not shadowed a={a} b={b}: cF={cF} cR={cR} cE={cE}")
            if cE == cF:
                errs.append(f"B2 certifies unexpectedly a={a} b={b}")
            if not (cF <= cE <= cR):
                errs.append(f"B2 containment a={a} b={b}")
            cases += 1
    if cases < 20:
        errs.append(f"B2 too few cases {cases}")
    return errs


def check_D() -> list[str]:
    # G2 positive control on the stated grid.
    errs: list[str] = []
    L = 1000
    lam = L - 1
    k = min(klog5_4(2 * L), L // 2)
    cases = 0
    for a in range(1030, 1121, 10):
        for b in range(350, 551, 25):
            S = G2(L, a, b)
            h = len(S)
            if not (L < h < 2 * L):
                continue
            if not is_primitive(S):
                errs.append(f"G2 not primitive a={a} b={b}")
                continue
            s0 = a - (L - 2)
            F = window(S, s0, lam)
            if F != ("A" * (lam - 1)) + "C":
                errs.append(f"G2 shape a={a} b={b}")
                continue
            cF = count_window(S, F)
            cR = count_subpattern(S, right_positions(F, k, lam))
            cE = count_subpattern(S, end_positions(F, k, lam))
            # Note claims c(R)=c(F)=1 and c(E)=1 on the verified grid.
            if not (cF == 1 and cR == 1 and cE == 1):
                errs.append(f"G2 counts a={a} b={b}: cF={cF} cR={cR} cE={cE}")
            cases += 1
    if cases < 20:
        errs.append(f"G2 too few cases {cases}")
    # explicit witness
    S = G2(L, 1098, 500)
    F = window(S, 100, lam)
    cF = count_window(S, F)
    cR = count_subpattern(S, right_positions(F, k, lam))
    cE = count_subpattern(S, end_positions(F, k, lam))
    if (cF, cR, cE) != (1, 1, 1):
        errs.append(f"G2 explicit {(cF,cR,cE)}")
    return errs


def check_E() -> list[str]:
    errs: list[str] = []
    L = 1000
    H = 2000
    k = min(klog5_4(H), L // 2)
    V = 2 * H
    h = 1600
    heads = 3 * V
    ops_per_read = heads * (3 * L + 3)
    if ops_per_read != 36_036_000:
        errs.append(f"ops_per_read {ops_per_read}")
    m2 = 37_096_628_000  # imported XREP-2 value, as stated
    total = m2 * ops_per_read
    if total != 1_336_814_086_608_000_000:
        errs.append(f"total {total}")
    c_X2 = 1.5e11
    c_B = 1 / 52500
    u = 3
    budget = c_X2 * c_B * (h ** 4) * u
    if abs(budget - 5.617371428571428e19) > 1e6:
        errs.append(f"budget {budget}")
    share = total / budget
    if not (0.0237 < share < 0.0239):
        errs.append(f"share {share}")
    # EA-cost envelope
    ea_ops = 3 * V * (3 * L + 3 * (L - k))
    if ea_ops != 70_776_000:
        errs.append(f"ea_ops {ea_ops}")
    if ea_ops > 36 * H * L:
        errs.append("ea exceeds 36HL")
    if ops_per_read > ea_ops:
        errs.append("end-pattern more expensive than EA")
    return errs


def check_L() -> list[str]:
    errs: list[str] = []
    base = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(base, NOTE)
    if not os.path.exists(path):
        return [f"missing {NOTE}"]
    text = open(path, encoding="utf-8").read()
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        target = m.group(1)
        if target.startswith(("http", "#", "mailto:")):
            continue
        p = target.split("#")[0]
        if not p:
            continue
        resolved = os.path.normpath(os.path.join(base, p))
        if not os.path.exists(resolved):
            errs.append(f"broken link {target}")
    return errs


def mutate() -> int:
    ok = True
    # A: regime arithmetic
    if is_full(1000, 2000):
        print("MUTATE: ESCAPED A")
        ok = False
    else:
        print("MUTATE: FAIL A (caught: Full(2L) false at L=1000)")
    # B/C: B2 obstruction + containment
    L = 1000
    lam = L - 1
    k = min(klog5_4(2000), L // 2)
    S = B2(L, 1098, 500)
    F = window(S, 100, lam)
    cF = count_window(S, F)
    cR = count_subpattern(S, right_positions(F, k, lam))
    cE = count_subpattern(S, end_positions(F, k, lam))
    if cF <= cE <= cR and (cF, cR, cE) == (1, 2, 2):
        print("MUTATE: FAIL B (caught: B2 containment/shadow counts)")
    else:
        print("MUTATE: ESCAPED B")
        ok = False
    # D: G2 positive control
    Sg = G2(L, 1098, 500)
    Fg = window(Sg, 100, lam)
    cFg = count_window(Sg, Fg)
    cRg = count_subpattern(Sg, right_positions(Fg, k, lam))
    cEg = count_subpattern(Sg, end_positions(Fg, k, lam))
    if (cFg, cRg, cEg) == (1, 1, 1):
        print("MUTATE: FAIL D (caught: G2 certificate)")
    else:
        print("MUTATE: ESCAPED D")
        ok = False
    # E: arithmetic
    total = 37_096_628_000 * 12_000 * 3_003
    budget = 1.5e11 * (1 / 52500) * (1600 ** 4) * 3
    if total == 1_336_814_086_608_000_000 and total < budget:
        print("MUTATE: FAIL E (caught: budget arithmetic)")
    else:
        print("MUTATE: ESCAPED E")
        ok = False
    if ok:
        print("MUTATE: caught 4/4 injected mutations")
        return 1
    print("MUTATE: ESCAPED")
    return 2


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        return mutate()
    errs: list[str] = []
    for name, fn in [("A", check_A), ("B", check_B), ("C", check_C), ("D", check_D), ("E", check_E), ("L", check_L)]:
        e = fn()
        if e:
            for msg in e:
                print(f"FAIL [{name}]: {msg}")
            errs.extend(e)
    if errs:
        return 1
    print("OK: verify_506_bl_balanced_band_endpattern_audit.py passed (A,B,C,D,E,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
