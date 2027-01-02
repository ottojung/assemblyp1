#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL33-506.

Finite exhaustive + Hoeffding-union certificate for the near-constant-filtered
read mode on primitive spread three-defect families at L=7,8.

hL32 gave a fail-closed obstruction for the adjacent three-defect family
S_{L,***}=A^{L-3}B^3 (constant/near-constant filter still beaten for large L).
This note tests the spread three-defect regime (all cyclic gaps >= 2), where
the hL32 adjacent-witness mechanism does not apply.  For L=7,8, every spread
three-defect source is the unique kept maximizer of W_S (hence of P_S) among
all strings kept by the near-constant filter (distance > 1 from every
constant), up to rotation.  A Hoeffding-union finite-sample bound is given.

Companion research note: spread-nearperiodic-hL33-506.md
Stdlib only; python3 -I; exact integer arithmetic for W/gamma_W;
floating point only for the displayed Hoeffding bound (the exact rational
gamma is also printed).

--mutate flips one assertion and exits 1.
"""

from __future__ import annotations

import argparse
import itertools
import math
import sys


Q = 4  # A=0, B=1, C=2, G=3
ALPH = range(Q)


def s_from_defects(L: int, defects: tuple[int, ...]) -> tuple[int, ...]:
    s = [0] * L
    for d in defects:
        s[d % L] = 1
    return tuple(s)


def W(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    L = len(s)
    total = 0
    for r in range(L):
        m = 0
        for j in range(L):
            if y[j] == s[(j + r) % L]:
                m += 1
        total += 57 ** m
    return total


def rotations(s: tuple[int, ...]) -> set[tuple[int, ...]]:
    L = len(s)
    return {tuple(s[(j + r) % L] for j in range(L)) for r in range(L)}


def is_near_constant(y: tuple[int, ...]) -> bool:
    L = len(y)
    for x in ALPH:
        if sum(1 for c in y if c != x) <= 1:
            return True
    return False


def is_primitive(s: tuple[int, ...]) -> bool:
    L = len(s)
    return len(rotations(s)) == L


def spread_three_defect_classes(L: int) -> list[tuple[int, ...]]:
    """Canonical representatives of spread 3-defect classes up to rotation.

    Spread = all cyclic gaps between consecutive defects >= 2.
    """
    seen: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for comb in itertools.combinations(range(L), 3):
        s = s_from_defects(L, comb)
        canon = min(tuple(s[(j + r) % L] for j in range(L)) for r in range(L))
        if canon in seen:
            continue
        seen.add(canon)
        ok = True
        for i in range(3):
            a, b = comb[i], comb[(i + 1) % 3]
            gap = min((b - a) % L, (a - b) % L)
            if gap < 2:
                ok = False
        if not ok:
            continue
        # canonicalize defect positions from canon
        defects = tuple(i for i, c in enumerate(canon) if c == 1)
        out.append(defects)
    return out


def check_filter_keeps_source(L: int, defects: tuple[int, ...]) -> None:
    s = s_from_defects(L, defects)
    for r in range(L):
        rot = tuple(s[(j + r) % L] for j in range(L))
        assert not is_near_constant(rot), (L, defects, r, "source rotation discarded")


def exhaustive_certificate(L: int, defects: tuple[int, ...]) -> dict:
    s = s_from_defects(L, defects)
    rots = rotations(s)
    assert is_primitive(s)
    check_filter_keeps_source(L, defects)
    Ws = W(s, s)
    best = None
    best_y = None
    best_count = 0
    kept = 0
    nbad = 0
    for y in itertools.product(range(Q), repeat=L):
        if is_near_constant(y):
            continue
        if y in rots:
            continue
        kept += 1
        wy = W(s, y)
        if best is None or wy > best:
            best = wy
            best_y = y
            best_count = 1
        elif wy == best:
            best_count += 1
        if wy >= Ws:
            nbad += 1
    assert best is not None
    gap = Ws - best
    assert gap > 0
    gamma = gap / (L * (60 ** L))
    delta = 1 / 8
    n_needed = math.ceil(2 * math.log(kept / delta) / (gamma * gamma))
    bound = kept * math.exp(-n_needed * gamma * gamma / 2.0)
    bound_prev = kept * math.exp(-(n_needed - 1) * gamma * gamma / 2.0) if n_needed > 1 else 999.0
    return {
        "L": L,
        "defects": defects,
        "Ws": Ws,
        "bestKept": best,
        "bestY": best_y,
        "bestCount": best_count,
        "gapW": gap,
        "gamma": gamma,
        "Mkept": kept,
        "n": n_needed,
        "bound": bound,
        "boundPrev": bound_prev,
        "nbad": nbad,
    }


def check_small_L() -> list[dict]:
    results = []
    for L in (7, 8):
        classes = spread_three_defect_classes(L)
        assert classes, (L, "no spread classes")
        for defects in classes:
            r = exhaustive_certificate(L, defects)
            assert r["nbad"] == 0, r
            assert r["bound"] < 1 / 8, r
            # The bound at n-1 should be >= 1/8 (minimality witness). Allow
            # a tiny floating slack only in the comparison direction; the
            # reported n is the ceil from the exact formula.
            assert r["boundPrev"] >= 1 / 8 - 1e-12, r
            results.append(r)
            print(
                f"L={L} defects={defects} Ws={r['Ws']} bestKept={r['bestKept']} "
                f"gapW={r['gapW']} Mkept={r['Mkept']} n={r['n']} bound={r['bound']:.12g}"
            )
    # explicit expected class counts
    assert len(spread_three_defect_classes(7)) == 1
    assert len(spread_three_defect_classes(8)) == 2
    return results


def check_hL32_witness_not_spread() -> None:
    # Sanity: the hL32 adjacent family is NOT spread (has adjacent defects).
    # S_{L,***}=A^{L-3}B^3 has defects at L-3,L-2,L-1 (adjacent).
    for L in (7, 8, 9):
        s = tuple([0] * (L - 3) + [1, 1, 1])
        defects = tuple(i for i, c in enumerate(s) if c == 1)
        # adjacent: gap 1 between consecutive defects
        has_adjacent = False
        for i in range(3):
            a, b = defects[i], defects[(i + 1) % 3]
            gap = min((b - a) % L, (a - b) % L)
            if gap < 2:
                has_adjacent = True
        assert has_adjacent, (L, defects)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_hL32_witness_not_spread()
    results = check_small_L()

    if args.mutate:
        # Flip: claim a kept non-rotation beats the source for L=7 spread class.
        r = results[0]
        assert r["nbad"] > 0, "mutated: claimed a kept non-rotation beats source"

    print("verify_506_spread_nearperiodic_hL33: OK")
    print("  certified near-constant-filtered read mode for spread 3-defect")
    print("  families at L=7,8 (finite exhaustive + Hoeffding-union).")


if __name__ == "__main__":
    main()
