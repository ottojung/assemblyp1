#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL34-506.

Finite exhaustive + Hoeffding-union extension of hL33 to all primitive spread
three-defect families at L=7,8,9,10.

hL33 certified the near-constant-filtered read mode for the primitive spread
three-defect classes at L=7,8 (all cyclic gaps >= 2).  This follow-up extends
the same exact exhaustive certificate to L=9,10.  The L=9 enumeration also
surfaces one spread-but-non-primitive class (gaps 3,3,3, period 3), which is
outside M2 scope (M2 requires primitive singleton own-length L-spectrum fibre
truths); the verifier reports and excludes it explicitly.

For every PRIMITIVE spread three-defect class at L=7,8,9,10, the source
rotation class is the unique kept maximizer of W_S (hence of P_S) among all
strings kept by the near-constant filter (distance > 1 from every constant).
A Hoeffding-union finite-sample bound is given.

Companion research note: spread-nearperiodic-hL34-506.md
Stdlib only; python3 -I; exact integer arithmetic for W/gamma_W;
floating point only for the displayed Hoeffding bound.

--mutate flips one assertion and exits 1.
"""

from __future__ import annotations

import argparse
import itertools
import math


Q = 4  # A=0, B=1, C=2, G=3
ALPH = range(Q)


def s_from_defects(L: int, defects: tuple[int, ...]) -> tuple[int, ...]:
    s = [0] * L
    for d in defects:
        s[d % L] = 1
    return tuple(s)


def W(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    L = len(s)
    pow57 = [57 ** k for k in range(L + 1)]
    total = 0
    for r in range(L):
        m = 0
        for j in range(L):
            if y[j] == s[(j + r) % L]:
                m += 1
        total += pow57[m]
    return total


def rotations(s: tuple[int, ...]) -> set[tuple[int, ...]]:
    L = len(s)
    return {tuple(s[(j + r) % L] for j in range(L)) for r in range(L)}


def is_near_constant(y: tuple[int, ...]) -> bool:
    L = len(y)
    counts = [0] * Q
    for c in y:
        counts[c] += 1
    return max(counts) >= L - 1


def is_primitive(s: tuple[int, ...]) -> bool:
    return len(rotations(s)) == len(s)


def spread_three_defect_classes(L: int) -> list[tuple[int, ...]]:
    """Canonical representatives of spread 3-defect classes up to rotation.

    Spread = all cyclic gaps between consecutive defects >= 2.
    Returns (defects, primitive) not filtered; caller decides.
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
    pow57 = [57 ** k for k in range(L + 1)]
    srots = [tuple(s[(j + r) % L] for j in range(L)) for r in range(L)]
    best = None
    best_y = None
    kept = 0
    nbad = 0
    for y in itertools.product(range(Q), repeat=L):
        if is_near_constant(y):
            continue
        if y in rots:
            continue
        kept += 1
        wy = 0
        for sr in srots:
            m = 0
            for j in range(L):
                if y[j] == sr[j]:
                    m += 1
            wy += pow57[m]
        if best is None or wy > best:
            best = wy
            best_y = y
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
    # exact kept-count formula: 4^L total minus 4 constant, minus 12L distance-1,
    # minus L source rotations (disjoint from near-constant for L>=5).
    assert kept == Q ** L - Q - 3 * Q * L - L
    return {
        "L": L,
        "defects": defects,
        "Ws": Ws,
        "bestKept": best,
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
    # Expected primitive spread 3-defect class counts (up to rotation).
    expected_prim = {7: 1, 8: 2, 9: 3, 10: 5}
    # L=9 has one extra spread-but-non-primitive class (3,3,3 gaps, period 3).
    for L in (7, 8, 9, 10):
        classes = spread_three_defect_classes(L)
        prim = [d for d in classes if is_primitive(s_from_defects(L, d))]
        nonprim = [d for d in classes if not is_primitive(s_from_defects(L, d))]
        assert len(prim) == expected_prim[L], (L, prim)
        if L == 9:
            assert len(nonprim) == 1
            # explicit: (2,5,8) has gaps 3,3,3 and period 3
            d = nonprim[0]
            s = s_from_defects(L, d)
            assert len(rotations(s)) == 3
        else:
            assert len(nonprim) == 0
        for defects in prim:
            r = exhaustive_certificate(L, defects)
            assert r["nbad"] == 0, r
            assert r["bound"] < 1 / 8, r
            assert r["boundPrev"] >= 1 / 8 - 1e-12, r
            results.append(r)
            print(
                f"L={L} defects={defects} Ws={r['Ws']} bestKept={r['bestKept']} "
                f"gapW={r['gapW']} Mkept={r['Mkept']} n={r['n']} bound={r['bound']:.12g}"
            )
    return results


def check_hL32_witness_not_spread() -> None:
    # Sanity: the hL32 adjacent family is NOT spread.
    for L in (7, 8, 9, 10):
        s = tuple([0] * (L - 3) + [1, 1, 1])
        defects = tuple(i for i, c in enumerate(s) if c == 1)
        has_adjacent = any(
            min((defects[(i + 1) % 3] - defects[i]) % L, (defects[i] - defects[(i + 1) % 3]) % L) < 2
            for i in range(3)
        )
        assert has_adjacent, (L, defects)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_hL32_witness_not_spread()
    results = check_small_L()

    if args.mutate:
        r = results[0]
        assert r["nbad"] > 0, "mutated: claimed a kept non-rotation beats source"

    print("verify_506_spread_nearperiodic_hL34: OK")
    print("  certified near-constant-filtered read mode for primitive spread 3-defect")
    print("  families at L=7,8,9,10 (finite exhaustive + Hoeffding-union).")
    print("  (L=9 non-primitive spread class (3,3,3) excluded as out of M2 scope.)")


if __name__ == "__main__":
    main()
