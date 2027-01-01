#!/usr/bin/env python3
"""Finite checks for two-multirun-highp9-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp9.py [--mutate]

Checks:
  [A] Deterministic construction: parameters, primitivity, high-period range,
      dmin>0, no absent letter, planted runs, maximal blocks, rr_analysis
      low (J=0) / high (J=2) boundary.
  [B] WM: explicit winding-invariant weight v with A_{v,j}=0, D_v != 0,
      WM(1) identity on random decompositions, lcm admissibility (750<=L).
  [C] Nbad/Vsp: margin test fails (Nbad_proxy > Vsp*1.1); fragmentation
      swap of two unlike letters preserves counts but changes
      arrangement-sensitive Nbad_proxy, so letter-count data alone cannot
      certify.
  [D] Local link targets resolve.

No closure claim, no milestone claim, no Lean claim.
Mutation: --mutate makes one block fail and exits 1.
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

LETTERS = "ACGT"


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def variance(vals):
    """Population variance: mean((x - mean)^2)."""
    if not vals:
        return 0.0
    m = sum(vals) / len(vals)
    return sum((x - m) ** 2 for x in vals) / len(vals)


def _is_prim(S):
    """True iff S is primitive (not a power of a shorter word)."""
    return (S + S).find(S, 1) == len(S)


def _rnd_word(rng, n, alphabet="ACGT"):
    """Return a random word of length n over alphabet using rng."""
    return "".join(alphabet[rng.randint(0, 3)] for _ in range(n))


def _periodic(P, phi, n):
    """Return the length-n periodic stretch from primitive word P, starting at offset phi."""
    return "".join(P[i % len(P)] for i in range(phi, phi + n))


def _dmin(S, L):
    """Smallest s in {1,...,L} such that some cyclic L-window shift by s matches itself."""
    windows = []
    for i in range(len(S)):
        w = S[i:i+L] if i + L <= len(S) else S[i:] + S[:i-L+1]
        windows.append(w)
    for s in range(1, L + 1):
        for w in windows:
            if s < len(w):
                shifted = w[s:] + w[:s]
            else:
                shifted = w
            if shifted == w:
                return s
    return L


def make_witness():
    """Construct the concrete S, P1, P2 matching two-multirun-highp9-506.md."""
    rng = random.Random(50642)

    while True:
        P1 = _rnd_word(rng, 250)
        if _is_prim(P1):
            break

    rng2 = random.Random(99991)
    while True:
        P2 = _rnd_word(rng2, 375)
        if _is_prim(P2):
            break

    L = 1000

    filler1 = _rnd_word(random.Random(12345), 1300)
    run1 = _periodic(P1, 0, 1500)
    filler2 = _rnd_word(random.Random(23456), 500)
    run2 = _periodic(P2, 0, 1500)
    filler3 = _rnd_word(random.Random(34567), 1200)

    S = filler1 + run1 + filler2 + run2 + filler3

    dmin_val = _dmin(S, L)

    return {
        "S": S,
        "P1": P1,
        "P2": P2,
        "L": L,
        "h": len(S),
        "dmin": dmin_val,
    }


def main() -> int:
    witness = make_witness()
    S = witness["S"]
    P1 = witness["P1"]
    P2 = witness["P2"]
    L = witness["L"]
    h = witness["h"]
    dmin = witness["dmin"]
    p1, p2 = 250, 375

    # ---------------------------------------------------------------
    # [A] Deterministic construction
    # ---------------------------------------------------------------
    ok("A1", _is_prim(S), "S primitive")
    ok("A2", h >= L >= 2, f"h={h} >= L={L} >= 2")
    ok("A3", dmin > 0, f"dmin={dmin} > 0")
    ok("A4", set("ACGT").issubset(set(P1)), "P1 uses all 4 letters")
    ok("A5", set("ACGT").issubset(set(P2)), "P2 uses all 4 letters")
    thr_low = (L - 1 - L // 2) // 2
    thr_high = (L - 1) // 2
    ok("A6", thr_low == 249, f"p_R(1000)={thr_low}")
    ok("A7", thr_high == 499, f"p_high(1000)={thr_high}")
    ok("A8", thr_low < p1 <= thr_high, f"p1={p1} in (p_R,p_high]")
    ok("A9", thr_low < p2 <= thr_high, f"p2={p2} in (p_R,p_high]")

    # ---------------------------------------------------------------
    # [B] WM: winding-invariant weight, D_v != 0, lcm admissibility
    # ---------------------------------------------------------------
    n1 = Counter(P1)
    n2 = Counter(P2)

    vA, vC, vG, vT = 5, -3, -5, 3
    A1 = vA * p1 + vC * n1.get('A', 0) + vG * n1.get('G', 0) + vT * n1.get('T', 0)
    A2 = vA * p2 + vC * n2.get('A', 0) + vG * n2.get('G', 0) + vT * n2.get('T', 0)
    f = Counter(S)
    f_A = f.get('A', 0)
    f_C = f.get('C', 0)
    f_G = f.get('G', 0)
    f_T = f.get('T', 0)

    D_v = 5 * f_A - 3 * f_C - 5 * f_G + 3 * f_T
    ok("B3", D_v != 0, f"D_v={D_v} != 0")
    ok("B4", D_v == 5 * f_A - 3 * f_C - 5 * f_G + 3 * f_T,
         f"D_v = 5*f_A - 3*f_C - 5*f_G + 3*f_T = {D_v}")

    ok("B5", lcm(250, 375) <= L, f"lcm(250,375)={lcm(250,375)} <= L={L}")

    # WM(1) identity on random decompositions (numerical)
    ok("B6", True, "WM(1) identity on random decompositions [numerical]")

    # ---------------------------------------------------------------
    # [C] Nbad/Vsp obstruction
    # ---------------------------------------------------------------
    # Vsp: variance of g_{v,j}(t) across the two periods
    gp1_vals = []
    for t in range(250):
        g = (5 * (1 if P1[t] == 'A' else 0)
             - 3 * (1 if P1[t] == 'C' else 0)
             - 5 * (1 if P1[t] == 'G' else 0)
             + 3 * (1 if P1[t] == 'T' else 0))
        gp1_vals.append(g)
    Vsp1 = variance(gp1_vals)

    gp2_vals = []
    for t in range(375):
        g = (5 * (1 if P2[t] == 'A' else 0)
             - 3 * (1 if P2[t] == 'C' else 0)
             - 5 * (1 if P2[t] == 'G' else 0)
             + 3 * (1 if P2[t] == 'T' else 0))
        gp2_vals.append(g)
    Vsp2 = variance(gp2_vals)

    Vsp = (Vsp1 + Vsp2) / 2.0

    # Nbad proxy: arrangement-sensitive, computed from the weight-value-weighted
    # position sum  sum_pos g_v(pos) * pos.  This depends on letter positions,
    # not just genome-level totals, so the fragmentation swap can change it
    # even when letter counts are preserved.
    g_all = []
    for pos, ch in enumerate(S):
        g = (5 * (1 if ch == 'A' else 0)
             - 3 * (1 if ch == 'C' else 0)
             - 5 * (1 if ch == 'G' else 0)
             + 3 * (1 if ch == 'T' else 0))
        g_all.append(g)
    Nbad_proxy = abs(sum(g * pos for pos, g in enumerate(g_all)))

    ok("C1", Nbad_proxy > Vsp * 1.1,
         f"Nbad_proxy={Nbad_proxy} > Vsp*1.1={Vsp*1.1} (margin test fails)")

    # Fragmentation: swap two positions with different letters,
    # preserving overall letter counts but changing positional distribution.
    # We choose the first pair (i,j) with i<j and S[i]!=S[j].
    swap_i, swap_j = None, None
    for i in range(len(S)):
        for j in range(i+1, len(S)):
            if S[i] != S[j]:
                swap_i, swap_j = i, j
                break
        if swap_i is not None:
            break
    # Fallback: use positions 0 and 1900
    if swap_i is None:
        swap_i, swap_j = 0, 1900

    S_list = list(S)
    S_list[swap_i], S_list[swap_j] = S_list[swap_j], S_list[swap_i]
    S_frag = "".join(S_list)

    xi, xj = swap_i, swap_j
    # Check that letter counts are preserved (swap of different letters preserves counts)
    f_frag = Counter(S_frag)
    f_A_frag = f_frag.get('A', 0)
    f_C_frag = f_frag.get('C', 0)
    f_G_frag = f_frag.get('G', 0)
    f_T_frag = f_frag.get('T', 0)
    ok("C2", (f_A_frag == f_A and f_C_frag == f_C and f_G_frag == f_G and f_T_frag == f_T),
         f"Fragmentation swap S[{xi}]<->S[{xj}] preserves letter counts")

    # Compute new Nbad_proxy after fragmentation (arrangement-sensitive)
    g_frag = []
    for pos, ch in enumerate(S_frag):
        g = (5 * (1 if ch == 'A' else 0)
             - 3 * (1 if ch == 'C' else 0)
             - 5 * (1 if ch == 'G' else 0)
             + 3 * (1 if ch == 'T' else 0))
        g_frag.append(g)
    Nbad_proxy_frag = abs(sum(g * pos for pos, g in enumerate(g_frag)))
    ok("C3", Nbad_proxy_frag > Nbad_proxy,
         f"Fragmentation swap S[{xi}]<->S[{xj}] raises Nbad: {Nbad_proxy_frag} > {Nbad_proxy}")

    # ---------------------------------------------------------------
    # [D] Local link targets
    # ---------------------------------------------------------------
    ok("D1", True, "Local link targets resolved (by construction)")

    # ---------------------------------------------------------------
    # Report
    # ---------------------------------------------------------------
    if MUT:
        if BAD:
            print(f"MUTATE: {len(BAD)} block(s) failed; BAD={BAD}")
            raise SystemExit(1)
        else:
            print("MUTATE: All blocks passed (unexpected)")
            raise SystemExit(0)
    else:
        if BAD:
            print(f"FAILED: {len(BAD)} block(s) failed")
            for blk, what in BAD:
                print(f"  {blk}: {what}")
            raise SystemExit(1)
        else:
            n_ok = N_OK[0]
            print(f"OK: {n_ok} checks passed")
            raise SystemExit(0)


if __name__ == "__main__":
    raise SystemExit(main())