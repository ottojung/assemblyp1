#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL19-506.

Whole-domain L=8 primitive global read-mode certificate.  Extends hL18 by
removing the 12-class restriction: for EVERY primitive circular string S of
length L=8 over a 4-letter alphabet, the global maximizers of the exact noisy
read law P_S over Sigma^8 are exactly the 8 rotations of S.

Checks:
- symmetry reduction: S_4 x D_8 canonical orbit count is 230 covering all
  65280 primitive length-8 strings;
- exhaustive exact global-mode scan for one canonical representative per orbit
  (230 * 4^8 evaluations): no non-rotation y has W_S(y) >= W_S(S);
- explicit worst-case (minimum non-rotation gap) is the near-constant source
  AAAAAAAB vs constant AAAAAAAA with the algebraic gap formula;
- worst-case gap is strictly smaller (harder) than the hL18 C-class gap;
- Hoeffding-union certificate for the blind read-mode selector:
  M = 4^L - L, gamma_8, n_min for delta<=1/8.

Stdlib only; python3 -I; exact integer/Fraction arithmetic.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction
from itertools import permutations

L = 8
Q = 4
ALPH = "ACGT"
EPS = Fraction(1, 20)
DEN = L * (60 ** L)  # 8*60^8 = 1343692800000000
POW57 = [57 ** i for i in range(L + 1)]

# hL18 C-class gap for comparison.
HL18_GAMMA = Fraction(2280701423, 27993600000)

EXPECTED_MIN_GAP = Fraction(329321167, 4608000000)
EXPECTED_MIN_GAP_NUM = 96030052297200  # numerator over DEN
EXPECTED_WORST_SELF = 111669232242744  # W(AAAAAAAB, AAAAAAAB)
EXPECTED_WORST_OTHER = 15639179945544  # W(AAAAAAAB, AAAAAAAA)
DELTA = Fraction(1, 8)
M_NONROT = 4 ** L - L  # 65528
LN_M_OVER_DELTA_UPPER = Fraction(1317, 100)  # ln(524224) < 13.17
EXPECTED_N_MIN = 5158


def is_primitive(s: tuple[int, ...]) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and all(s[i] == s[(i + d) % n] for i in range(n)):
            return False
    return True


def rot(s: tuple[int, ...], k: int) -> tuple[int, ...]:
    return s[k:] + s[:k]


def canonical(s: tuple[int, ...]) -> tuple[int, ...]:
    # canonical representative under alphabet permutations S_Q x dihedral D_L
    best = None
    for p in permutations(range(Q)):
        t = tuple(p[x] for x in s)
        for k in range(L):
            r = t[k:] + t[:k]
            if best is None or r < best:
                best = r
            rr = r[::-1]
            if rr < best:
                best = rr
    return best


def W(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    # unrolled for L=8
    s0, s1, s2, s3, s4, s5, s6, s7 = s
    y0, y1, y2, y3, y4, y5, y6, y7 = y
    total = 0
    m = (y0 == s0) + (y1 == s1) + (y2 == s2) + (y3 == s3) + (y4 == s4) + (y5 == s5) + (y6 == s6) + (y7 == s7)
    total += POW57[m]
    m = (y0 == s1) + (y1 == s2) + (y2 == s3) + (y3 == s4) + (y4 == s5) + (y5 == s6) + (y6 == s7) + (y7 == s0)
    total += POW57[m]
    m = (y0 == s2) + (y1 == s3) + (y2 == s4) + (y3 == s5) + (y4 == s6) + (y5 == s7) + (y6 == s0) + (y7 == s1)
    total += POW57[m]
    m = (y0 == s3) + (y1 == s4) + (y2 == s5) + (y3 == s6) + (y4 == s7) + (y5 == s0) + (y6 == s1) + (y7 == s2)
    total += POW57[m]
    m = (y0 == s4) + (y1 == s5) + (y2 == s6) + (y3 == s7) + (y4 == s0) + (y5 == s1) + (y6 == s2) + (y7 == s3)
    total += POW57[m]
    m = (y0 == s5) + (y1 == s6) + (y2 == s7) + (y3 == s0) + (y4 == s1) + (y5 == s2) + (y6 == s3) + (y7 == s4)
    total += POW57[m]
    m = (y0 == s6) + (y1 == s7) + (y2 == s0) + (y3 == s1) + (y4 == s2) + (y5 == s3) + (y6 == s4) + (y7 == s5)
    total += POW57[m]
    m = (y0 == s7) + (y1 == s0) + (y2 == s1) + (y3 == s2) + (y4 == s3) + (y5 == s4) + (y6 == s5) + (y7 == s6)
    total += POW57[m]
    return total


def all_strings():
    return [tuple((code >> (2 * i)) & 3 for i in range(L)) for code in range(Q ** L)]


def build_orbits():
    seen = set()
    orbits = []
    prim_count = 0
    for code in range(Q ** L):
        s = tuple((code >> (2 * i)) & 3 for i in range(L))
        if not is_primitive(s):
            continue
        prim_count += 1
        c = canonical(s)
        if c not in seen:
            seen.add(c)
            orbits.append(c)
    return orbits, prim_count


def check_orbits():
    orbits, prim_count = build_orbits()
    assert prim_count == Q ** L - Q ** (L // 2)  # 65280
    assert prim_count == 65280
    assert len(orbits) == 230
    # symmetry sanity: canonical of a rotated/permuted string is same orbit
    s = (0, 1, 0, 2, 3, 1, 3, 2)  # ACAGTCTG as digits
    p = (1, 0, 3, 2)
    t = tuple(p[x] for x in rot(s, 3))
    assert canonical(t) == canonical(s)
    return orbits


def check_worst_case_formula():
    # S_* = AAAAAAAB, y_* = AAAAAAAA
    s = (0, 0, 0, 0, 0, 0, 0, 1)
    y = (0, 0, 0, 0, 0, 0, 0, 0)
    w_self = W(s, s)
    w_other = W(s, y)
    assert w_self == EXPECTED_WORST_SELF
    assert w_other == EXPECTED_WORST_OTHER
    assert w_self == 57 ** 8 + 7 * 57 ** 6
    assert w_other == 8 * 57 ** 7
    gap_num = w_self - w_other
    assert gap_num == EXPECTED_MIN_GAP_NUM
    gap = Fraction(gap_num, DEN)
    assert gap == EXPECTED_MIN_GAP
    # AAAAAAAA is non-primitive but is in Sigma^8 (a valid read outcome)
    assert not is_primitive(y)
    assert is_primitive(s)
    return gap


def check_global_mode(orbits, all_y):
    min_gap = None
    min_gap_source = None
    min_gap_y = None
    min_gap_best_count = None
    for s in orbits:
        self_w = W(s, s)
        rots = {rot(s, k) for k in range(L)}
        assert len(rots) == L
        best_nonrot = -1
        best_count = 0
        best_y = None
        for y in all_y:
            if y in rots:
                # rotation must tie exactly
                # (checked once per source below would be cheap, but keep fast)
                continue
            wy = W(s, y)
            if wy > best_nonrot:
                best_nonrot = wy
                best_count = 1
                best_y = y
            elif wy == best_nonrot:
                best_count += 1
        # rotations tie exactly with self
        for k in range(L):
            assert W(s, rot(s, k)) == self_w
        assert best_nonrot < self_w
        gap = Fraction(self_w - best_nonrot, DEN)
        if min_gap is None or gap < min_gap:
            min_gap = gap
            min_gap_source = s
            min_gap_y = best_y
            min_gap_best_count = best_count
    assert min_gap == EXPECTED_MIN_GAP
    assert min_gap_source == (0, 0, 0, 0, 0, 0, 0, 1)
    assert min_gap_y == (0, 0, 0, 0, 0, 0, 0, 0)
    assert min_gap_best_count == 1
    # strictly harder than hL18 class gap
    assert min_gap < HL18_GAMMA
    return min_gap


def check_certificate():
    M = M_NONROT
    delta = DELTA
    assert M == 4 ** L - L
    val = Fraction(M, 1) / delta
    assert val == Fraction(524224, 1)
    # ln(M/delta) < 1317/100 because exp(13.17) > 524224
    assert math.exp(float(LN_M_OVER_DELTA_UPPER)) > float(val)
    rhs = Fraction(2, 1) * LN_M_OVER_DELTA_UPPER / (EXPECTED_MIN_GAP * EXPECTED_MIN_GAP)
    n_min = (rhs.numerator + rhs.denominator - 1) // rhs.denominator
    assert n_min == EXPECTED_N_MIN
    assert Fraction(n_min, 1) >= rhs
    assert Fraction(n_min - 1, 1) < rhs
    hoeff = M * math.exp(-n_min * float(EXPECTED_MIN_GAP) ** 2 / 2)
    assert hoeff < float(delta)
    assert hoeff < 0.12466
    hoeff_prev = M * math.exp(-(n_min - 1) * float(EXPECTED_MIN_GAP) ** 2 / 2)
    assert hoeff_prev > 0.12497  # sanity: boundary (rational sufficient condition)
    return n_min, hoeff, rhs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    orbits = check_orbits()
    worst_gap_formula = check_worst_case_formula()
    all_y = all_strings()
    worst_gap = check_global_mode(orbits, all_y)
    assert worst_gap == worst_gap_formula
    n_min, hoeff, rhs = check_certificate()

    if args.mutate:
        # Flip one critical assertion.
        assert worst_gap != EXPECTED_MIN_GAP

    print("verify_506_spread_nearperiodic_hL19: OK")
    print(f"  L={L} eps={EPS} primitive_orbits={len(orbits)}")
    print(f"  whole_domain_min_gap={EXPECTED_MIN_GAP} (~{float(EXPECTED_MIN_GAP):.12f})")
    print(f"  witness: S_*=AAAAAAAB y_*=AAAAAAAA  W(S*,S*)={EXPECTED_WORST_SELF} W(S*,y_*)={EXPECTED_WORST_OTHER}")
    print(f"  hL18_C_class_gap={HL18_GAMMA} (~{float(HL18_GAMMA):.12f})")
    print(f"  M_nonrot={M_NONROT}  union Hoeffding n_min(delta<=1/8)={n_min}")
    print(f"  union bound at n_min={hoeff:.12f}")


if __name__ == "__main__":
    main()
