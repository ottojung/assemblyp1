#!/usr/bin/env python3
"""Finite exact checks for docs/research/middle-band4-audit-506.md.

Standard library only.  Exact integer/Fraction arithmetic everywhere; the few
floating-point comparisons are labelled and have margins of billions.

The audited note is docs/research/middle-band4-c1-length-506.md at 698b0e6 on
research/506-s49-midband4-20261211 (not present in this worktree).  This script
checks the audit's own re-derivations, not the audited text:

  A. L0 arithmetic and the band ceiling
  B. probability constants and exponent inequalities
  C. reciprocal rounding, including the symbolic all-h inequality
  D. ceiling/guard at the *asymptotic* extremes of the sub-band (big ints);
     the audited verifier only tests L <= 40
  E. the finite exceptional set for L < L0, and that "(C1) is empty" only
     explains L below an explicit threshold, not all L < L0
  F. the corrected covering thresholds (the audited note repeats the
     middle-band3 covering algebra that the middle-band3 audit corrected)
  G. matching bound, exhaustive for L = 5..100
  H. planted-Markov constants and the existence union bound at L0
"""

from __future__ import annotations

import math
from fractions import Fraction

L0 = 2**40
C2 = 32768
G = 65536  # = 2*C2


def ceil_sqrt(n: int) -> int:
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def b_of(L: int) -> int:
    return (L - 1).bit_length()  # ceil(log2 L) for L >= 1


def a_of(L: int) -> int:
    return ceil_sqrt(33 * L * b_of(L))


def max_U(n: int, L: int, t: int) -> int:
    """max u >= 0 with u^4 * G * t <= n * L, by exact binary search."""
    lo, hi = 0, n * L + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**4 * G * t <= n * L:
            lo = mid
        else:
            hi = mid
    return lo


def sum_ceil_fifths(M: int) -> int:
    """sum_{L=1..M} ceil(L/5), exact closed form."""
    q, r = divmod(M, 5)
    return 5 * q * (q + 1) // 2 + r * (q + 1)


def main() -> None:
    # ---- A. L0 arithmetic and the band ceiling -------------------------
    L = L0
    b = b_of(L)
    a = a_of(L)
    assert b == 40
    assert a * a >= 33 * L * b and (a - 1) * (a - 1) < 33 * L * b
    assert 1536 * a <= L, "24a <= L/64"
    assert 120 * a <= 2 * L - 5, "24a <= 2L/5 - 1"
    assert L**3 >= (3072**2 * 66) ** 4, "L0^(3/8) >= 3072 sqrt(66)"
    assert b <= 2 * 1024, "b <= 2 L^(1/4) at L0"
    # 24a <= L/64 <= 2L/5 - 1: the second step is 123 L / 320 >= 1, not
    # 119 L / 320 as printed in the audited note.
    assert Fraction(2, 5) - Fraction(1, 64) == Fraction(123, 320)
    assert Fraction(123, 320) * L >= 1
    # V >= 21/20 and (21/20)^20 >= 2, exact
    assert Fraction(3307, 3136) >= Fraction(21, 20)
    assert 21**20 >= 2 * 20**20
    # K > L^2: 2^(L/20 - 1) > L^2 at L0 (float, margin billions) and the
    # log-difference is increasing for L >= 100.
    margin = (L0 / 20 - 1) * math.log(2) - 2 * math.log(L0)
    assert margin > 10**9
    assert 1 / 20 - 1 / (L0 ** (3 / 4)) > 0
    # L^2 <= 2^(2b)
    assert L * L <= 2 ** (2 * b)
    print(f"A_arithmetic: b={b};a={a};24a_le_Lover64=1;24a_le_2Lover5_minus1=1;"
          f"K_margin_log={margin:.3e}")

    # ---- B. probability constants and exponents ------------------------
    lam = Fraction(14, 15)
    p0 = Fraction(29, 300)
    assert Fraction(1, 20) * (1 + lam) == p0
    assert 24 * lam * lam - lam == Fraction(4494, 225) >= 15
    assert Fraction(512, C2) == Fraction(1, 64) and G == 2 * C2
    # p0 is the two-noisy-copy mismatch probability for equal clean letters;
    # for different clean letters it is p0 + lambda^2.
    assert p0 + lam * lam == Fraction(871, 900)
    for bb in range(1, 100001):
        assert 1 - 64 * bb <= -6, bb                       # good anchor
        assert 1 - 3234 * bb <= -11 - 4 * bb, bb            # eta
    print("B_exponents: p0=29/300;24lambda^2-lambda=4494/225;"
          "good_anchor<=2^-6;eta<=2^(-11-4b) for b=1..100000")

    # ---- C. reciprocal rounding -----------------------------------------
    for h in range(2, 20001):
        for sgn in (1, -1):
            z = Fraction(1, h) + sgn * Fraction(1, 8 * h * h)
            assert abs(1 / z - h) < Fraction(1, 2)
    # symbolic all-h form: (1/8)/(1 - 1/(8h)) <= 1/7 iff h >= 1
    for h in range(1, 10001):
        assert Fraction(1, 8) <= Fraction(1, 7) * (1 - Fraction(1, 8 * h))
    print("C_reciprocal: h=2..20000 both endpoints; all-h form h>=1")

    # ---- D. guard at the asymptotic extremes -----------------------------
    cases = 0
    for LL in (L0, L0 + 1, 2 * L0):
        h_lo = (6 * LL + 4) // 5
        for h in (h_lo, (h_lo + LL * LL) // 2, LL * LL):
            for B in (h, 2 * h):
                for tt in (3, 4, 10):
                    base = (G * B**4 * tt + LL - 1) // LL
                    for mult in (1, 7):
                        n = base * mult
                        U = max_U(n, LL, tt)
                        assert U >= B, (LL, h, B, tt, mult, U)
                        assert tt * (1 + C2 * U**3) <= n, (LL, h, B, tt, mult)
                        cases += 1
    print(f"D_guard_asymptotic: cases={cases};U_ge_B_and_guard=1")

    # ---- E. finite exceptional set for L < L0 ----------------------------
    M = L0 - 1
    # number of (L,h) with 2 <= L <= M and ceil(6L/5) <= h <= L^2
    sum_sq = M * (M + 1) * (2 * M + 1) // 6 - 1            # L=2..M
    sum_lin = M * (M + 1) // 2 - 1                         # L=2..M
    sum_ceil = sum_ceil_fifths(M) - 1                      # L=2..M
    total = sum_sq - sum_lin - sum_ceil + (M - 1)          # +1 per L
    # cross-check the closed form on a small range
    for small in (10, 100, 1000):
        brute = sum(
            small2 * small2 - (6 * small2 + 4) // 5 + 1
            for small2 in range(2, small + 1)
        )
        sq = small * (small + 1) * (2 * small + 1) // 6 - 1
        lin = small * (small + 1) // 2 - 1
        ce = sum_ceil_fifths(small) - 1
        assert sq - lin - ce + (small - 1) == brute, small
    assert total > 0
    # "(C1) is empty for small L" holds while 24a > L.  Find the first L with
    # 24a <= L; it is far below L0, so that sentence does not explain the
    # whole excluded range L < L0.
    first = None
    for LL in range(2, 1 << 20):
        if 24 * a_of(LL) <= LL:
            first = LL
            break
    assert first is not None and first < L0
    # (C1) empty for L < first: every start is within Hamming <= L < 24a.
    for LL in range(2, min(first, 2000)):
        assert 24 * a_of(LL) > LL
    assert 24 * a_of(1 << 20) <= 1 << 20
    print(f"E_finite_set: pairs={total:.3e};first_L_with_24a_le_L={first};"
          f"24a_le_L_at_2^20={int(24 * a_of(1 << 20) <= (1 << 20))}")

    # ---- F. corrected covering thresholds -------------------------------
    for r in range(1, 11):
        for L in (100, 1000):
            for h in range(L + 1, 4 * L):
                correct = r * L - (r - 1) * h
                assert correct == h - r * (h - L)
    # explicit witness from the middle-band3 audit
    L, r, h = 100, 2, 160
    assert h - r * (h - L) == 40 > 0
    assert (r + 1) * L - r * h == -20 < 0
    # the note says "vacuous for r >= 2 once h >= 3L/2"; at h = 3L/2 with
    # r = 2 the recorded bound is still L/2 > 0 and p_P > 1/3 > 1/6.
    h = 3 * L // 2
    assert h - r * (h - L) == L // 2 > 0
    assert Fraction(h - r * (h - L), h) > Fraction(1, 6)
    # p_P > 1/6 is h < 6rL/(6r-5), not h < (r+1)L/r
    for r in range(2, 8):
        L = 1000
        lo = Fraction(6 * r * L, 6 * r - 5)
        note = Fraction((r + 1) * L, r)
        # at the note threshold the source condition may still hold
        at_note = Fraction(r * L - (r - 1) * note, note) > Fraction(1, 6)
        assert at_note == (note < lo)
        if r in (2, 3, 4):
            assert note < lo and at_note
    print("F_covering: h-r(h-L)=rL-(r-1)h; r=2,h=3L/2 still positive;"
          "p_P>1/6 threshold 6rL/(6r-5)")

    # ---- G. matching bound, exhaustive -----------------------------------
    checked = 0
    for LL in range(5, 101):
        h_lo = (6 * LL + 4) // 5
        for hh in range(h_lo, 2 * LL + 1):
            for d in range(1, hh):
                edges = [(i % hh, (d + i) % hh) for i in range(LL)]
                deg = [0] * hh
                for (u, v) in edges:
                    deg[u] += 1
                    deg[v] += 1
                assert max(deg) <= 2
                used = [False] * hh
                msize = 0
                for (u, v) in edges:
                    if not used[u] and not used[v]:
                        used[u] = used[v] = True
                        msize += 1
                assert 3 * msize >= LL, (LL, hh, d, msize)
                checked += 1
    print(f"G_matching: shift_cases={checked};maxdeg<=2;greedy_ge_Lover3=1")

    # ---- H. planted-Markov constants and union bound at L0 --------------
    c_lower = 1 / 16 + math.log(1 - (1 - math.exp(-1)) / 8)
    assert c_lower <= -1 / 64, c_lower
    c_upper = -1 / 5 + math.log(7 / 8 + math.e / 8)
    assert c_upper <= -1 / 256, c_upper
    Lf = float(L0)
    t1 = math.log(4.0) + 2 * math.log(Lf) - Lf / 192
    t3 = -Lf / 256
    assert max(t1, t3) < -10
    print(f"H_planted: lower={c_lower:.6f}<=-0.015625;"
          f"upper={c_upper:.6f}<=-0.003906;union_max_log={max(t1, t3):.3e}")

    print("OK: middle-band4 audit checks passed")


if __name__ == "__main__":
    main()
