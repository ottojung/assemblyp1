#!/usr/bin/env python3
"""Exact audit checks for x10-r1-sound-506.md, independent of the note.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.

This verifier does two things:
  (i) re-checks the arithmetic constants the note relies on ([A]-[J]);
  (ii) demonstrates the audit gap in Theorem BST-GEN: the class-gap lower
      bound gap_J >= (3/5)/b is NOT validly established for every fixed
      b >= 1 from the note's own imported facts (P(a) <= 6). The valid
      crude bound gap_J >= d0^3/b - 6 y0 d0^2 gives (3/5)/b only for
      b = 1, 2 and is non-positive for b >= 10.
"""
from fractions import Fraction as F
from math import ceil, floor

CHECKS = 0
RECORDED = []  # (label, condition) recorded without failing the run


def record(condition, label):
    RECORDED.append((label, bool(condition)))
    status = "ok" if condition else "GAP"
    print(f"  [{status}] {label}")


def ok(condition, label):
    global CHECKS
    if not condition:
        raise AssertionError("FAILED: " + label)
    CHECKS += 1


def main():
    y0 = F(1, 60)
    x0 = F(19, 20)
    d0 = x0 - y0
    d02 = d0 * d0
    d03 = d02 * d0
    Delta = F(98, 135)

    # ---- [A] channel constants (as in the note's verifier) ----
    ok(d0 == F(14, 15), "d0 = 14/15")
    ok(d03 - 6 * y0 * d02 == F(98, 135), "gap at b_max = 1: d0^3 - 6 y0 d0^2 = 98/135")
    ok(d03 - 12 * y0 * d02 == F(2156, 3375), "d0^3 - 12 y0 d0^2 = 2156/3375")
    ok(F(2156, 3375) >= F(3, 5), "2156/3375 >= 3/5")
    ok(F(98, 135) >= F(3, 5), "98/135 >= 3/5")
    ok(Delta ** 2 == F(9604, 18225), "Delta^2")
    ok(6 * y0 * d02 + d03 == F(3038, 3375), "signal upper endpoint")
    ok(4 * 500 == 2000, "sd triangle: (2 sqrt(500L))^2 = 2000L")

    # ---- [C] exact Bernstein coefficients ----
    gap_coeff = F(9, 25) / (2 * (2000 + F(2, 5)))
    ok(gap_coeff == F(3, 33340), "gap Bernstein coefficient = 3/33340")
    ref_coeff = Delta ** 2 / (2 * (2000 + 2 * Delta / 3))
    ok(ref_coeff == F(2401, 18229410), "refinement Bernstein coefficient")

    # ---- [D] Bernstein rates at C_s = 10^7 ----
    cs = 10 ** 7
    ok(gap_coeff * cs >= 899, "gap rate >= 899")
    ok(ref_coeff * cs >= 1317, "refinement rate >= 1317")

    # ---- Audit gap: valid crude class-gap bound from P(a) <= 6 ----
    # gap_J >= d0^3/b - 6 y0 d0^2 = (d0^3 - 6 y0 d0^2 b)/b.
    # Claimed gap_J >= (3/5)/b holds iff d0^3 - 6 y0 d0^2 b >= 3/5.
    six_y0_d02 = 6 * y0 * d02
    print("valid crude gap bound: gap_J >= d0^3/b - 6 y0 d0^2 = eff_g/b  (note's own P(a)<=6)")
    print("  claimed gap_J >= (3/5)/b holds iff eff_g >= 3/5 (the /b cancels)")
    for b in range(1, 13):
        eff_g = d03 - six_y0_d02 * b          # gap >= eff_g / b
        record(eff_g >= F(3, 5), f"claimed (3/5)/b validly supported at b={b} (eff_g={eff_g}, need >= 3/5)")
    record(d03 - six_y0_d02 * 3 < F(3, 5), "claimed (3/5)/b NOT validly supported at b=3")
    record(d03 - six_y0_d02 * 10 < 0, "valid crude gap non-positive (eff_g < 0) at b=10")

    # Sharper competitor bound P(a) <= 2 (R1 separation) still does not cover all b:
    # gap_J >= d0^3/b - 2 y0 d0^2 = eff_g/b, effective g = d0^3 - 2 y0 d0^2 b.
    two_y0_d02 = 2 * y0 * d02
    print("sharper competitor bound P(a)<=2: gap_J >= d0^3/b - 2 y0 d0^2 = eff_g/b")
    for b in (1, 7, 8, 27, 28):
        eff_g = d03 - two_y0_d02 * b
        record(eff_g > 0, f"sharper bound positive at b={b} (eff_g={eff_g})")
        record(eff_g >= F(3, 5), f"sharper bound >= (3/5)/b at b={b} (eff_g={eff_g}, need >= 3/5)")
    record(d03 - two_y0_d02 * 28 < 0, "even sharper bound non-positive at b=28")

    # ---- Bernstein requirement: gap = g/b, need 2500 g^2 (u + ln L) > u ln 2 + ln(4L) ----
    ln2 = F(7, 10)
    lnL = F(69, 100)
    u = F(3)
    print("Bernstein feasibility at u=3, ln L = 69/100 (need 2500 g^2 (u+ln L) > u ln 2 + ln(4L)):")
    for b in (1, 3, 7, 9, 10):
        g = d03 - six_y0_d02 * b
        if g <= 0:
            print(f"  b={b}: g={g} <= 0, no positive gap -> BST-GEN not established")
            continue
        coeff = 2500 * g * g
        lhs = coeff * (u + lnL)
        rhs = u * ln2 + F(2, 1) * ln2 + lnL  # u ln 2 + ln 4 + ln L; ln 4 < 7/5
        record(lhs > rhs, f"Bernstein budget feasible at b={b} (g={g}, coeff={float(coeff):.1f})")

    # ---- [E] exponential domination as in the note ----
    def dominates(rate, u, s):
        return rate * (u + s) - F(7, 10) * (u + 4) - 2 * F(7, 10) - s > 0
    ok(dominates(899, 3, F(69, 100)), "899 domination")
    ok(dominates(1317, 3, F(69, 100)), "1317 domination")

    # ---- [F] peak domination ----
    peak_rate = F(6, 235) * cs
    ok(peak_rate == F(12000000, 47), "peak rate")
    ok(peak_rate * (3 + F(69, 100)) >= 3999 + F(7, 10) * 7, "peak exponent dominates")

    # ---- [G] gate ----
    ok(F(4, 3) * 10 ** 15 <= 2 * 10 ** 15, "(4/3)*10^15 <= 2*10^15")
    ok(2 ** 203 >= 10 ** 15, "2^203 >= 10^15")
    ok(F(4, 3) * 10 ** 7 <= 2 * 10 ** 15 * F(1, 10 ** 8), "gate scale")

    # ---- [H] branch failure sums ----
    ok(F(1, 16) + F(1, 16) + F(5, 8) == F(3, 4), "branch failure 3/4")
    ok(F(3, 4) <= 1, "branch failure <= 1")
    ok(F(1, 8) + F(1, 4) == F(3, 8), "CHI soundness total")
    ok(F(3, 8) <= 1, "CHI soundness total <= 1")
    ok(125 * 2 ** 203 == 5 ** 3 * 2 ** 203, "125*2^203 = 5^3*2^203")

    # ---- [I] length gate (B-L-CHI) ----
    def length_gate(g_len, L):
        return g_len == L
    ok(length_gate(5, 4) is False, "length gate rejects |g|=5 at L=4")
    ok(length_gate(4, 4) is True, "length gate keeps |g|=4 at L=4")

    # ---- [J] partition facts ----
    ok_all = True
    for L in range(3, 60):
        for b in range(1, 12):
            M = ceil((L - 2) / b)
            b_max = ceil((L - 2) / M)
            b_min = floor((L - 2) / M)
            ok_all = ok_all and M >= 1 and b_max <= b and min(b, L - 2) <= L and M - 1 <= L and (b_max < 2 or 2 * b_min >= b_max)
    ok(ok_all, "partition facts on L = 3..59, b = 1..11")

    # ---- Summary ----
    print()
    gaps = [lab for (lab, c) in RECORDED if not c]
    print(f"AUDIT: {CHECKS} checks passed; {len(RECORDED)} recorded gap-probes, {len(gaps)} show the claimed bound does not hold:")
    for lab, c in RECORDED:
        print(f"    [{'ok' if c else 'GAP'}] {lab}")
    if gaps:
        print("CONCLUSION: BST-GEN's claimed gap_J >= (3/5)/b for every fixed b >= 1 is NOT validly established.")
    else:
        print("CONCLUSION: no gap detected in the recorded probes.")


if __name__ == "__main__":
    main()
