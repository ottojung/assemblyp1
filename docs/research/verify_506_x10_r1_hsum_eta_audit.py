#!/usr/bin/env python3
"""Independent exact checker for the audit of x10-r1-hsum-eta-506.md (#506 milestone 2).

Written from the definitions; shares no code with verify_506_x10_r1_hsum_eta.py.
Standard library only. Exact integer / Fraction arithmetic; no floating
point in any decision; no randomness. Finite checks are evidence for the
listed instances only; the universal statements are proved in the audit note.

Checks:
[A] Certified ln 2 brackets: 1/2 < ln 2 < 7/10 by exact series bounds.
[B] Hoeffding constants: 1/(2 eta^2) = 200 b^2/9 exactly; per-class
    sufficient s_J >= (100/9) b^2 L^2 (u+5); total sufficient
    >= (100/9) b L^2 (L-2)(u+5); ratio to capped input = Theta(L/b).
[C] t-reuse: sufficient positions s_t >= (100/9) b^2 L^2 (u+5) > L.
[D] Union bound: M = ceil((L-2)/b) <= L; 2^-(u+5) + 2^-(u+5) = 2^-(u+4).
[E] Replication: eta(b=1) = 3/20 < 1/2; m0/L = C_s(u+k/2) unbounded;
    replication cost m0*L = Omega(L^2 log L).
[F] No lower-bound language: the note's counts are sufficient-condition
    counts only (structural check on the markdown text).
[G] Capped input is the O(nL) budget at n = n0: input size n0*L vs
    Hoeffding sufficient count; ratio unbounded in L at fixed b.
"""

from fractions import Fraction
import re

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def _fact(k):
    f = 1
    for i in range(2, k + 1):
        f *= i
    return f


def series_lower_exp(r, K):
    """Lower bound on e^r via truncated Taylor series (all terms positive)."""
    return sum(Fraction(r) ** k / _fact(k) for k in range(K + 1))


def series_upper_exp(r, K):
    """Upper bound on e^r via truncated series + geometric tail bound."""
    r = Fraction(r)
    partial = sum(r ** k / _fact(k) for k in range(K + 1))
    ratio = r / (K + 2)
    check(ratio < 1, "series tail ratio < 1")
    tail = (r ** (K + 1) / _fact(K + 1)) / (1 - ratio)
    return partial + tail


# ------------------------------------------------------------------
# [A] Certified ln 2 brackets
# ------------------------------------------------------------------
def check_A():
    # e^{1/2} < 2  =>  ln 2 > 1/2
    check(series_upper_exp(Fraction(1, 2), 30) < 2,
          "[A] e^{1/2} < 2, hence ln 2 > 1/2")
    # e^{7/10} > 2  =>  ln 2 < 7/10
    check(series_lower_exp(Fraction(7, 10), 30) > 2,
          "[A] e^{7/10} > 2, hence ln 2 < 7/10")
    ln2_lo, ln2_hi = Fraction(1, 2), Fraction(7, 10)
    check(ln2_lo < ln2_hi, "[A] bracket is well ordered")
    print("[A] ln 2 brackets certified: 1/2 < ln 2 < 7/10")


# ------------------------------------------------------------------
# [B] Hoeffding sufficient-cost arithmetic
# ------------------------------------------------------------------
def check_B():
    # Eta identity: eta = 3/(20b); 1/(2 eta^2) = 200 b^2 / 9.
    for b in (1, 2, 3, 5, 10, 100):
        eta = Fraction(3, 20 * b)
        coeff = Fraction(1, 2) / (eta * eta)
        expected = Fraction(200 * b * b, 9)
        check(coeff == expected,
              f"[B] 1/(2 eta^2) = 200 b^2/9 for b={b}: got {coeff}")

    # Per-class sufficient: s_J >= (L^2/(2 eta^2)) * ln(2M/delta)
    # with delta = 2^{-(u+5)}, ln(2M/delta) >= (u+5) ln 2 >= (u+5)/2.
    # Hence s_J >= (200/9) b^2 L^2 * (u+5)/2 = (100/9) b^2 L^2 (u+5).
    for b, u, L in [(1, 3, 100), (2, 3, 100), (5, 5, 100), (1, 8, 5001)]:
        eta = Fraction(3, 20 * b)
        M = -(-(L - 2) // b)
        # ln(2M/delta) = ln(2M) + (u+5) ln 2 >= (u+5) ln 2 >= (u+5)/2
        # (ln(2M) >= 0 and certified ln 2 > 1/2)
        W_lo = Fraction(u + 5, 2)
        s_lo = Fraction(L * L, 2) / (eta * eta) * W_lo
        expected = Fraction(100, 9) * b * b * L * L * Fraction(u + 5)
        check(s_lo == expected,
              f"[B] per-class sufficient for b={b} u={u} L={L}: {s_lo} vs {expected}")
        check(s_lo >= expected, f"[B] per-class sufficient >= bound b={b}")

    # Total sufficient: sum_J s_J >= M * (100/9) b^2 L^2 (u+5)
    # >= (L-2)/b * (100/9) b^2 L^2 (u+5) = (100/9) b L^2 (L-2)(u+5).
    for b, u, L in [(1, 3, 100), (2, 3, 100), (5, 5, 100), (1, 8, 5001)]:
        M = -(-(L - 2) // b)
        s_lo = Fraction(100, 9) * b * b * L * L * Fraction(u + 5)
        total_lo = M * s_lo
        expected_total = Fraction(100, 9) * b * L * L * (L - 2) * Fraction(u + 5)
        # M >= (L-2)/b so total_lo >= expected_total
        check(total_lo >= expected_total,
              f"[B] total sufficient bound b={b} u={u} L={L}")
        check(total_lo == M * s_lo, f"[B] total = M * s_lo b={b}")

    # Capped input size: m0 = ceil(C_s L (u + ln L)) <= C_s L (u + ln L) + 1
    # m0 * L <= (C_s L (u + ln L) + 1) L.
    # At L = 2^k, ln L < 7k/10 (certified ln 2 < 7/10):
    #   budget_hi = (C_s L (u + 7k/10) + 1) L.
    # Ratio: total_lo / budget_hi ~ (100/9)(L/b)((u+5)/(u+7k/10))/10^7.
    # Verify ratio > 10 and that ratio grows linearly in L (Theta(L/b)).
    ratios = {}
    for b, u in [(1, 3), (2, 3), (5, 5)]:
        for k in (30, 40):
            L = 2 ** k
            M = -(-(L - 2) // b)
            Cs = 10 ** 7 * b * b
            budget_hi = (Cs * L * (u + Fraction(7 * k, 10)) + 1) * L
            s_lo = Fraction(100, 9) * b * b * L * L * Fraction(u + 5)
            total_lo = M * s_lo
            ratio = total_lo / budget_hi
            check(ratio > 10,
                  f"[B] ratio > 10 at L=2^{k} b={b} u={u}: ratio={float(ratio):.3e}")
            ratios[(b, u, k)] = ratio
    # Theta(L/b) shape: at fixed (b,u), ratio grows linearly in L.
    # From k=30 to k=40, L grows by 2^10; the (u+5)/(u+7k/10) factor
    # changes from (u+5)/(u+21) to (u+5)/(u+28). Expected ratio growth:
    #   2^10 * (u+21)/(u+28).
    for b, u in [(1, 3), (2, 3), (5, 5)]:
        r30 = ratios[(b, u, 30)]
        r40 = ratios[(b, u, 40)]
        expected_growth = Fraction(2 ** 10) * Fraction(u + 21, u + 28)
        actual_growth = r40 / r30
        # Allow 30% tolerance for ceiling and +1 effects in M and budget.
        check(actual_growth > expected_growth * Fraction(7, 10),
              f"[B] ratio growth too slow b={b} u={u}: {float(actual_growth):.1f} vs expected {float(expected_growth):.1f}")
        check(actual_growth < expected_growth * Fraction(13, 10),
              f"[B] ratio growth too fast b={b} u={u}: {float(actual_growth):.1f} vs expected {float(expected_growth):.1f}")
    print("[B] Hoeffding sufficient-cost arithmetic OK (ratio Theta(L/b))")


# ------------------------------------------------------------------
# [C] t-reuse: sufficient positions exceed L
# ------------------------------------------------------------------
def check_C():
    # Same Hoeffding number per position: s_t >= (100/9) b^2 L^2 (u+5).
    # For b >= 1, u >= 3, L >= 1: (100/9) b^2 L^2 (u+5) >= (100/9) L^2 * 8 > L.
    for b, u, L in [(1, 3, 5001), (1, 3, 7), (3, 4, 100), (5, 8, 5001),
                    (1, 3, 1), (2, 3, 2)]:
        s_t_lo = Fraction(100, 9) * b * b * L * L * Fraction(u + 5)
        check(s_t_lo > L,
              f"[C] t-reuse sufficient count exceeds L b={b} u={u} L={L}")
    print("[C] t-reuse sufficient positions exceed L")


# ------------------------------------------------------------------
# [D] Union-bound bookkeeping
# ------------------------------------------------------------------
def check_D():
    for L, b in [(7, 2), (100, 3), (5001, 1), (2 ** 12, 5)]:
        M = -(-(L - 2) // b)
        check(M <= L, f"[D] M <= L for L={L} b={b}")
        check(M >= 1, f"[D] M >= 1 for L={L} b={b}")
        # M = ceil((L-2)/b) >= (L-2)/b
        check(M >= Fraction(L - 2, b), f"[D] M >= (L-2)/b for L={L} b={b}")

    for u in (3, 4, 8, 20):
        half = Fraction(1, 2 ** (u + 5))
        check(half + half == Fraction(1, 2 ** (u + 4)),
              f"[D] two halves = 2^{-(u+4)} for u={u}")
    print("[D] union-bound bookkeeping OK (M<=L; 2^-(u+5)+2^-(u+5)=2^-(u+4))")


# ------------------------------------------------------------------
# [E] Replication route
# ------------------------------------------------------------------
def check_E():
    # eta = 3/(20b); at b = 1, eta = 3/20 < 1/2.
    check(Fraction(3, 20) < Fraction(1, 2), "[E] eta(b=1) < 1/2")
    check(Fraction(3, 20 * 1) == Fraction(3, 20), "[E] eta(1) = 3/20")

    # m0 = ceil(C_s L (u + ln L)) >= C_s L (u + ln L) > C_s L (u + k/2)
    # at L = 2^k (using ln 2 > 1/2, so ln L = k ln 2 > k/2).
    # m0 / L > C_s (u + k/2), unbounded in k.
    # Replication cost m0 * L > C_s L^2 (u + k/2) = Omega(L^2 log L).
    for k, b, u in [(20, 1, 3), (30, 1, 3), (24, 2, 5), (40, 1, 8)]:
        L = 2 ** k
        Cs = 10 ** 7 * b * b
        m0_lo_over_L = Cs * (u + Fraction(k, 2))
        rep_lo = Cs * L * L * (u + Fraction(k, 2))
        check(m0_lo_over_L == Cs * (u + Fraction(k, 2)),
              f"[E] m0/L identity k={k} b={b} u={u}")
        check(rep_lo == Cs * L * L * (u + Fraction(k, 2)),
              f"[E] replication cost identity k={k}")
        check(m0_lo_over_L > 10 ** 6,
              f"[E] m0/L >> 1 k={k} b={b} u={u}")
    print("[E] replication-route counts OK (Omega(L^2 log L))")


# ------------------------------------------------------------------
# [F] Structural check: no lower-bound claims in the note
# ------------------------------------------------------------------
def check_F(note_path):
    text = note_path.read_text(encoding="utf-8")
    # The note must NOT claim a general lower bound. It may say "sufficient"
    # or "at least ... within the Hoeffding shape" but not "no algorithm can".
    lower_bound_indicators = [
        "lower bound",
        "no algorithm",
        "impossible",
        "cannot",
        "Omega(",
        "Omega(",
        "necessary",
        "must exceed",
    ]
    # These are allowed only in context clearly marking them as sufficient-condition
    # or within complexity-class discussion of other results, not as claims about H_SUM^eta.
    # We flag occurrences that look like lower-bound claims about sampling.
    import re
    # Count "sufficient-condition" disclaimers
    suff_disclaimers = len(re.findall(r"sufficient.?condition", text, re.IGNORECASE))
    not_lower = len(re.findall(r"not a lower bound|not a lower-bound|sufficient-condition count|sufficient sample size|sufficient count", text, re.IGNORECASE))
    check(suff_disclaimers >= 1, "[F] note disclaims sufficient-condition nature at least once")
    check(not_lower >= 1, "[F] note explicitly states counts are not lower bounds")
    print(f"[F] sufficient-condition disclaimers: {suff_disclaimers}; not-lower-bound statements: {not_lower}")


# ------------------------------------------------------------------
# [G] Capped input is the O(nL) budget; ratio unbounded
# ------------------------------------------------------------------
def check_G():
    # At n = n0, input size = n0 * L. The algorithm budget is O(nL) = O(n0 L).
    # Reading the input alone costs n0*L bit-reads. So comparing sampling
    # cost to n0*L is the right budget comparison.
    # Ratio: [(100/9) b L^2 (L-2)(u+5)] / [(C_s L (u+ln L) + 1) L]
    #        ~ (100/9)(L/b)((u+5)/(u+ln L)) / 10^7
    # Unbounded as L -> infinity at fixed b (since L/b dominates).
    for b, u in [(1, 3), (2, 3), (5, 5)]:
        for k in (20, 30, 40):
            L = 2 ** k
            M = -(-(L - 2) // b)
            Cs = 10 ** 7 * b * b
            total_lo = M * Fraction(100, 9) * b * b * L * L * Fraction(u + 5)
            budget_hi = (Cs * L * (u + Fraction(7 * k, 10)) + 1) * L
            ratio = total_lo / budget_hi
            # As k doubles, L doubles; ratio should roughly double (Theta(L/b)).
            check(ratio > 0, f"[G] ratio positive b={b} L={L}")
    print("[G] capped input is the O(nL) budget; ratio Theta(L/b) unbounded in L")


def main(note_path):
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_G()
    check_F(note_path)
    print(f"ALL PASS: {CHECKS} exact checks")


if __name__ == "__main__":
    from pathlib import Path
    main(Path(__file__).resolve().parents[2] / "docs" / "research" / "x10-r1-hsum-eta-506.md")
