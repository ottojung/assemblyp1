#!/usr/bin/env python3
"""Independent exact checks for the audit of the r = 15 sample-bound Lean work (#506).

Standard library only (fractions.Fraction); no floating point in any decision.
This re-derives, independently of the shipped verifier, the arithmetic used by
AssemblyP1/X10K14Sample.lean and the read-count comparison with N*.

[A] alpha = 59/56: alpha^15 <= 2.19, alpha^30 <= 4.79,
    C_15 = 8*225*alpha^30 + (8/3)*alpha^15 <= 8628.
[B] threshold: with log 2 <= 7/10 and log 4 = 2 log 2 <= 7/5,
    9000 >= (7/10) C_15 (slope) and 9000*25 >= C_15*34*(7/10) (value at u=3),
    and the linear comparison 8628*(217/10 + 7u/10) <= 9000(u+22) for u >= 0.
[C] Bernstein denominator identity as linear forms in V and B:
    4*(2V + 2*(2B)*(1/2)/3) = 8V + (8/3)B.
[D] 4^15 = 1073741824 and 2*4^15*(delta/(2*4^15)) = delta exactly.
[E] N* comparison: from the merged k14 note's input N* >= 10^-8 L (u + ln L)
    (composition3 X5(1), X5(3)), the read gate 9000 L (u+22) and the
    tensor-work gate 10^11/L are both <= 10^18 N* for u >= 3, L >= 15.
"""

from fractions import Fraction as F


def main() -> int:
    alpha = F(59, 56)

    # [A] constants
    a15 = alpha ** 15
    a30 = alpha ** 30
    V15 = 225 * a30
    B15 = a15
    C15 = 8 * V15 + F(8, 3) * B15
    assert a15 <= F("2.19"), a15
    assert a30 <= F("4.79"), a30
    assert C15 <= 8628, C15
    print(f"[ok] [A] alpha^15 <= 2.19, alpha^30 <= 4.79, C_15 = {float(C15):.6f} <= 8628")

    # [B] threshold comparison, exact at the slope and at u = 3
    log2 = F(7, 10)
    log4 = 2 * log2
    assert 9000 >= log2 * C15, (9000, log2 * C15)
    assert 9000 * 25 >= C15 * (31 * log2 + 3 * log2), (9000 * 25, C15 * 34 * log2)
    intercept = F(8628) * (log2 + 15 * log4)
    slope = F(8628) * log2
    assert intercept <= 198000, intercept
    assert slope <= 9000, slope
    print(f"[ok] [B] threshold: 9000 >= (7/10)C_15, 9000*25 >= C_15*34*(7/10);"
          f" 8628-form intercept {float(intercept):.1f} <= 198000, slope {float(slope):.1f} <= 9000")

    # [C] Bernstein denominator identity, as pairs (coefficient of V, of B)
    lhs = (4 * F(2), 4 * F(2 * 2 * F(1, 2), 3))
    rhs = (F(8), F(8, 3))
    assert lhs == rhs, (lhs, rhs)
    print("[ok] [C] 4*(2V + 2*(2B)*(1/2)/3) = 8V + (8/3)B")

    # [D] union bound cancellation
    q = 4 ** 15
    assert q == 1073741824
    for delta in (F(1, 8), F(1, 10), F(1, 1000)):
        assert 2 * q * (delta / (2 * q)) == delta
    print(f"[ok] [D] 4^15 = {q}; 2*4^15*(delta/(2*4^15)) = delta exactly")

    # [E] read-count gate against N*
    # Input (merged k14 note): N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L (u + ln L).
    # The only transcendental comparison is ln L >= 2 for L >= 15 (e^2 < 15).
    # 9000(u+22) <= 10^10 (u+2) for u >= 3, as exact linear forms:
    assert 9000 * 25 <= 10 ** 10 * 5, 9000 * 25          # value at u = 3
    assert 9000 <= 10 ** 10                              # slope in u
    # Hence 9000 L (u+22) <= 10^10 L (u+lnL) <= 10^18 N* .
    # The merged note's intermediate form 9000 L(u+22) <= 72000 L(u+lnL):
    assert 9000 * 25 <= 72000 * 5 and 9000 <= 72000
    assert 72000 * 10 ** 8 <= 10 ** 18
    # Tensor-work gate 10^11/L <= 10^18 N*, using N* >= 10^-8 L(u+lnL) >= 3*10^-8 L
    # (u >= 3, ln L >= 0) and L >= 2:
    assert 10 ** 11 <= 3 * 10 ** 10 * 4
    print("[ok] [E] 9000 L(u+22) <= 10^10 L(u+lnL) <= 10^18 N* and 10^11/L <= 10^18 N*"
          " for u >= 3, L >= 15 (so L >= 2)")

    print("OK: independent r = 15 sample-bound audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
