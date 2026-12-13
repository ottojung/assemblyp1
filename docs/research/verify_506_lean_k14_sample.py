#!/usr/bin/env python3
"""Finite exact checks for the r = 15 sample-bound constants (#506).

Standard library only (fractions.Fraction); exact arithmetic; no randomness,
no floating point in any decision.

[A] alpha = 59/56: alpha^15 <= 2.19, alpha^30 <= 4.79 and
    C_15 = 8 * 225 * alpha^30 + (8/3) * alpha^15 <= 8628.
[B] with log 2 <= 7/10 and log 4 = 2 log 2, the linear threshold comparison
    8628 * (7/10 + 15*(7/5) + u*(7/10)) <= 9000 * (u + 22) holds for all
    u >= 0 (checked by comparing slope and intercept exactly).
[C] the Bernstein denominator identity as linear forms in V and B:
    4 * (2 V + 2*(2B)*(1/2)/3) = 8 V + (8/3) B.
[D] 4^15 = 1073741824 and the exact cancellation
    2 * 4^15 * (delta / (2 * 4^15)) = delta.
"""

from fractions import Fraction as F


def main() -> int:
    alpha = F(59, 56)

    # [A]
    a15 = alpha ** 15
    a30 = alpha ** 30
    C15 = 8 * 225 * a30 + F(8, 3) * a15
    assert a15 <= F("2.19"), a15
    assert a30 <= F("4.79"), a30
    assert C15 <= 8628, C15
    print(f"[ok] [A] alpha^15 <= 2.19, alpha^30 <= 4.79, C_15 = {float(C15):.6f} <= 8628")

    # [B]: 8628*(217/10 + 7u/10) <= 9000u + 198000 for u >= 0
    intercept = F(8628) * F(217, 10)
    slope = F(8628) * F(7, 10)
    assert intercept <= 198000, intercept
    assert slope <= 9000, slope
    print(f"[ok] [B] threshold: intercept {float(intercept):.1f} <= 198000, slope {float(slope):.1f} <= 9000")

    # [C]: linear forms (coef of V, coef of B)
    lhs = (4 * F(2), 4 * F(2 * 2 * F(1, 2), 3))
    rhs = (F(8), F(8, 3))
    assert lhs == rhs, (lhs, rhs)
    print("[ok] [C] 4*(2V + 2*(2B)*(1/2)/3) = 8V + (8/3)B")

    # [D]
    q = 4 ** 15
    assert q == 1073741824
    for delta in (F(1, 8), F(1, 10), F(1, 1000)):
        assert 2 * q * (delta / (2 * q)) == delta
    print(f"[ok] [D] 4^15 = {q}; 2*4^15*(delta/(2*4^15)) = delta exactly")

    print("OK: r = 15 sample-bound finite checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
