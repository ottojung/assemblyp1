#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g01-witness4-506.md.

Checks constants; the witness-family structure (gcd(h,h')=1, f_* = (-1,1,0,0),
count gcd 1); the R3 beta lower bound for two-block words at L=1e9; R2 at the
chosen L; and the general-k drift inequality L > m*(Q_B*g0^2 - 4).
Stdlib only, deterministic. --mutate changes G0 and is caught.
"""
from __future__ import annotations

import math
import sys


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def constants(mutate: bool = False):
    C = 300_000_000_000_000
    v5 = 45472 / 855
    c_B = math.log(2) / (684 * v5)
    kappa = 18.08 / (C * c_B)
    G0 = 0.0111 * C
    Q_LC = 4.2e-4 * C
    Q_B = 2.1e7
    if mutate:
        G0 = G0 * 1.01
    return kappa, G0, Q_LC, Q_B


def run(mutate: bool = False) -> None:
    kappa, G0, Q_LC, Q_B = constants(mutate)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)
    check("G0", abs(G0 - 3.33e12) < 1e9)
    check("Q_LC", abs(Q_LC - 1.26e11) < 1e3)
    check("Q_B", Q_B == 2.1e7)

    L = 1_000_000_000
    B = 2 ** 20_000
    h = B - 1
    h2 = B - 3
    p = B // 2
    q = B // 2 - 1
    p2 = B // 2 - 1
    q2 = B // 2 - 2

    check("gcd(h,h')", math.gcd(h, h2) == 1)
    check("f_* entries", h2 * p - h * p2 == -1 and h2 * q - h * q2 == 1)
    check("count gcd 1", math.gcd(p - L + 1, q - L + 1) == 1)

    # R3 beta lower bound for a two-block word A^p C^q (p,q >= L)
    var_lower = max(0.0, (p - L + 1) * L * L / h - (L * p / h) ** 2)
    beta_lower = 2 * var_lower / L
    check("R3 beta lower > 2.1e7", beta_lower > 2.1e7)

    # R2
    lcm_over_B2 = ((B - 1) * (B - 3)) / (B * B)
    check("R2", L * lcm_over_B2 ** 2 > 5.5e8)

    # general-k drift algebra: L > m*(Q_B*g0^2 - 4)
    for (L, g0, m) in [(10**9, 2, 1), (10**9, 3, 2)]:
        check(f"gk drift L > m*(Q_B*g0^2-4) {L} {g0} {m}",
              L > m * (Q_B * g0 * g0 - 4))

    print("OK")


def main() -> None:
    run(mutate=False)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        raise SystemExit(1)
    main()
