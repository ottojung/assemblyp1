#!/usr/bin/env python3
"""Finite checks for the #506 selector-composition note.

Standard library only.  These are exact integer/rational computations and
small-case checks, not proofs of the unbounded analytical claims they
accompany (docs/research/selector-composition-506.md).

Blocks
  1. regime geometry: K >= 6L/5 > L, dense/near-full/B=L disjointness
  2. scale orderings: L^3 t >= L(t+b) and B^4 t/L >= L^3 t for B > L
  3. dispatch: small n admits no B > L ceiling, large B > L forces U >= L
  4. union arithmetic: k 2^-(t+ceil(log2 k)) <= 2^-t and overhead <= 7/3
  5. Chebyshev accounting for the count-one length certificate
  6. explicit conflict examples
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt

V = Fraction(3307, 3136)

checks = 0


def check(condition: bool, label: str) -> None:
    global checks
    checks += 1
    if not condition:
        raise SystemExit(f"FAILED: {label}")


def ceil_sqrt_frac(x: Fraction) -> int:
    """Smallest integer k with k^2 >= x."""
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    """K = ceil(L sqrt(V^L)) as in the dense notes."""
    return ceil_sqrt_frac(L * L * V ** L)


def ceil_log2(x: int) -> int:
    b = 0
    while (1 << b) < x:
        b += 1
    return b


def block1_regime_geometry() -> None:
    print("[1] regime geometry")
    for L in range(2, 201):
        K = K_of(L)
        check(5 * K >= 6 * L, f"K >= 6L/5 at L={L}")
        check(K > L, f"K > L at L={L}")
        # near-full truths h < 6L/5 are not dense
        h_max = (6 * L - 1) // 5
        check(5 * h_max < 6 * L, f"h_max is near-full at L={L}")
        check(h_max < K, f"near-full below K at L={L}")
        # h = L is neither dense nor beyond L
        check(L < K, f"h=L below dense at L={L}")
    print(f"    L=2..200: K>=6L/5 and K>L; dense disjoint from near-full and h=L")


def block2_scale_orderings() -> None:
    print("[2] scale orderings")
    for L in range(2, 201):
        b = ceil_log2(L)
        for t in range(3, 65):
            lhs = L ** 3 * t
            rhs = L * (t + b)
            check(lhs >= rhs, f"L^3 t >= L(t+b) at L={L}, t={t}")
            for B in range(L + 1, L + 21):
                check(B ** 4 * t >= L ** 4 * t,
                      f"B^4 t >= L^4 t at L={L}, B={B}, t={t}")
                # B^4 t / L >= L^3 t exactly
                check(B ** 4 >= L ** 4, f"B^4/L >= L^3 at L={L}, B={B}")
    print(f"    L=2..200, t=3..64, B=L+1..L+20: both orderings hold")


def block3_dispatch() -> None:
    print("[3] dispatch")
    for L in range(2, 201):
        b = ceil_log2(L)
        for t in range(3, 65):
            # B = L budget: no B > L ceiling is affordable at n = L(t+b)
            n_small = L * (t + b)
            for B in range(L + 1, L + 21):
                check(B ** 4 * t > n_small * L,
                      f"B>L unaffordable at B=L scale, L={L}, t={t}")
            # if n < L^3 t then no B > L satisfies nL >= B^4 t
            n = L ** 3 * t - 1
            for B in range(L + 1, L + 21):
                check(n * L < B ** 4 * t,
                      f"U<L excludes B>L, L={L}, t={t}, B={B}")
    print(f"    n < L^3 t excludes every B>L ceiling; n >= B^4 t/L forces U>=L")


def block4_union() -> None:
    print("[4] union arithmetic")
    for k in range(1, 17):
        s = ceil_log2(k)
        check(k <= 1 << s, f"k <= 2^s at k={k}")
        for t in range(3, 65):
            # k * 2^-(t+s) <= 2^-t  <=>  k <= 2^s
            check(k * (1 << t) <= (1 << (t + s)), f"union at k={k}, t={t}")
            check(3 * s <= 4 * t, f"overhead at k={k}, t={t}")
    print(f"    k=1..16, t=3..64: union bound and (t+s)/t <= 7/3")


def block5_chebyshev() -> None:
    print("[5] Chebyshev accounting")
    for L in range(2, 201):
        # half-gap target: sd^2 = 2/(h m) <= 1/(4 L^2 (L+1)^2), and h >= L
        # gives the sufficient condition m >= 8 L (L+1)^2 >= 8 L^3.
        check(8 * L * (L + 1) ** 2 >= 8 * L ** 3,
              f"Chebyshev sample bound gives Omega(L^3) at L={L}")
    print(f"    L=2..200: separating 1/L from 1/(L+1) needs m = Omega(L^3)")


def block6_examples() -> None:
    print("[6] explicit conflict examples")
    examples = [(64, 3), (16, 3), (100, 3)]
    for L, t in examples:
        b = ceil_log2(L)
        small = L * (t + b)
        large = L ** 3 * t
        check(small < large, f"B=L scale below B>L guard at L={L}")
        print(f"    L={L}, t={t}: B=L scale {small} < B>L guard {large}"
              f" (ratio {large // small})")


def main() -> None:
    block1_regime_geometry()
    block2_scale_orderings()
    block3_dispatch()
    block4_union()
    block5_chebyshev()
    block6_examples()
    print(f"all {checks} checks passed")


if __name__ == "__main__":
    main()
