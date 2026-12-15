#!/usr/bin/env python3
"""Independent verification for the review of the guard-q4 Lean work
(docs/research/lean-506-guard-q4-review.md, #506 milestone 3, epsilon = 1/20).

Everything is exact: fractions.Fraction and integers only, no floating point
in any decision.

[A] The numeric content of `binom_tail_le`, checked independently for
    u = 3..200 (the packet range; the Lean proof covers all u >= 3):
        G = GQ u = 6u+25,  k = G/2+1 = 3u+13,  q = G/(49(u+2)),
        C(G,k) * q^k <= 2^-(u+2).
[B] The proof ingredients of `binom_tail_le`:
        q <= 43/245 for u >= 3,
        C(G,k) <= 2^G,
        2^48 <= (245/43)^22 (base u = 3),
        2^7 <= (245/43)^3 (induction step),
    and the induction consequence 2^(7u+27) <= (245/43)^(3u+13).
[C] Non-vacuity of `avgP_bad_group_le` where the guard uses it: for
    L >= 18, u >= 3 and gate L u n = true, i.e.
    n >= 10^7 L (u + ceil(log2 L) + 3), every qGroup block s satisfies
    |s| != 0 and n <= 2 G |s|.  The group sizes of the balanced partition
    are floor(n/G) or ceil(n/G), so |s| >= floor(n/G), and it suffices that
    n >= 2G and floor(n/G) >= 1; both follow from the gate bound.  We check
    the two elementary reductions exactly for a grid of (L,u,n) including
    the worst cases:
        floor(n/G) >= 1  and  2*G*floor(n/G) >= n.
"""

from fractions import Fraction
from math import comb, floor, log2

GQ = lambda u: 6 * u + 25


def check_binom_tail(u_values):
    tightest = None
    for u in u_values:
        G = GQ(u)
        k = G // 2 + 1
        q = Fraction(G, 49 * (u + 2))
        lhs = comb(G, k) * q ** k
        rhs = Fraction(1, 2 ** (u + 2))
        assert lhs <= rhs, (u, float(lhs), float(rhs))
        margin = rhs / lhs  # >= 1
        if tightest is None or margin < tightest[1]:
            tightest = (u, margin)
    print(f"[A] C(G,k) q^k <= 2^-(u+2) for u = {u_values[0]}..{u_values[-1]}: OK")
    print(f"    tightest at u = {tightest[0]}, 2^-(u+2)/(C q^k) = "
          f"{float(tightest[1]):.6f}")
    return tightest


def check_proof_ingredients(u_values):
    for u in u_values:
        G = GQ(u)
        k = G // 2 + 1
        q = Fraction(G, 49 * (u + 2))
        assert q <= Fraction(43, 245), u
        assert comb(G, k) <= 2 ** G, u
    assert 2 ** 48 <= Fraction(245, 43) ** 22
    assert 2 ** 7 <= Fraction(245, 43) ** 3
    for u in u_values:
        assert 2 ** (7 * u + 27) <= Fraction(245, 43) ** (3 * u + 13), u
    print("[B] q <= 43/245, C(G,k) <= 2^G, base 2^48 <= (245/43)^22,")
    print("    2^7 <= (245/43)^3 and 2^(7u+27) <= (245/43)^(3u+13): OK")


def check_nonvacuous():
    # Worst case of n/G is at the smallest n allowed by the gate; the gate
    # bound is increasing in u quickly enough that the minimum of
    # n/G over u >= 3 is at u = 3, n = 10^7 L (u + ceil(log2 L) + 3).
    checked = 0
    for L in list(range(18, 41)) + [64, 100, 1000, 10 ** 6]:
        for u in [3, 4, 5, 10, 100, 10 ** 3, 10 ** 6]:
            n = 10 ** 7 * L * (u + (L - 1).bit_length() + 3)
            G = GQ(u)
            m_min = n // G
            assert m_min >= 1, (L, u, n)
            assert n <= 2 * G * m_min, (L, u, n, G, m_min)
            # also the exact balanced group sizes at the boundary groups
            for j in sorted({0, 1, G // 2, G - 2, G - 1}):
                m = ((j + 1) * n) // G - (j * n) // G
                assert m != 0 and n <= 2 * G * m, (L, u, n, j, m)
                checked += 1
    print(f"[C] under the gate, every qGroup block has |s| != 0 and "
          f"n <= 2 G |s|: OK ({checked} blocks checked)")


def main():
    u_values = list(range(3, 201))
    check_binom_tail(u_values)
    check_proof_ingredients(u_values)
    check_nonvacuous()
    print("all exact checks passed")


if __name__ == "__main__":
    main()
