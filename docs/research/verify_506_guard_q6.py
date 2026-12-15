#!/usr/bin/env python3
"""Finite exact checks for docs/research/lean-506-guard-q6-506.md (#506, M3).

Standard library only (`fractions.Fraction` for exact rational arithmetic);
no randomness, no floating point in any decision.

Checks:
  [A] the sharper `(Q)` binomial tail for u = 3..300:
      C(6u+25, 3u+13) * (6u+25/(49(u+2)))^(3u+13) <= 2^-(u+4);
      reports the smallest exact margin;
  [B] the failure allocations: for u = 3..300,
      large-L 3*2^-(u+2) + 2^-(u+3) + 2^-(u+4) = 15*2^-(u+4) <= 2^-u,
      small-L 3*2^-(u+2) + 2^-(u+3) + 2^-(u+34) <= 2^-u;
  [C] the two base inequalities of the kernel proof of [A]:
      2^7 <= (245/43)^3, 2^50 <= 5^22 <= (245/43)^22, and
      2^(7u+29) <= (245/43)^(3u+13) for u = 3..300 (exact, no floating point);
  [D] the `(S)`-threshold chain: 14*10^6 <= 2^29 and 34 <= 13u for u >= 3
      (so 34 <= 13u + 13 ln L for every L >= 1).
"""

from fractions import Fraction
import math

fails = 0


def check(name, ok, detail=""):
    global fails
    if ok:
        print("[ok] " + name + (" " + detail if detail else ""))
    else:
        fails += 1
        print("[FAIL] " + name + (" " + detail if detail else ""))


def half(k):
    return Fraction(1, 2**k)


def main():
    # [A] sharper (Q) tail, exact rational arithmetic.
    worst = None
    worst_u = None
    for u in range(3, 301):
        G = 6 * u + 25
        k = G // 2 + 1
        assert k == 3 * u + 13
        q = Fraction(G, 49 * (u + 2))
        lhs = math.comb(G, k) * q**k
        bound = half(u + 4)
        ratio = bound / lhs
        if worst is None or ratio < worst:
            worst, worst_u = ratio, u
        if not lhs <= bound:
            check("[A] u=%d" % u, False, "%s > %s" % (lhs, bound))
            break
    else:
        check("[A] binomial tail C(6u+25,3u+13)(6u+25/(49(u+2)))^(3u+13) <= 2^-(u+4), u=3..300",
              True, "(tightest at u=%d, exact ratio %s)" % (worst_u, float(worst)))

    # [B] failure allocations.
    for u in range(3, 301):
        large = 3 * half(u + 2) + half(u + 3) + half(u + 4)
        small = 3 * half(u + 2) + half(u + 3) + half(u + 34)
        if not (large == 15 * half(u + 4) and large <= half(u)):
            check("[B] large-L allocation u=%d" % u, False, str(large))
            break
        if not small <= half(u):
            check("[B] small-L allocation u=%d" % u, False, str(small))
            break
    else:
        check("[B] large-L 3*2^-(u+2)+2^-(u+3)+2^-(u+4) = 15*2^-(u+4) <= 2^-u; "
              "small-L 3*2^-(u+2)+2^-(u+3)+2^-(u+34) <= 2^-u for u=3..300", True)

    # [C] base inequalities of the kernel proof, exact.
    r = Fraction(245, 43)
    check("[C] 2^7 <= (245/43)^3", 2**7 <= r**3)
    check("[C] 2^50 <= 5^22 <= (245/43)^22", 2**50 <= 5**22 <= r**22)
    okc = all(2 ** (7 * u + 29) <= r ** (3 * u + 13) for u in range(3, 301))
    check("[C] 2^(7u+29) <= (245/43)^(3u+13), u=3..300", okc)

    # [D] (S)-threshold chain.
    check("[D] 14*10^6 <= 2^29", 14 * 10**6 <= 2**29)
    check("[D] 34 <= 13u for u >= 3", all(34 <= 13 * u for u in range(3, 301)))

    print("OK" if fails == 0 else "FAILED (%d)" % fails)
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
