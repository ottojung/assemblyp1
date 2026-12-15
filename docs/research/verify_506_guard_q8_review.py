#!/usr/bin/env python3
"""Independent finite checks for the review of the Q8 guard pack (#506).

Standard library only; exact integer/Fraction arithmetic; no randomness; no
floating point in any decision.  These are arithmetic sanity checks of claims
collected in lean-506-guard-q8-review-506.md; they are not a proof, they do not
re-check the Lean kernel, and they are not evidence beyond the listed
instances.

  [A] the two squaring rules on exact (perfect-square) thresholds;
  [B] the integer cross-multiplication of Frac.sqLe decides q^2 <= t;
  [C] the (Q) charge 8u+8 of stageCost is below GQ u = 6u+25 exactly for
      3 <= u <= 8, and GQ u <= 16u+64 for every u >= 0;
  [D] stageCost(n,L,u) <= 1024*(n*L) + L + 64 on a grid of gate-satisfying
      inputs (including the smallest gate-satisfying n for each L,u) and
      below the gate;
  [E] the smallest gate-satisfying n at L=2,u=3, and W >= 35 there;
  [F] the small-L constants 59^16, 56^16, 2*59^16, 64^16.
"""

from fractions import Fraction


def ceil_log2(L):
    k = 0
    while 2 ** k < L:
        k += 1
    return k


def gate(n, L, u):
    return 10 ** 7 * L * (u + ceil_log2(L) + 3) <= n


def wbits(n, L):
    m = n * L + L + 2
    k = 0
    while 2 ** (k + 1) <= m:
        k += 1
    return k + 8


def stage_cost(n, L, u):
    c = 4 + (L * L + 2 * L + 4) + (8 * (n * L) + 8)
    c += 16 * (n * L) + 16 * (L * L) + 8
    c += 8 * u + 8
    c += 200 * (n * L) + 4 if L <= 17 else 0
    return c + 8 + L


def main():
    ok = True

    def check(cond, msg):
        nonlocal ok
        if not cond:
            print("FAIL " + msg)
        ok = ok and cond

    def section(name, count, good):
        print(("OK   " if good else "FAIL ") + f"[{name}] {count} checks")
        if not good:
            raise SystemExit(1)

    # [A] squaring rules at exact thresholds s = sqrt t.
    total = 0
    good = True
    for s in [Fraction(0), Fraction(1), Fraction(2), Fraction(5, 2), Fraction(10)]:
        t = s * s
        for q in [Fraction(-3), Fraction(-1, 2), Fraction(0), Fraction(1, 3),
                  s - 1, s, s + 1, Fraction(7)]:
            total += 2
            good &= (q <= s) == (q <= 0 or q * q <= t)
            good &= (abs(q) <= s) == (q * q <= t)
    section("A", total, good)

    # [B] Frac.sqLe: (num^2 * t.den <= t.num * den^2) <=> (num/den)^2 <= t.num/t.den.
    total = 0
    good = True
    for num in range(-6, 7):
        for den in range(1, 6):
            for tnum in range(0, 10):
                for tden in range(1, 6):
                    total += 1
                    f = Fraction(num, den)
                    t = Fraction(tnum, tden)
                    good &= (num * num * tden <= tnum * den * den) == (f * f <= t)
    section("B", total, good)

    # [C] the (Q) charge.
    total = 0
    good = True
    for u in range(3, 9):
        total += 1
        good &= 6 * u + 25 > 8 * u + 8
    for u in [0, 1, 2, 3, 8, 9, 50, 1000]:
        total += 1
        good &= 6 * u + 25 <= 16 * u + 64
    section("C", total, good)

    # [D] the stage-cost bound.
    total = 0
    good = True
    for L in range(2, 21):
        for u in range(3, 9):
            base = 10 ** 7 * L * (u + ceil_log2(L) + 3)
            for n in [base, base + 1, 3 * base, 10 ** 6 * base]:
                total += 1
                good &= gate(n, L, u) and stage_cost(n, L, u) <= 1024 * (n * L) + L + 64
    for n, L, u in [(1, 2, 3), (5, 100, 3), (10, 17, 3)]:
        total += 1
        good &= (not gate(n, L, u)) and 4 + L <= 1024 * (n * L) + L + 64
    section("D", total, good)

    # [E] the smallest gate-satisfying n at L=2,u=3.
    total = 2
    good = gate(14 * 10 ** 7, 2, 3) and not gate(14 * 10 ** 7 - 1, 2, 3)
    good &= wbits(14 * 10 ** 7, 2) >= 35
    section("E", total, good)

    # [F] small-L constants.
    total = 4
    good = (59 ** 16 <= 2 ** 96 and 56 ** 16 <= 2 ** 96
            and 2 * 59 ** 16 <= 2 ** 97 and 64 ** 16 == 2 ** 96)
    section("F", total, good)

    print("OK" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
