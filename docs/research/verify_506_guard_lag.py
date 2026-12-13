#!/usr/bin/env python3
"""Exact finite checks for the lag form of D (Proposition 1.3) and the U' decision.

Standard library and fractions.Fraction only: exact arithmetic, no random
source, no floating point in any decision.  These are finite instances, not a
substitute for the kernel proofs in
AssemblyP1/Noisy5BLGuardRandomRepair.lean.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

DNA = ("A", "C", "G", "T")


def window(word: tuple[str, ...], L: int, t: int) -> tuple[str, ...]:
    h = len(word)
    return tuple(word[(t + i) % h] for i in range(L))


def letter_count(w: tuple[str, ...], a: str) -> int:
    return sum(1 for x in w if x == a)


def genome_freq(word: tuple[str, ...], a: str) -> Fraction:
    return Fraction(letter_count(word, a), len(word))


def wblock(word: tuple[str, ...], L: int) -> Fraction:
    h = len(word)
    total = Fraction(0)
    for t in range(h):
        w = window(word, L, t)
        for a in DNA:
            total += (letter_count(w, a) - L * genome_freq(word, a)) ** 2
    return total / h


def lag(word: tuple[str, ...], k: int, a: str) -> Fraction:
    h = len(word)
    count = sum(1 for i in range(h) if word[i] == a and word[(i + k) % h] == a)
    return Fraction(count, h) - genome_freq(word, a) ** 2


def lag_rhs(word: tuple[str, ...], L: int) -> Fraction:
    total = Fraction(0)
    for a in DNA:
        p = genome_freq(word, a)
        inner = Fraction(0)
        for k in range(1, L):
            inner += (L - k) * lag(word, k, a)
        total += L * p * (1 - p) + 2 * inner
    return total


def check_sliding_window() -> None:
    # Deterministic test functions f on the cycle, not random ones.
    for h in range(2, 7):
        for seed in range(3):
            f = [Fraction((7 * t + 3 * seed + t * t) % 11) - Fraction(5) for t in range(h)]
            for L in range(0, 9):
                lhs = sum(
                    sum(f[(t + i) % h] for i in range(L)) ** 2 for t in range(h)
                )
                rhs = L * sum(x * x for x in f)
                for d in range(1, L):
                    lag_sum = sum(f[t] * f[(t + d) % h] for t in range(h))
                    rhs += 2 * (L - d) * lag_sum
                if lhs != rhs:
                    raise AssertionError((h, seed, L, lhs, rhs))
    print("[ok] sliding-window identity for h=2..6, 3 deterministic f, L=0..8")


def check_proposition_1_3() -> None:
    checked = 0
    for h in range(2, 6):
        for word in product(DNA, repeat=h):
            for L in range(0, 10):
                if wblock(word, L) != lag_rhs(word, L):
                    raise AssertionError((word, L, wblock(word, L), lag_rhs(word, L)))
                checked += 1
    print(f"[ok] Proposition 1.3: W_block = lag form on {checked} (word, L) instances")


def check_lag_zero() -> None:
    for h in range(2, 6):
        for word in product(DNA, repeat=h):
            for a in DNA:
                p = genome_freq(word, a)
                if lag(word, 0, a) != p * (1 - p):
                    raise AssertionError((word, a))
    print("[ok] r_0(a) = p_a (1 - p_a) on all words of length 2..5")


def check_counterexample_instance() -> None:
    word = tuple("A" * 13 + "C" * 14)
    L = 18
    direct = wblock(word, L)
    structural = lag_rhs(word, L)
    if direct != Fraction(68, 3) or structural != Fraction(68, 3):
        raise AssertionError((direct, structural))
    print("[ok] S=A^13 C^14, L=18: W_block = lag form = 68/3")


def check_theta_and_thresholds() -> None:
    for L in range(2, 50):
        theta = Fraction(29 * L, 300) + Fraction(49 * L, 450)
        t = Fraction(49 * L, 900)
        if theta != Fraction(29 * L, 300) + 2 * t:
            raise AssertionError(L)
        if not (Fraction(29 * L, 300) < theta):
            raise AssertionError(L)
    # The internal constant checks of U_sound and U_tail (Lean h1/h2/hA/hA2).
    if not (Fraction(7, 6) <= Fraction(2**200 * 2401 * 2, 103680000 * 52500)):
        raise AssertionError("U_sound constant")
    if not (2 <= Fraction(2**29 * 2401, 1440000 * (8 + Fraction(49, 1800)))):
        raise AssertionError("U_tail first constant")
    if not (2 <= Fraction(2**29 * 2401, 5760000 * (Fraction(1, 2) + Fraction(49, 3600)))):
        raise AssertionError("U_tail second constant")
    print("[ok] Theta = 29L/300 + 2t = 29L/300 + 49L/450 for L=2..49")
    print("[ok] internal constants of U_sound (7/6) and U_tail (2, 2) hold exactly")


def check_decision_semantics() -> None:
    # PsiU = Other and U' <= Theta, on a tiny grid of Ustat-independent data.
    for L in (2, 3):
        theta = Fraction(29 * L, 300) + Fraction(49 * L, 450)
        for uval in (theta - 1, theta, theta + 1):
            for other in (False, True):
                psi = other and uval <= theta
                if psi != (other and (not (theta < uval))):
                    raise AssertionError((L, uval, other))
    print("[ok] PsiU = Other and U' <= Theta on a small (L, U', Other) grid")


def main() -> int:
    check_sliding_window()
    check_proposition_1_3()
    check_lag_zero()
    check_counterexample_instance()
    check_theta_and_thresholds()
    check_decision_semantics()
    print("OK: all guard-lag checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
