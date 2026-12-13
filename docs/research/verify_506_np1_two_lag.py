#!/usr/bin/env python3
"""Exact finite checks for the two-lag characterization and noisy test."""

from collections import Counter
from fractions import Fraction
from itertools import product


def lag_mismatches(word, lag):
    return sum(a != b for a, b in zip(word, word[lag:] + word[:lag]))


def edits_to_period(word, period):
    # The best periodic approximation takes a most frequent letter per residue.
    return len(word) - sum(
        max(Counter(word[residue::period]).values()) for residue in range(period)
    )


def check_structure():
    cases = 0
    for length in range(4, 10):
        periods = [p for p in range(1, length // 4 + 1) if length % p == 0]
        for word in product(range(3), repeat=length):
            for period in periods:
                lag_test = lag_mismatches(word, period) == lag_mismatches(word, 2 * period) == 2
                assert lag_test == (edits_to_period(word, period) == 1), (word, period)
                cases += 1

    # A run of two defects can have exactly two transitions at the first lag.
    two_defects = (0, 0, 1, 1)
    assert lag_mismatches(two_defects, 1) == 2
    assert lag_mismatches(two_defects, 2) == 4
    return cases


def check_channel_and_test():
    def noise(clean, observed):
        return Fraction(19, 20) if clean == observed else Fraction(1, 60)

    alphabet = range(4)
    lam = Fraction(14, 15)
    for clean_a, clean_b in product(alphabet, repeat=2):
        mismatch = sum(
            noise(clean_a, a) * noise(clean_b, b)
            for a, b in product(alphabet, repeat=2) if a != b
        )
        assert mismatch == Fraction(29, 300) + lam ** 2 * (clean_a != clean_b)

    assert lam ** 4 > Fraction(3, 4)
    assert Fraction(4, 3) * 2 ** 29 * 10 ** 8 <= 2 ** 56
    assert 6400 * 10 ** 8 * 5 < 2 ** 203
    assert 5 * 2 ** 200 < 2 ** 203
    assert 5 * 3 * 10 ** 12 < 2 ** 56
    assert 5 * 3 * 10 ** 13 < 2 ** 208
    assert 10 <= 2 ** 4
    assert 125 * 2 ** 208 < 2 ** 4148
    assert 4 * 10 ** 5 * 10 ** 8 < 2 ** 4148

    # When n=900 the raw totals corresponding to the target and its two
    # half-unit endpoints are integers, so boundary handling can be exact.
    n = 900
    for length in (4, 5, 100, 2000):
        center = 87 * length + 1568
        for total in (center - 393, center - 392, center - 391, center,
                      center + 391, center + 392, center + 393):
            from_integer_test = abs(900 * total - n * center) < 392 * n
            clean = (Fraction(total, n) - Fraction(29 * length, 300)) / lam ** 2
            assert from_integer_test == (Fraction(3, 2) < clean < Fraction(5, 2))


if __name__ == "__main__":
    cases = check_structure()
    check_channel_and_test()
    print(f"NP1 two-lag certificate checks passed ({cases} structural cases)")
