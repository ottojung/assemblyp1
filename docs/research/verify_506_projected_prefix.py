"""Finite checks of the projected dense-prefix certificate's arithmetic."""

from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random

from verify_506_dense_prefix import bits, floor


def weighted_coordinate(mass, anchor, scale):
    target = scale**2 * mass**2 / anchor
    low, high = 0, 4 * scale + 1
    while high - low > 1:
        middle = (high + low) // 2
        if middle**2 <= target:
            low = middle
        else:
            high = middle
    assert low == isqrt(floor(target))
    return low


def check_projections():
    rng = Random(506)
    cases = 0
    for bins in (4, 12, 35):
        for holdout in (2, 37, 10**9):
            scale = 1 << bits(10**4 * holdout * bins)
            error = Fraction(1, 100 * holdout)
            weights = [[rng.randint(10, 19) for _ in range(bins)] for _ in range(6)]
            laws = [[Fraction(weight, sum(row)) for weight in row] for row in weights]
            anchor = laws[0]
            vectors = [
                [weighted_coordinate(mass, ref, scale) for mass, ref in zip(law, anchor)]
                for law in laws
            ]
            signs = [[rng.choice((-1, 1)) for _ in range(bins)] for _ in range(256)]
            projected = [[sum(a * x for a, x in zip(row, vector)) for row in signs] for vector in vectors]
            for i, j in combinations(range(len(laws)), 2):
                distance = sum((x - y) ** 2 / ref for x, y, ref in zip(laws[i], laws[j], anchor))
                chi_square = sum((x - y) ** 2 / x for x, y in zip(laws[i], laws[j]))
                quantized = Fraction(sum((x - y) ** 2 for x, y in zip(vectors[i], vectors[j])), scale**2)
                distorted = Fraction(
                    sum((x - y) ** 2 for x, y in zip(projected[i], projected[j])),
                    len(signs) * scale**2,
                )
                assert distance / 4 <= chi_square <= 4 * distance
                assert abs(distance - quantized) <= error
                assert quantized / 2 <= distorted <= 3 * quantized / 2
                lower = max(0, distorted / 2 - error)
                assert distance / 4 - 5 * error / 4 <= lower <= distance
                cases += 1
    return cases


def check_certificates():
    cases = 0
    for candidates in range(2, 101):
        width = bits(16 * (candidates + 1))
        for t in (3, 5, 100, 10000):
            row_weight = 0
            for rank in range(1, candidates):
                log_rank_floor = (rank + 1).bit_length() - 1
                log_rank_ceil = bits(rank + 1)
                exponent = floor(Fraction(2**20, 64 * 288) * (t + log_rank_floor)) - 2
                assert exponent >= t + 2 * log_rank_ceil + 8
                row_weight += 1 << max(0, width + 1 + t - exponent)
                assert row_weight <= 1 << (width - 2)
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"Checked {check_projections()} projected distances and {check_certificates()} certificate ranks")
