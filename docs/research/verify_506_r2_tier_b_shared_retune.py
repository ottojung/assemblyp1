#!/usr/bin/env python3
"""Exact boundary, envelope, and finite witness checks for the tag-5 retune."""

from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256


def ceil_div(numerator: int, denominator: int) -> int:
    return (numerator + denominator - 1) // denominator


@dataclass(frozen=True)
class Tier:
    leader_rate: Fraction
    cap_constant: int
    fresh_multiplier: int
    separation: Fraction

    def leader_distance(self, read_length: int) -> int:
        rate = self.leader_rate
        return ceil_div(rate.numerator * read_length, rate.denominator)

    def minimum_distance(self, read_length: int) -> int:
        rate = self.separation
        return ceil_div(rate.numerator * read_length, rate.denominator) - 1


TIERS = (
    Tier(Fraction(1, 4), 30_000, 6_000, Fraction(8, 25)),
    Tier(Fraction(23, 100), 10**8, 400_000, Fraction(29, 100)),
    Tier(Fraction(23, 100), 10**8, 400_000, Fraction(13, 50)),
)


def tier_at(read_length: int, *, tier_b_starts: int) -> Tier:
    assert read_length >= 400
    if read_length < tier_b_starts:
        return TIERS[0]
    if read_length < 4000:
        return TIERS[1]
    return TIERS[2]


def check_tiers() -> None:
    for length in range(400, 4002):
        old = tier_at(length, tier_b_starts=1000)
        new = tier_at(length, tier_b_starts=410)
        old_distance = old.minimum_distance(length)
        new_distance = new.minimum_distance(length)
        changed = 410 <= length < 1000
        assert (old != new) == changed
        assert new_distance <= old_distance
        assert (new_distance < old_distance) == changed
        assert new_distance <= ceil_div(2 * length, 5) - 1
        for tier in (old, new):
            distance = tier.minimum_distance(length)
            rate = tier.separation
            boundary = rate.numerator * length - rate.denominator
            assert rate.denominator * distance >= boundary
            assert rate.denominator * (distance - 1) < boundary

    expected = {
        # length: (leader distance, cap coefficient, fresh multiplier, min distance)
        409: (103, 30_000, 6_000, 130),
        410: (95, 10**8, 400_000, 118),
        999: (230, 10**8, 400_000, 289),
        1000: (230, 10**8, 400_000, 289),
        3999: (920, 10**8, 400_000, 1159),
        4000: (920, 10**8, 400_000, 1039),
    }
    for length, parameters in expected.items():
        tier = tier_at(length, tier_b_starts=410)
        assert (
            tier.leader_distance(length),
            tier.cap_constant,
            tier.fresh_multiplier,
            tier.minimum_distance(length),
        ) == parameters, length


def check_envelope() -> None:
    c_b = Fraction(1, 52_500)
    c_full = Fraction(1, 10**8)
    dispatch_constant = 10**9
    full_dispatch_constant = 10**5
    tag_soundness = 10**13
    tag_sample_factor = 14 * 10**12
    selector_factor = 2**4148

    for tier in TIERS:
        assert 2 * tier.cap_constant * Fraction(4, 3) / c_b <= tag_sample_factor
        assert tag_soundness * c_b >= tier.cap_constant
        assert 6 * tier.cap_constant <= dispatch_constant
    assert 125 * max(tag_soundness, tag_sample_factor) <= selector_factor
    assert selector_factor * c_b >= Fraction(4, 3) * dispatch_constant
    assert selector_factor * c_full >= 4 * full_dispatch_constant
    assert 5 + 1 <= 2**4
    assert selector_factor + 1 <= 2**4149


def check_witness() -> tuple[int, int, int]:
    read_length = 410
    half_length = 246
    changes = 74
    first = [
        sha256(f"assemblyp1-tier-b-410-{index}".encode("ascii")).digest()[0] % 4
        for index in range(half_length)
    ]
    second = []
    for index, symbol in enumerate(first):
        change = (index + 1) * changes // half_length - index * changes // half_length
        second.append((symbol + change) % 4)
    assert sum(a != b for a, b in zip(first, second)) == changes
    word = bytes(first + second)
    length = len(word)
    assert 6 * read_length <= 5 * length
    assert length**2 * 3136**read_length < read_length**2 * 3307**read_length

    doubled = word + word
    overlaps = {doubled[start : start + read_length - 1] for start in range(length)}
    assert len(overlaps) == length

    minimum_by_offset = {}
    # The complementary offset has the same minimum after translating the start.
    for offset in range(1, length // 2 + 1):
        mismatch = [int(word[i] != word[(i + offset) % length]) for i in range(length)]
        repeated = mismatch + mismatch
        distance = sum(mismatch[:read_length])
        minimum = distance
        for start in range(1, length):
            distance += repeated[start + read_length - 1] - repeated[start - 1]
            minimum = min(minimum, distance)
        minimum_by_offset[offset] = minimum
    minimum_distance = minimum_by_offset.pop(half_length)
    assert minimum_distance == 123
    assert min(minimum_by_offset.values()) == 263

    old_minimum = tier_at(read_length, tier_b_starts=1000).minimum_distance(read_length)
    new_minimum = tier_at(read_length, tier_b_starts=410).minimum_distance(read_length)
    assert new_minimum == 118
    assert old_minimum == 131
    assert new_minimum <= minimum_distance < old_minimum
    assert 5 * minimum_distance < 2 * read_length - 5  # Outside the home class W_band.
    return read_length, length, minimum_distance


if __name__ == "__main__":
    check_tiers()
    check_envelope()
    read_length, length, minimum = check_witness()
    print(f"tag-5 retune checks passed (L={read_length}, h={length}, dmin={minimum})")
