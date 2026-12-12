#!/usr/bin/env python3
"""Finite exact checks for the held-out gap-marker certificate."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

ALPHABET = "ACGT"
BINARY = "AC"
W = 5761


def observation_weight(clean, observed):
    return 57 if clean == observed else 1


def inverse_numerator(letter, observed):
    return 59 if letter == observed else -1


def check_noisy_moments():
    """Enumerate the noisy observations directly, including overlapping placements."""
    checks = 0
    for length in range(2, 5):
        for truth in map("".join, product(BINARY, repeat=length)):
            noisy = [
                (word, sum(
                    prod(observation_weight(truth[(start + j) % length], observed)
                         for j, observed in enumerate(word))
                    for start in range(length)
                ))
                for word in product(ALPHABET, repeat=length)
            ]
            probability_denominator = length * 60**length
            assert sum(weight for _, weight in noisy) == probability_denominator

            for degree in range(1, min(3, length) + 1):
                for tail in combinations(range(1, length), degree - 1):
                    offsets = (0, *tail)
                    placements = length - offsets[-1]
                    for letters in product(BINARY, repeat=degree):
                        numerator_sum = 0
                        numerator_square_sum = 0
                        for word, weight in noisy:
                            numerator = sum(
                                prod(inverse_numerator(letter, word[start + offset])
                                     for offset, letter in zip(offsets, letters))
                                for start in range(placements)
                            )
                            numerator_sum += weight * numerator
                            numerator_square_sum += weight * numerator**2
                        denominator = placements * 56**degree
                        mean = Fraction(numerator_sum, probability_denominator * denominator)
                        square_mean = Fraction(
                            numerator_square_sum, probability_denominator * denominator**2
                        )
                        count = sum(
                            all(truth[(start + offset) % length] == letter
                                for offset, letter in zip(offsets, letters))
                            for start in range(length)
                        )
                        assert mean == Fraction(count, length)
                        assert square_mean - mean**2 <= Fraction(576, placements) + mean
                        checks += 1
    return checks


def check_endpoint_inverse():
    """Directly enumerate noisy reads for both endpoint placements."""
    checks = 0
    truth = "AACCGCG"
    length = 4
    for offsets in ((0,), (0, 1), (0, 1, 2)):
        end_placement = length - 1 - offsets[-1]
        for letters in product(BINARY, repeat=len(offsets)):
            for distance in range(-end_placement, length):
                if distance in offsets:
                    continue
                placement = end_placement if distance < 0 else 0
                for candidate_letter in ALPHABET:
                    numerator_sum = 0
                    mismatch_count = 0
                    for start in range(len(truth)):
                        clean = "".join(
                            truth[(start - placement + j) % len(truth)]
                            for j in range(length)
                        )
                        mismatch_count += (
                            all(clean[placement + offset] == letter
                                for offset, letter in zip(offsets, letters))
                            and clean[placement + distance] != candidate_letter
                        )
                        for observed in product(ALPHABET, repeat=length):
                            marker = prod(
                                inverse_numerator(letter, observed[placement + offset])
                                for offset, letter in zip(offsets, letters)
                            )
                            mismatch = 56 - inverse_numerator(
                                candidate_letter, observed[placement + distance]
                            )
                            weight = prod(map(observation_weight, clean, observed))
                            numerator_sum += weight * marker * mismatch
                    assert numerator_sum == mismatch_count * 56**(len(offsets) + 1) * 60**length
                    checks += 1
    return checks


def check_arithmetic():
    checks = 0
    for length in range(2, 33):
        for proposed in range(length, (4 * length + 2) // 3):
            for truth_length in range(length, 3 * length + 4):
                samples = Fraction(512 * W * truth_length**2 * proposed**2, length)
                group_size = -(-samples.numerator // samples.denominator)
                for count in (0, 1, truth_length // proposed, truth_length // proposed + 1):
                    gap = abs(Fraction(count, truth_length) - Fraction(1, proposed))
                    if not gap:
                        continue
                    assert gap >= Fraction(1, truth_length * proposed)
                    assert Fraction(64 * W, length * group_size) <= (gap / 2)**2
                    assert (
                        Fraction(4 * W, length * group_size) / gap**2
                        + Fraction(4, group_size) / gap
                    ) <= Fraction(1, 64)
                    checks += 1

                for confidence in (3, 4, 8, 16):
                    exponent = confidence + 4
                    groups = exponent + 2
                    total = 2**34 * truth_length**4 * confidence // length
                    block = total // 3
                    assert block >= 2**30 * length**3 * exponent
                    assert block // groups >= group_size
                    tail_exponent = exponent + (2 * length - 1).bit_length() + 4
                    assert block >= 2048 * truth_length**2 * tail_exponent
                    checks += 1
    return checks


def local_word(circle, start, offsets):
    return "".join(circle[(start + offset) % len(circle)] for offset in offsets)


def eligible(circle, length, offsets, letters):
    """Return the anchored candidate if the count and overlap tests pass."""
    starts = [
        start for start in range(len(circle))
        if local_word(circle, start, offsets) == letters
    ]
    if len(starts) != 1:
        return None
    anchored = circle[starts[0]:] + circle[:starts[0]]
    before = length - 1 - offsets[-1]
    after = length - 1
    if len(circle) > before + after + 1:
        return None
    if any(
        all(anchored[j] == anchored[(j - gap) % len(circle)]
            for j in range(gap - before, after + 1))
        for gap in range(before + 1, len(circle))
    ):
        return None
    return anchored


def check_structure():
    checks = 0
    has_two_letter_marker_only = False
    for length, proposed in ((2, 2), (3, 3), (4, 4), (4, 5), (5, 6)):
        for degree in range(1, min(3, length) + 1):
            for tail in combinations(range(1, length), degree - 1):
                offsets = (0, *tail)
                neighborhood = range(-(length - 1 - offsets[-1]), length)
                candidates = {}
                for word in map("".join, product(BINARY, repeat=proposed)):
                    for letters in map("".join, product(BINARY, repeat=degree)):
                        anchored = eligible(word, length, offsets, letters)
                        if anchored is None:
                            continue
                        key = (letters, local_word(anchored, 0, neighborhood))
                        assert candidates.setdefault(key, anchored) == anchored
                        if degree == 2 and all(word.count(letter) != 1 for letter in BINARY):
                            has_two_letter_marker_only = True
                if not candidates:
                    continue

                for multiplicity in (1, 2):
                    truth_length = multiplicity * proposed
                    for truth in map("".join, product(BINARY, repeat=truth_length)):
                        starts_by_marker = defaultdict(list)
                        for start in range(truth_length):
                            starts_by_marker[local_word(truth, start, offsets)].append(start)
                        for letters, starts in starts_by_marker.items():
                            if len(starts) != multiplicity:
                                continue
                            key = (letters, local_word(truth, starts[0], neighborhood))
                            anchored = candidates.get(key)
                            if anchored is None:
                                continue
                            if any(local_word(truth, start, neighborhood) != key[1]
                                   for start in starts[1:]):
                                continue
                            rotated = truth[starts[0]:] + truth[:starts[0]]
                            assert rotated == anchored * multiplicity
                            checks += 1

    assert has_two_letter_marker_only
    return checks


def check_lag_inverse():
    checks = 0
    for left, right in product(ALPHABET, repeat=2):
        total = 0
        for observed_left, observed_right in product(ALPHABET, repeat=2):
            numerator = 56**2 - sum(
                inverse_numerator(letter, observed_left)
                * inverse_numerator(letter, observed_right)
                for letter in ALPHABET
            )
            assert abs(numerator) <= 16 * 56**2
            total += (
                numerator
                * observation_weight(left, observed_left)
                * observation_weight(right, observed_right)
            )
        assert total == (left != right) * 56**2 * 60**2
        checks += 1
    return checks


def lag_mismatch(word, lag):
    return sum(letter != word[(j + lag) % len(word)] for j, letter in enumerate(word))


def window_spectrum(word, length):
    return Counter(local_word(word, j, range(length)) for j in range(len(word)))


def matching_backgrounds(candidate, length, gaps):
    """Enumerate truth circles compatible with the marker endpoint observations."""
    prescribed = [None] * sum(gaps)
    start = 0
    for gap in gaps:
        for distance in range(1 - length, length):
            phase = (start + distance) % len(prescribed)
            letter = candidate[distance % len(candidate)]
            if prescribed[phase] not in (None, letter):
                return
            prescribed[phase] = letter
        start += gap

    remaining = [j for j, letter in enumerate(prescribed) if letter is None]
    for letters in product("AT", repeat=len(remaining)):
        for j, letter in zip(remaining, letters):
            prescribed[j] = letter
        yield "".join(prescribed)


def check_periodic_background():
    accepted = rejected = unequal_gaps = 0
    for length, proposed in ((4, 5), (5, 6), (6, 7), (7, 9)):
        for background in map("".join, product("AT", repeat=proposed - 1)):
            lag = next((
                p for p in range(1, length)
                if all(background[j] == background[j - p]
                       for j in range(p, len(background)))
            ), None)
            if lag is None:
                continue
            candidate = "C" + background
            pairs = [
                (gap, 2 * proposed - gap)
                for gap in range(length, 2 * proposed - length + 1)
            ]
            # The long gap can contain sites that neither endpoint observes.
            gaps_to_check = pairs + [(length,) * 4 + (5 * proposed - 4 * length,)]
            for gaps in gaps_to_check:
                count = len(gaps)
                scaled_lag = count * lag_mismatch(candidate, lag)
                for truth in matching_backgrounds(candidate, length, gaps):
                    observed_lag = lag_mismatch(truth, lag)
                    assert observed_lag >= scaled_lag
                    if observed_lag > scaled_lag:
                        rejected += 1
                        continue
                    assert all((gap - proposed) % lag == 0 for gap in gaps)
                    assert window_spectrum(truth, length) == window_spectrum(
                        candidate * count, length
                    )
                    accepted += 1
                    if any(gap != proposed for gap in gaps):
                        assert truth != candidate * count
                        unequal_gaps += 1
    assert accepted and rejected and unequal_gaps
    return accepted, rejected, unequal_gaps


def binary_de_bruijn(order):
    """Spell an Euler circuit of the binary de Bruijn graph."""
    graph = {
        "".join(vertex): ["T", "A"]
        for vertex in product("AT", repeat=order - 1)
    }
    start = "A" * (order - 1)
    stack = [(start, "")]
    labels = []
    while stack:
        vertex, incoming = stack[-1]
        if graph[vertex]:
            letter = graph[vertex].pop()
            following = (vertex + letter)[1:]
            stack.append((following, letter))
        else:
            labels.append(incoming)
            stack.pop()
    return "".join(reversed(labels))


def check_coverage_examples():
    checks = 0
    for order in (8, 9, 10):
        block = binary_de_bruijn(order)
        assert len(block) == 2**order
        assert len({
            local_word(block, offset, range(order))
            for offset in range(len(block))
        }) == 2**order
        circle = "C" + block + "G" + block
        length = len(circle) - 1
        assert eligible(circle, length, (0,), "C") == circle
        opposite = len(circle) // 2
        assert sum(
            circle[j] != circle[(j + opposite) % len(circle)]
            for j in range(len(circle))
        ) == 2
        assert 2 < Fraction(2 * length, 5) - 1
        for lag in range(1, order):
            assert sum(
                circle[j] != circle[(j + lag) % len(circle)]
                for j in range(len(circle))
            ) >= 2 * (2**(order - 1) - lag)
        checks += 1
    return checks


def main():
    print(f"Exact noisy marker checks: {check_noisy_moments()}")
    print(f"Exact noisy endpoint checks: {check_endpoint_inverse()}")
    print(f"Sample and probability arithmetic checks: {check_arithmetic()}")
    print(f"Exact finite structural agreements: {check_structure()}")
    print(f"Exact noisy lag checks: {check_lag_inverse()}")
    print(f"Periodic backgrounds (accepted, rejected, unequal gaps): {check_periodic_background()}")
    print(f"Examples outside the scheduled coverage: {check_coverage_examples()}")


if __name__ == "__main__":
    main()
