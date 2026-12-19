"""Exact checks for the separated-branch held-out validation proposal."""

from collections import Counter
from fractions import Fraction
from hashlib import shake_256
from itertools import product

from verify_506_x9_alias_obstructions import ALPHABET, separated_base


def multiply_linear(coefficients, constant, linear):
    result = [0] * (len(coefficients) + 1)
    for degree, coefficient in enumerate(coefficients):
        result[degree] += constant * coefficient
        result[degree + 1] += linear * coefficient
    return result


def divide_matching_factor(coefficients):
    quotient = [0] * (len(coefficients) - 1)
    higher = 0
    for degree in reversed(range(len(quotient))):
        quotient[degree], remainder = divmod(coefficients[degree + 1] - 57 * higher, 3)
        assert remainder == 0
        higher = quotient[degree]
    assert coefficients[0] == 57 * quotient[0]
    return quotient


def acceptance_numerators(length, threshold):
    """Exact acceptance numerators over denominator 60**(length - 1)."""
    kept = length - 1
    coefficients = [1]
    for _ in range(kept):
        coefficients = multiply_linear(coefficients, 57, 3)
    numerators = []
    for mismatches in range(kept + 1):
        numerators.append(sum(coefficients[:threshold + 1]))
        if mismatches < kept:
            coefficients = multiply_linear(divide_matching_factor(coefficients), 1, 59)
    return numerators


def circular_windows(word, length):
    extended = word + word[:length - 1]
    for start in range(len(word)):
        yield extended[start:start + length]


def candidate_moments(word, anchor, threshold):
    """Exact E[U] for every omitted coordinate and query letter."""
    length = len(anchor)
    numerators = acceptance_numerators(length, threshold)
    counts = [dict.fromkeys(ALPHABET, 0) for _ in anchor]
    for window in circular_windows(word, length):
        mismatches = [clean != observed for clean, observed in zip(window, anchor)]
        full_distance = sum(mismatches)
        for index, letter in enumerate(window):
            counts[index][letter] += numerators[full_distance - mismatches[index]]
    denominator = len(word) * 60**(length - 1)
    return [
        {letter: Fraction(count, denominator) for letter, count in row.items()}
        for row in counts
    ]


def enumerated_moments(word, anchor, threshold):
    """Independent direct sum over all clean starts and noisy vectors."""
    length = len(anchor)
    sums = [dict.fromkeys(ALPHABET, 0) for _ in anchor]
    for window in circular_windows(word, length):
        for observed in product(ALPHABET, repeat=length):
            weight = 1
            for clean, noisy in zip(window, observed):
                weight *= 57 if clean == noisy else 1
            for index, letter in enumerate(observed):
                omitted = sum(
                    anchor[position] != observed[position]
                    for position in range(length)
                    if position != index
                )
                if omitted <= threshold:
                    for symbol in ALPHABET:
                        sums[index][symbol] += weight * (59 if symbol == letter else -1)
    denominator = len(word) * 56 * 60**length
    return [
        {letter: Fraction(total, denominator) for letter, total in row.items()}
        for row in sums
    ]


def verify_exact_moments():
    checked = 0
    for word in ("AC", "AAC", "AGTC", "CAACG"):
        for length in range(2, min(4, len(word) + 1)):
            for anchor in map("".join, product("ACGT", repeat=length)):
                for threshold in range(length):
                    moments = candidate_moments(word, anchor, threshold)
                    assert moments == enumerated_moments(word, anchor, threshold)
                    checked += 1
    print(f"Validation moments: {checked} exact comparisons against noisy enumeration")


def verify_mixture():
    checked = 0
    for height in range(3, 7):
        length = height - 1
        for tail in map("".join, product("AC", repeat=height - 2)):
            base = "AC" + tail
            base_hist = Counter(circular_windows(base, length))
            for edited in ("G" + base[1:], "CA" + tail):
                edited_hist = Counter(circular_windows(edited, length))
                for copies in range(2, 8):
                    truth = base * (copies - 1) + edited
                    hist = Counter(circular_windows(truth, length))
                    weighted = Counter({word: (copies - 1) * n for word, n in base_hist.items()})
                    assert hist == weighted + edited_hist
                    checked += 1
            swapped = "CA" + tail
            assert Counter(base) == Counter(swapped)
    print(f"Normalized mixture identity: {checked} exact clean spectra")


def verify_swap_signal():
    base = "ACGT"
    swapped = "CAGT"
    anchor = "ACG"
    assert Counter(base) == Counter(swapped)
    base_moments = candidate_moments(base, anchor, threshold=0)
    swapped_moments = candidate_moments(swapped, anchor, threshold=0)
    assert base_moments[0]["A"] > swapped_moments[0]["A"]
    for copies in (2, 5, 20):
        truth = base * (copies - 1) + swapped
        truth_moment = candidate_moments(truth, anchor, threshold=0)[0]["A"]
        assert truth_moment == (
            (copies - 1) * base_moments[0]["A"] + swapped_moments[0]["A"]
        ) / copies


def verify_rooted_excursion():
    height = 40
    base = "".join(ALPHABET[value & 3] for value in shake_256(b"X9 excursion test").digest(height))
    length = height - 1
    tested = 0
    for edit_positions in ((0,), (0, 1), (0, 4), (0, 1, 2, 3, 4), (1, 2, 5)):
        edited = list(base)
        for index in edit_positions:
            edited[index] = ALPHABET[(ALPHABET.index(base[index]) + 1) % len(ALPHABET)]
        for copies in (2, 3, 5, 8):
            truth = base * (copies - 1) + "".join(edited)
            first_edit = (copies - 1) * height + edit_positions[0]
            entry = first_edit - (length - 1)
            edges = list(circular_windows(truth, length))
            entry_edge = edges[entry]
            assert edges.count(entry_edge) == 1
            edges.remove(entry_edge)
            outgoing = {}
            for edge in edges:
                outgoing.setdefault(edge[:-1], Counter())[edge] += 1
            current = entry_edge[1:]
            spelling = [entry_edge[0]]
            for _ in edges:
                choices = outgoing[current]
                assert len(choices) == 1
                edge = next(iter(choices))
                spelling.append(edge[0])
                choices[edge] -= 1
                if choices[edge] == 0:
                    del choices[edge]
                current = edge[1:]
            assert current == entry_edge[:-1]
            assert "".join(spelling) == truth[entry:] + truth[:entry]
            tested += 1
    print(f"Unique rooted Euler spellings: {tested} edited-copy words")


def verify_validation_arithmetic():
    height, low, high = separated_base()
    assert ((low & 1), (high & 1)) != (((low >> 1) & 1), ((high >> 1) & 1))
    length = height - 1
    depth = (length - 1).bit_length()
    sample_count = 96 * depth
    radius = 1894
    channel = Fraction(14, 15)
    maximum_edits = 64
    assert Fraction(depth, length) <= Fraction(1, 1024)
    assert Fraction(15, 2**14) < Fraction(1, 1024)
    assert Fraction(radius, 15) >= 2 * maximum_edits * channel**2 + 1
    far_margin = channel**2 * (Fraction(3 * length, 5) - 2 * maximum_edits)
    upper_radius = Fraction(length, 8) + 1
    assert far_margin - 1 >= (3 + channel) * upper_radius
    assert Fraction(3, 5) * channel**2 > (3 + channel) / 8
    assert Fraction(1, 8) - Fraction(3 * maximum_edits, height) * channel**2 > Fraction(1, 10)
    wrong_clean_fraction = Fraction(1, 3) - Fraction(2 * maximum_edits, height)
    assert wrong_clean_fraction * channel**2 - Fraction(1, 8) > Fraction(1, 10)
    assert Fraction(5, 6) * Fraction(19, 20) == Fraction(19, 24)
    assert Fraction(5, 6) * Fraction(29, 30) == Fraction(29, 36)
    assert 2 * sample_count * (Fraction(19, 24) - Fraction(1, 2))**2 >= 16 * depth
    assert 2 * sample_count * (Fraction(29, 36) - Fraction(2, 3))**2 >= 3 * depth
    for proposed_length in (height, 16385):
        proposed_depth = (proposed_length - 1).bit_length()
        bound = (Fraction(96 * proposed_depth, 2**(12 * proposed_depth))
                 + Fraction(1, 2**(15 * proposed_depth))
                 + Fraction(maximum_edits, 2**(3 * proposed_depth)))
        assert bound < Fraction(1, 2**(2 * proposed_depth + 2))
    eta = Fraction(1, 2**(32 * depth))
    assert Fraction(128, 2**18) * Fraction(6, 5)**3 < Fraction(1, 1024)
    assert 2 * height * eta < Fraction(1, 4)
    assert Fraction(4 * length, 2**(depth + 9)) <= Fraction(1, 128)
    assert Fraction(1, 6) + 8 * height * eta + Fraction(1, 128) < Fraction(1, 4)
    for copies in (2, 3, 5, 10, 10**6):
        sample_count = 512 * (copies * height)**2 * (depth + 10)
        assert Fraction(8 * (depth + 10), sample_count) == Fraction(1, 8 * copies * height)**2


if __name__ == "__main__":
    verify_exact_moments()
    verify_mixture()
    verify_swap_signal()
    verify_rooted_excursion()
    verify_validation_arithmetic()
