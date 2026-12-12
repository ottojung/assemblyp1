"""Exact checks for the count-preserving gap-marker alias and its holdout."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product

from verify_506_x9_alias_obstructions import marker_mask, marker_offsets, rotate
from verify_506_x9_separated_validation import circular_windows


def gap_words():
    base = ["AT"[sha256(index.to_bytes(2, "little")).digest()[0] & 1]
            for index in range(450)]
    base[0], base[225] = "C", "G"
    base[1:27] = "A" * 26
    base[13] = "T"
    edited = list(base)
    edited[13], edited[14] = edited[14], edited[13]
    return "".join(base), "".join(edited)


def letter_masks(word, alphabet, positions):
    planes = {
        letter: sum(1 << index for index, value in enumerate(word) if value == letter)
        for letter in alphabet
    }
    return [
        {letter: rotate(bits, offset, len(word)) for letter, bits in planes.items()}
        for offset in range(positions)
    ]


def verify_contiguous_marginals(base, edited):
    truth = base * 2 + edited
    for width in range(1, 14):
        counts = Counter(circular_windows(base, width))
        assert Counter(circular_windows(truth, width)) == Counter(
            {word: 3 * count for word, count in counts.items()}
        )
    assert Counter(circular_windows(truth, 14)) != Counter(
        {word: 3 * count for word, count in Counter(circular_windows(base, 14)).items()}
    )


def verify_binary_arms(base):
    masks = letter_masks(base, "AT", 361)
    minima = {degree: len(base) for degree in range(1, 4)}
    tested = 0
    for offsets in marker_offsets(360):
        degree = len(offsets)
        for letters in product("AT", repeat=degree):
            count = marker_mask(offsets, letters, masks).bit_count()
            minima[degree] = min(minima[degree], count)
            tested += 1
    assert minima == {1: 207, 2: 82, 3: 26}
    print(f"Count-preserving alias: {tested} binary discovery arms checked")


def verify_translated_queries(base, edited):
    length = 400
    height = len(base)
    base_masks = letter_masks(base, "ACGT", length)
    checked = 0
    for copies in (3, 11):
        truth = base * (copies - 1) + edited
        truth_masks = letter_masks(truth, "ACGT", length)
        for phase in (13, 14):
            for translation in range(length):
                observed = (phase + translation) % height
                if observed >= length:
                    continue
                repeated_marker = truth_masks[translation]["C"]
                candidate_marker = base_masks[translation]["C"]
                assert repeated_marker.bit_count() == copies
                assert candidate_marker.bit_count() == 1
                winning = base[phase]
                truth_count = (repeated_marker & truth_masks[observed][winning]).bit_count()
                candidate_count = (candidate_marker & base_masks[observed][winning]).bit_count()
                assert truth_count == copies - 1 and candidate_count == 1
                assert Fraction(candidate_count, height) - Fraction(
                    truth_count, copies * height
                ) == Fraction(1, copies * height)
                checked += 1
    assert Fraction(5, 6 * height) - Fraction(2, 3 * height) > Fraction(1, 16 * length)
    assert Fraction(10, 11 * height) - Fraction(5, 6 * height) > Fraction(1, 16 * length)
    assert Fraction(1, 6 * height) > Fraction(1, 16 * length)
    print(f"Gap holdout: {checked} exact translated moment gaps")


def verify_unconditional_query():
    height = 400
    truth = "".join("C" if index in (0, 300, 600) else "A" for index in range(2 * height))
    candidate = truth[:height]
    truth_hits = [window for window in circular_windows(truth, height)
                  if window[0] == window[300] == "C"]
    candidate_hits = [window for window in circular_windows(candidate, height)
                      if window[0] == window[300] == "C"]
    assert truth_hits == [candidate, candidate]
    assert candidate_hits == [candidate]
    assert not any(window[0] == window[100] == "C"
                   for window in circular_windows(truth, height))
    assert Fraction(candidate.count("C"), height) - Fraction(
        truth.count("C"), len(truth)
    ) == Fraction(1, len(truth))


if __name__ == "__main__":
    unedited, swapped = gap_words()
    assert sha256(unedited.encode()).hexdigest() == (
        "fa86ade74672a3c3a5c146108bad5d61e1888dafb824c6e16a24f484a9ef957f"
    )
    verify_contiguous_marginals(unedited, swapped)
    verify_binary_arms(unedited)
    verify_translated_queries(unedited, swapped)
    verify_unconditional_query()
