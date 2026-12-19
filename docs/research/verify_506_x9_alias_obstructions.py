"""Exact checks for the two synthetic X9 alias obstructions (#506)."""

from fractions import Fraction
from hashlib import shake_256
from itertools import combinations, product
from math import comb, isqrt

ALPHABET = "ACGT"


def separated_base():
    """Return the two bit planes of the completely specified test word."""
    height = 16001
    size = (height + 7) // 8
    seed = b"AssemblyP1 issue 506 separated alias witness"
    data = shake_256(seed).digest(2 * size)
    mask = (1 << height) - 1
    low = int.from_bytes(data[:size], "little") & mask
    high = int.from_bytes(data[size:], "little") & mask
    return height, low, high


def rotate(bits, offset, length):
    return ((bits >> offset) | (bits << (length - offset))) & ((1 << length) - 1)


def verify_separated():
    height, low, high = separated_base()
    length = height - 1
    distances = (
        ((low ^ rotate(low, offset, height))
         | (high ^ rotate(high, offset, height))).bit_count()
        for offset in range(1, height)
    )
    distance = min(distances)
    assert distance == 11813
    depth = (length - 1).bit_length()
    anchor_square = 16 * length * depth
    anchor_radius = 1 + isqrt(anchor_square - 1)
    assert depth == 14 and anchor_radius == 1894
    channel = Fraction(14, 15)
    near_margin = (2 - channel) * anchor_radius - channel**2
    far_margin = channel**2 * (distance - 3) - (2 + channel) * anchor_radius
    assert min(near_margin, far_margin) > 1600
    assert Fraction(2 * 1600**2, length) == 320
    assert Fraction(2 * anchor_radius**2, length) >= 448
    assert Fraction(4 * height, 2**448) < Fraction(1, 1024)
    assert Fraction(1, 2**320) < Fraction(1, 8 * height**2)
    group_size = 2**18 * length**3
    assert Fraction(128 * height**3, group_size) < Fraction(1, 1024)
    assert Fraction(height, 4 * height - 1) < Fraction(1, 2)
    assert length < height and 5 * height < 6 * length
    assert (height - 1).bit_length() >= 5
    assert 1 - Fraction(5, 512) > Fraction(1, 8)
    print(f"Separated certificate: minimum distance {distance}, certified length {height}")


def marker_offsets(maximum):
    for degree in range(1, 4):
        for tail in combinations(range(1, maximum + 1), degree - 1):
            yield (0, *tail)


def marker_mask(offsets, letters, masks):
    result = masks[offsets[0]][letters[0]]
    for offset, letter in zip(offsets[1:], letters[1:]):
        result &= masks[offset][letter]
    return result


def verify_gap_recovery(length, height, base, masks, representatives):
    translations = 0
    for offsets, letters, starts in representatives.values():
        phase = (starts & -starts).bit_length() - 1
        for extension in range(height):
            if extension in offsets:
                continue
            found_placement = False
            for translation in range(height):
                placed = tuple((translation + offset) % height for offset in offsets)
                position = (translation + extension) % height
                if max(*placed, position) >= length:
                    continue
                found_placement = True
                hits = marker_mask(placed, letters, masks)
                assert hits.bit_count() == 3
                expected = base[(phase + extension) % height]
                counts = {
                    letter: (hits & masks[position][letter]).bit_count()
                    for letter in ALPHABET
                }
                if (phase + extension) % height == 1:
                    assert counts == {"A": 2, "C": 0, "G": 0, "T": 1}
                else:
                    assert counts[expected] == 3
                translations += 1
            assert found_placement
    return translations


def verify_gap():
    length = 400
    height = 450
    base = "C" + "A" * 224 + "G" + "A" * 224
    circle = base[0] + "T" + base[2:] + base * 2
    size = len(circle)
    assert len(base) == height and size == 3 * height
    assert circle.count("C") == circle.count("G") == 3
    assert circle.count("T") == 1 and "CT" in circle
    for index, letter in enumerate(circle):
        if letter in "CG":
            assert circle[(index + 225) % size] == ("G" if letter == "C" else "C")

    planes = {
        letter: sum(1 << index for index, value in enumerate(circle) if value == letter)
        for letter in ALPHABET
    }
    masks = [
        {letter: rotate(bits, offset, size) for letter, bits in planes.items()}
        for offset in range(length)
    ]
    phase_masks = {sum(1 << (phase + rep * height) for rep in range(3))
                   for phase in range(height)}
    representatives = {}
    good_arms = 0
    tested = 0
    maximum = 9 * length // 10
    for offsets in marker_offsets(maximum):
        for letters in product(ALPHABET, repeat=len(offsets)):
            tested += 1
            hits = marker_mask(offsets, letters, masks)
            count = hits.bit_count()
            if all(letter == "A" for letter in letters):
                assert count >= size - 3 * 7
            else:
                assert count <= 3
            if count == 3:
                assert hits in phase_masks
                representatives.setdefault(len(offsets), (offsets, letters, hits))
                good_arms += 1
    assert set(representatives) == {1, 2, 3}
    translations = verify_gap_recovery(length, height, base, masks, representatives)

    error = Fraction(1, 16)
    lower, upper = Fraction(11, 16), Fraction(5, 4)
    assert Fraction(2 * length, size) + error < lower
    assert lower + error < Fraction(3 * length, size) < upper - error
    assert Fraction((size - 21) * length, size) - error > upper
    assert length < height and 3 * height < 4 * length
    assert Fraction(height**2, 16 * length**2 - height) == Fraction(4050, 51191)
    assert Fraction(4050, 51191) < Fraction(1, 2)
    assert Fraction(2 * length, size) - Fraction(1, 2) == Fraction(5, 54) > error
    assert Fraction(1, 2) - Fraction(length, size) == Fraction(11, 54) > error
    assert 1 - Fraction(7, 1024) - Fraction(7, 64) == Fraction(905, 1024)
    assert Fraction(905, 1024) > Fraction(1, 8)

    arms = 4 + 16 * maximum + 64 * comb(maximum, 2)
    assert tested == arms == 4_141_444
    rounds = (arms - 1).bit_length()
    confidence = 3
    discovery = sum(512 * 8**2 * length**2 * (confidence + index + 8)
                    for index in range(rounds))
    certification = (confidence + 4) * 2**14 * (90 * 8**2 + 100) * length**3
    recovery = 512 * 16**2 * length**2 * (confidence + (8 * length - 1).bit_length() + 8)
    assert discovery + certification + recovery == 43_015_549_747_200_000
    print(f"Gap certificate: {tested} arms, {good_arms} good arms, "
          f"{translations} admissible extension placements checked")


def verify_rounding():
    length = 16000
    height = 3 * length + 1
    count = 3
    reciprocal = length + Fraction(3, 5)
    rounded = length + 1
    assert abs(reciprocal - Fraction(height, count)) < Fraction(1, 2)
    assert abs(reciprocal - rounded) < Fraction(1, 2)
    assert count * (rounded - 1) + 1 <= height < count * (rounded - Fraction(1, 2))


if __name__ == "__main__":
    verify_separated()
    verify_gap()
    verify_rounding()
