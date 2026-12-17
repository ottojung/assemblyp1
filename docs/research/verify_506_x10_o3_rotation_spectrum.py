"""Exact regressions for the O3 rotation theorem using direct circular counts."""

from collections import Counter
from itertools import product
from random import Random


def prefix(period, length):
    return (period * ((length + len(period) - 1) // len(period)))[:length]


def mismatch(word, lag):
    return sum(a != b for a, b in zip(word, word[lag:] + word[:lag]))


def ones_pair_count(word, lag):
    return sum(a * b for a, b in zip(word, word[lag:] + word[:lag]))


def spectrum(word, width):
    extended = word + word[:width - 1]
    return Counter(extended[i:i + width] for i in range(len(word)))


def least_period(word):
    return next(q for q in range(1, len(word) + 1)
                if word[q:] + word[:q] == word)


def bits(value):
    return tuple(int(bit) for bit in value)


def mismatch_identity(period, gap, boundary):
    size = len(gap)
    base = prefix(period, size)
    result = 2 * sum(base[i] != gap[i]
                     for i in range(boundary, size - boundary))
    for i in range(boundary):
        right = size - boundary + i
        result += ((base[i] != gap[i]) + (gap[i] != gap[right])
                   + (gap[right] != base[right]) - (base[i] != base[right]))
    return result


def check_arbitrary_gaps():
    checks = 0
    for q in range(1, 4):
        for period in product((0, 1), repeat=q):
            for d in (q, 2 * q):
                for size in range(1, 9):
                    m = size + d
                    base = prefix(period, m) * 2
                    for gap in product((0, 1), repeat=size):
                        word = prefix(period, m + d) + gap
                        for boundary in range(0, size // 2 + 1, q):
                            lag = size - boundary
                            assert (mismatch(word, lag) - mismatch(base, lag)
                                    == mismatch_identity(period, gap, boundary))
                            checks += 1
    return checks


def visible_distance(period, residue):
    q = len(period)

    def changed(i):
        return period[i % q] != period[(i + residue) % q]

    first_right = next(i for i in range(q) if changed(i))
    first_left = next(i for i in range(1, q + 1) if changed(-i))
    return first_left + first_right


def check_rotations(period, m, length, d, offsets):
    q = len(period)
    size = m - d
    residue = m % q
    distance = visible_distance(period, residue) if residue else 0
    base = prefix(period, m) * 2
    gap_source = prefix(period, size)
    base_counts = [ones_pair_count(base, lag) for lag in range(1, length)]
    base_spectrum = spectrum(base, length)
    witness_lag = size - (size - length) // q * q - q
    assert 1 <= witness_lag < length

    for k in offsets:
        gap = gap_source[k:] + gap_source[:k]
        word = prefix(period, m + d) + gap
        differences = [ones_pair_count(word, lag) - count
                       for lag, count in enumerate(base_counts, 1)]
        first_failure = next((i for i, value in enumerate(differences, 1)
                              if value), None)
        if not residue:
            expected = k % q == 0
        elif k % q and (size - k) % q:
            expected = False
            assert differences[witness_lag - 1] < 0, (period, m, length, d, k)
        else:
            moved = k if k % q == 0 else size - k
            first_visible = size - moved + distance
            expected = first_visible >= length
            assert first_failure == (None if expected else first_visible)
        assert ((first_failure is None) == expected
                == (spectrum(word, length) == base_spectrum)), (period, m, length, d, k)
    return len(offsets)


def check_rotation_classification():
    checks = 0
    for m in range(7, 37):
        for h in range(1, (m - 1) // 6 + 1):
            for d in range(1, h + 1):
                for word in product((0, 1), repeat=d):
                    q = least_period(word)
                    checks += check_rotations(word[:q], m, m - h, d, range(m - d))

    rng = Random(506)
    for _ in range(300):
        q = rng.randrange(2, 20)
        period = tuple(rng.randrange(2) for _ in range(q))
        if least_period(period) != q:
            continue
        d = rng.randrange(1, 4) * q
        h = rng.randrange(d, 4 * d)
        m = 6 * h + rng.randrange(1, 3 * q)
        size = m - d
        offsets = sorted({0, q, size - q, rng.randrange(size), size - 1})
        checks += check_rotations(period, m, m - h, d, offsets)
    return checks


def check_pinned_examples():
    # L-1 vanishes outside the orbit, and the proof's lag still separates.
    period, m, length, d, k = bits("1000"), 25, 21, 4, 2
    p = prefix(period, m - d)
    word = prefix(period, m + d) + p[k:] + p[:k]
    base = prefix(period, m) * 2
    assert ones_pair_count(word, length - 1) == ones_pair_count(base, length - 1)
    assert ones_pair_count(word, 17) - ones_pair_count(base, 17) == -9

    # A known nonrotation has matching lag counts and spectrum. The rotation
    # proof does not assume all lag-valid gaps are rotations.
    period, m, length, d = bits("10"), 31, 26, 2
    gap = bits("01101010101010101010101010110")
    p = prefix(period, m - d)
    assert all(gap != p[k:] + p[:k] for k in range(len(p)))
    word = prefix(period, m + d) + gap
    base = prefix(period, m) * 2
    assert all(ones_pair_count(word, s) == ones_pair_count(base, s)
               for s in range(1, length))
    assert spectrum(word, length) == spectrum(base, length)


if __name__ == "__main__":
    mismatch_checks = check_arbitrary_gaps()
    rotation_checks = check_rotation_classification()
    check_pinned_examples()
    print(f"{mismatch_checks} mismatch identities, {rotation_checks} rotations "
          "and 2 pinned examples passed")
