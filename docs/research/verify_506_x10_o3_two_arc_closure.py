"""Direct finite checks of the marked two-arc and equal-deviation arguments."""

from itertools import combinations, product
from random import Random

from verify_506_x10_o3_rotation_spectrum import (
    bits,
    mismatch,
    ones_pair_count,
    prefix,
    spectrum,
)


def lag_pairs(word, lag):
    return spectrum(tuple(zip(word, word[lag:] + word[:lag])), 1)


def check_blocks(period, m, gap, chains, filled_gaps):
    d = m - gap
    prefix_blocks = [prefix(period, m + k * d) for k in chains]
    gap_before = dict(filled_gaps)
    word = sum((gap_before.get(i, ()) + block
                for i, block in enumerate(prefix_blocks)), ())
    reference = prefix(period, m) * sum(k + 1 for k in chains)
    expected = 2 * sum(sum(a != b for a, b in zip(content, prefix(period, gap)))
                       for content in gap_before.values())
    assert len(word) == len(reference)
    assert mismatch(word, gap) - mismatch(reference, gap) == expected
    if expected:
        return 1

    q = len(period)
    rho = m % q
    left = next((i for i in range(1, q + 1)
                 if period[-i % q] != period[(rho - i) % q]), None)
    right = next((i for i in range(q)
                  if period[i] != period[(rho + i) % q]), None)
    first = m if left is None else gap + left + right
    observed = next((s for s in range(1, m) if lag_pairs(word, s)
                     != lag_pairs(reference, s)), None)
    assert observed == (first if first < m else None)
    for width in range(1, m + 1):
        assert (spectrum(word, width) == spectrum(reference, width)) == (width <= first)
    return 1


def check_block_identities():
    checks = 0
    for d in range(1, 5):
        for period in product(range(3), repeat=d):
            for gap in range(1, 5):
                m = d + gap
                for content in product(range(3), repeat=gap):
                    checks += check_blocks(period, m, gap, (1,), [(0, content)])
    rng = Random(506)
    for _ in range(700):
        d = rng.randrange(1, 17)
        period = tuple(rng.randrange(4) for _ in range(d))
        gap = rng.randrange(1, 17)
        block_count = rng.randrange(2, 12)
        gap_count = rng.randrange(1, min(5, block_count) + 1)
        chains = [0] * block_count
        for _ in range(gap_count):
            chains[rng.randrange(block_count)] += 1
        positions = rng.sample(range(block_count), gap_count)
        exact = [(i, prefix(period, gap)) for i in positions]
        checks += check_blocks(period, d + gap, gap, chains, exact)
        altered = [(i, tuple(rng.randrange(4) for _ in range(gap))) for i in positions]
        checks += check_blocks(period, d + gap, gap, chains, altered)
    return checks


def occurrences(word, offsets):
    extended = word + word[:offsets[-1]]
    labels = {}
    for start in range(len(word)):
        pattern = tuple(extended[start + offset] for offset in offsets)
        labels.setdefault(pattern, []).append(start)
    return labels


def witness_counts():
    p, m, length, d = bits("0110"), 34, 29, 4
    w = prefix(p, m)
    patched_gap = (1, 0) + prefix(p, m - d)[2:]
    candidate = prefix(p, m + d) + patched_gap
    repeated = w * 2
    rival = w + (1, 0) + w[2:]
    for lag in range(length):
        assert ones_pair_count(candidate, lag) == ones_pair_count(repeated, lag)
    sample = bits("0011")
    assert spectrum(candidate, 4)[sample] == spectrum(repeated, 4)[sample] + 1
    assert spectrum(candidate, length) != spectrum(repeated, length)
    assert spectrum(candidate, length) == spectrum(rival, length)
    assert all(candidate != rival[i:] + rival[:i] for i in range(2 * m))
    assert all(candidate != candidate[i:] + candidate[:i] for i in range(1, 2 * m))
    base_gap = prefix(p, m - d)
    assert all(patched_gap != base_gap[i:] + base_gap[:i] for i in range(m - d))

    legal, passing = 0, 0
    for size in (1, 2, 3):
        for extra in combinations(range(1, 19 * length // 20 + 1), size - 1):
            offsets = (0, *extra)
            true_starts = occurrences(candidate, offsets)
            for label, reference_starts in occurrences(w, offsets).items():
                if len(reference_starts) != 1:
                    continue
                legal += 1
                start = reference_starts[0]
                matches = true_starts.get(label, [])
                if (len(matches) == 2
                        and all((candidate * 2)[i:i + m] == (w * 2)[start:start + m]
                                for i in matches)):
                    passing += 1
    assert (legal, passing) == (260, 0)
    return legal


if __name__ == "__main__":
    print(f"{check_block_identities()} block cases and "
          f"{witness_counts()} markers on the unanchored witness passed")
