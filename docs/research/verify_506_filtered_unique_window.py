"""Bounded exact checks for the filtered count-one-window certificate.

Not a proof of its probabilistic or operational claims.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def windows(w, length):
    return [r[:length] for r in rotations(w)]


def primitive(w):
    return len(set(rotations(w))) == len(w)


def verify_unique_windows():
    cases = 0
    for h in range(2, 12):
        for w in product(range(2), repeat=h):
            if not primitive(w):
                continue
            for length in range(2, h + 1):
                counts = Counter(windows(w, length))
                u = sum(c == 1 for c in counts.values())
                assert len(counts) >= min(length + 1, h)
                assert u >= 2 * len(counts) - h
                if 5 * h < 6 * length:
                    assert 3 * u >= 2 * h
                cases += 1
    return cases


def refine(cluster, length, h, q, rng):
    """Test guarded leaf refinement with exact weights and adversarial errors."""
    # Cache exact set intersections; cross-check final leaf weights by enumeration.
    masks = {(i, a): sum(1 << j for j, w in enumerate(cluster) if w[i] == a)
             for i in range(length) for a in range(4)}
    cache = {(): (1 << len(cluster)) - 1}

    def weight(p):
        if p not in cache:
            weight(p[:-1])
            cache[p] = cache[p[:-1]] & masks[p[-1]]
        return F(cache[p].bit_count(), h)

    def estimate(p):
        return weight(p) + F(rng.choice((-1, 0, 1)), 9 * length)

    leaves = [()]
    for i in range(length):
        next_leaves = []
        for p in leaves:
            assert len(p) < q
            ext = [p + ((i, a),) for a in range(4)]
            positive = [v for v in ext if estimate(v) > F(1, 2 * length)]
            assert positive
            next_leaves.extend(positive if len(positive) > 1 else [p])
        leaves = next_leaves
        assert len(leaves) <= q
        assert all(len(p) <= q - 1 for p in leaves)
        assert sum(weight(p) for p in leaves) == F(len(cluster), h)
    assert len(leaves) == len(set(cluster))
    for p in leaves:
        assert weight(p) == F(sum(all(w[i] == a for i, a in p) for w in cluster), h)
    choice = min(leaves, key=estimate)
    assert weight(choice) == min(weight(p) for p in leaves)
    if any(c == 1 for c in Counter(cluster).values()):
        assert weight(choice) == F(1, h)


def verify_refinement():
    rng = Random(506)
    cases = 0
    for h in range(2, 60):
        for length in range(2, h + 1):
            if not 5 * h < 6 * length:
                continue
            for _ in range(25):
                word = tuple(rng.randrange(4) for _ in range(h))
                q = rng.randrange(1, min(h, 31) + 1)
                starts = rng.sample(range(h), q)
                all_windows = windows(word, length)
                cluster = [all_windows[i] for i in starts]
                # Deliberately introduce duplicate latent windows as well.
                if q >= 3 and rng.randrange(2):
                    cluster[-1] = cluster[0]
                refine(cluster, length, h, q, rng)
                cases += 1
    return cases


def channel(a, y):
    return F(19, 20) if a == y else F(1, 60)


def inverse(a, y):
    return F(59, 56) if a == y else F(-1, 56)


def verify_filter_bias():
    cases = 0
    # Any acceptance rule is allowed here, even one depending on
    # exactly the coordinates used in the inverse product.
    for length in (2, 3):
        word = (0, 0, 1, 2)[:length]
        clean = rotations(word)
        for selected in ({0}, {0, 1}):
            for pattern in product(range(2), repeat=length):
                for threshold in range(length + 1):
                    actual = ideal = mismatch = F(0)
                    for s, w in enumerate(clean):
                        for noisy in product(range(4), repeat=length):
                            mass = F(1, length)
                            value = F(1)
                            for a, y, p in zip(w, noisy, pattern):
                                mass *= channel(a, y)
                                value *= inverse(p, y)
                            f = sum(y != a for y, a in zip(noisy, word)) <= threshold
                            i = s in selected
                            actual += mass * f * value
                            ideal += mass * i * value
                            mismatch += mass * (f != i)
                    exact = F(sum(clean[s] == pattern for s in selected), length)
                    assert ideal == exact
                    assert abs(actual - ideal) <= (2 ** length) * mismatch
                    cases += 1
    return cases


def verify_constants():
    cases = 0
    for q in range(1, 32):
        r = 2 ** q
        a = q + 32
        c0 = 128 * (q + 1) ** 2 * (1024 * r) ** 2
        c2 = 2 ** 18 * r ** 2 * (q + 1)
        assert F(2 * (q + 1) ** 2 * (1024 * r) ** 2, c0) == F(1, 64)
        assert F(4096 * r ** 2 * (q + 1), c2) == F(1, 64)
        assert 12 * (q + 1) * F(14, 15) ** 2 - F(14, 15) > 8 * q + 7
        for length in range(2, 151):
            b = (length - 1).bit_length()
            e = F(1, 1024 * r * length ** 2)
            eta = F(1, 2 ** (2 * a * b))
            assert eta <= e
            assert 4 * length * eta <= F(1, 64)
            assert 9 * r * e + F(1, 16 * length) < F(1, 8 * length)
            for h in range(length, (6 * length - 1) // 5 + 1):
                assert e <= F(1, h)
                assert F(1, h) - F(1, 8 * length) > F(1, 2 * length)
                assert F(25, 1024 * length ** 2) < F(1, 8 * h ** 2)
                cases += 1
    return cases


if __name__ == "__main__":
    print("unique-window cases:", verify_unique_windows())
    print("leaf refinement cases:", verify_refinement())
    print("filtered inverse-bias cases:", verify_filter_bias())
    print("constant/rounding cases:", verify_constants())
