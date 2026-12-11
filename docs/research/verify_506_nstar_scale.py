#!/usr/bin/env python3
"""Bounded exact checks for nstar-scale-506.md (issue #506, session 49).

Standard library only, exact ``fractions.Fraction`` for every probability.
These are finite checks of algebraic identities and small exhaustive cases;
they are evidence, not proofs of the all-L statements in the note.
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

# 5% symmetric substitution channel.
P_MATCH = Fraction(19, 20)
P_MISS = Fraction(1, 60)

# Inverse-channel second moment for one coordinate, v5 = chi^2(K_C, K_A).
V5 = Fraction(45472, 855)


def read_law(word: tuple[int, ...], L: int) -> dict[tuple[int, ...], Fraction]:
    """Exact noisy length-L read law of a circular word, as a sparse map."""
    h = len(word)
    law: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for start in range(h):
        window = tuple(word[(start + i) % h] for i in range(L))
        partial = {(): Fraction(1)}
        for letter in window:
            nxt: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for prefix, mass in partial.items():
                for observed in range(4):
                    prob = P_MATCH if observed == letter else P_MISS
                    nxt[prefix + (observed,)] += mass * prob
            partial = nxt
        for read, mass in partial.items():
            law[read] += mass / h
    return dict(law)


def kl(p: dict, q: dict) -> float:
    total = 0.0
    for word, mass in p.items():
        other = q.get(word)
        if other is None or other == 0:
            return float("inf")
        total += float(mass) * math.log(float(mass) / float(other))
    return total


def canon(word: tuple[int, ...]) -> tuple[int, ...]:
    n = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(n))


def primitive(word: tuple[int, ...]) -> bool:
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and all(word[i] == word[i % d] for i in range(n)):
            return False
    return True


def spectrum(word: tuple[int, ...], L: int) -> tuple:
    h = len(word)
    counts = Counter(tuple(word[(x + i) % h] for i in range(L)) for x in range(h))
    return tuple(sorted(counts.items()))


def singleton_classes(h: int, L: int) -> list[tuple[int, ...]]:
    classes: dict[tuple[int, ...], tuple[int, ...]] = {}
    for word in product(range(4), repeat=h):
        c = canon(word)
        if c not in classes and primitive(word):
            classes[c] = word
    by_spectrum: dict[tuple, list[tuple[int, ...]]] = defaultdict(list)
    for c, word in classes.items():
        by_spectrum[spectrum(word, L)].append(c)
    return [word for c, word in classes.items() if len(by_spectrum[spectrum(word, L)]) == 1]


def tilted_one_C_KL(L: int, h: int) -> float:
    """E[(1+S/h) log((1+S/h)/(1+S/(h+1)))] with S = sum_i Z_i, A = letter 0.

    Exact probabilities from the multinomial weights; the logarithm is the
    only floating-point operation. Valid for h >= L by q_h = q_A(1+S/h).
    """
    total = 0.0
    for n_c in range(L + 1):
        for n_a in range(L - n_c + 1):
            n_other = L - n_c - n_a
            weight = Fraction(math.factorial(L), 1)
            weight /= math.factorial(n_c) * math.factorial(n_a) * math.factorial(n_other)
            weight *= Fraction(1, 60) ** n_c * Fraction(19, 20) ** n_a * Fraction(2, 60) ** n_other
            s = 56 * n_c - Fraction(56, 57) * n_a
            u = float(s) / h
            w = float(s) / (h + 1)
            total += float(weight) * (1 + u) * math.log((1 + u) / (1 + w))
    return total


def check_one_C_identity() -> int:
    """q_h = q_A (1 + S/h) for one-C words, hence the tilted KL formula."""
    checks = 0
    for L in (2, 3):
        for h in (L, L + 1, 2 * L):
            low = tuple([1] + [0] * (h - 1))
            high = tuple([1] + [0] * h)
            exact = kl(read_law(low, L), read_law(high, L))
            tilt = tilted_one_C_KL(L, h)
            assert abs(tilt - exact) <= 1e-9 * max(1.0, abs(exact)), (L, h, tilt, exact)
            checks += 1
    return checks


def gram_matrix() -> list[list[Fraction]]:
    """G[a][b] = E_{K_A}[Z^a Z^b] for the 5% channel, A = letter 0."""
    def k(letter: int, observed: int) -> Fraction:
        return P_MATCH if letter == observed else P_MISS

    def z(letter: int, observed: int) -> Fraction:
        return k(letter, observed) / k(0, observed) - 1

    G = [[Fraction(0)] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(4):
            G[a][b] = sum(k(0, y) * z(a, y) * z(b, y) for y in range(4))
    return G


def check_degree_one() -> int:
    """Adjacent primitive pairs: Delta != 0 and Delta^T G Delta >= v5."""
    G = gram_matrix()
    assert G[0] == [Fraction(0)] * 4  # Z^A is identically zero
    # The non-A block is alpha I + beta (J-I) with alpha > v5/2, beta > 0.
    alpha = G[1][1] - G[1][2]
    beta = G[1][2]
    assert alpha > V5 / 2 and beta > 0
    for a in (1, 2, 3):
        for b in (1, 2, 3):
            expect = alpha + beta if a == b else beta
            assert G[a][b] == expect
    # Integer minimisation: value = alpha ||x||^2 + beta (sum x)^2.
    best = None
    for x in product(range(-4, 5), repeat=3):
        if not any(x):
            continue
        value = alpha * sum(v * v for v in x) + beta * sum(x) ** 2
        if best is None or value < best:
            best = value
    assert best == V5, best
    checks = 0
    for L in (2, 3):
        for h in range(L, L + 4 if L == 2 else L + 3):
            lows = singleton_classes(h, L)
            highs = singleton_classes(h + 1, L)
            for S in lows:
                cs = Counter(S)
                for T in highs:
                    ct = Counter(T)
                    delta = [h * ct[a] - (h + 1) * cs[a] for a in range(4)]
                    assert any(delta), "Delta vanishes for adjacent lengths"
                    # Sum over a,b of Delta_a Delta_b G_ab (Delta_0 drops out).
                    form = sum(delta[a] * delta[b] * G[a][b] for a in range(4) for b in range(4))
                    assert form >= V5, (L, h, S, T, form)
                    checks += 1
    return checks


def check_min_pair() -> int:
    """Exhaustive small cases: the closest cross-length pair is one-C."""
    checks = 0
    for L, h_max in ((2, 5), (3, 4)):
        for h in range(L, h_max):
            lows = singleton_classes(h, L)
            highs = singleton_classes(h + 1, L)
            laws_low = {w: read_law(w, L) for w in lows}
            laws_high = {w: read_law(w, L) for w in highs}
            best = None
            best_pair = None
            for S in lows:
                for T in highs:
                    value = max(kl(laws_low[S], laws_high[T]), kl(laws_high[T], laws_low[S]))
                    if best is None or value < best:
                        best, best_pair = value, (S, T)
            one_C = max(
                kl(laws_low[tuple([0] * (h - 1) + [1])], laws_high[tuple([0] * h + [1])]),
                kl(laws_high[tuple([0] * h + [1])], laws_low[tuple([0] * (h - 1) + [1])]),
            )
            assert abs(best - one_C) <= 1e-12 * max(1.0, one_C), (L, h, best, best_pair, one_C)
            checks += 1
    return checks


def check_asymptotic_ratio() -> tuple[int, float, float]:
    """Exact one-C KL at h >> L approaches L*v5/(2 h^4)."""
    checks = 0
    worst_low, worst_high = 1.0, 0.0
    for L in (2, 3, 10):
        for h in (200 * L, 1000 * L):
            exact = tilted_one_C_KL(L, h)
            predicted = float(L * V5 / (2 * h ** 4))
            ratio = exact / predicted
            worst_low = min(worst_low, ratio)
            worst_high = max(worst_high, ratio)
            checks += 1
    return checks, worst_low, worst_high


def check_constants() -> int:
    """The sharpened lower-bound constant dominates the recorded one."""
    recorded = math.log(2) / (684 * float(V5))
    sharpened = 2.0 / float(V5)
    assert sharpened > 1000 * recorded
    return 1


def main() -> None:
    n1 = check_one_C_identity()
    n2 = check_degree_one()
    n3 = check_min_pair()
    n4, lo, hi = check_asymptotic_ratio()
    n5 = check_constants()
    print(f"one-C identities={n1}; degree-one adjacent pairs={n2}; "
          f"exhaustive closest-pair cases={n3}; asymptotic ratios={n4} "
          f"(range {lo:.4f}..{hi:.4f}); constant comparison={n5}")


if __name__ == "__main__":
    main()
