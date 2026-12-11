#!/usr/bin/env python3
"""Bounded exact checks for nstar2-separation-506.md (issue #506, session 49).

Standard library only. Probabilities are exact ``fractions.Fraction``;
the logarithm in a KL value is the only floating-point operation. These are
finite checks of identities, explicit pairs and small cases. They are not
proofs of the all-parameter statements in the note.
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

# 5% symmetric substitution channel.
P_MATCH = Fraction(19, 20)
P_MISS = Fraction(1, 60)
LAMBDA = Fraction(14, 15)

# Exact Gram entries of Z under the all-A read law, A = letter 0.
# v5 = E[Z^2] = 45472/855, beta = E[Z_a Z_b] = 784/855, alpha = v5-beta.
V5 = Fraction(45472, 855)
BETA = Fraction(784, 855)
ALPHA = V5 - BETA


def k(letter: int, observed: int) -> Fraction:
    return P_MATCH if letter == observed else P_MISS


def z(letter: int, observed: int) -> Fraction:
    return k(letter, observed) / k(0, observed) - 1


def read_law(word: tuple[int, ...], L: int) -> dict[tuple[int, ...], Fraction]:
    """Exact noisy length-L read law of a circular word."""
    h = len(word)
    law: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for start in range(h):
        window = tuple(word[(start + i) % h] for i in range(L))
        partial = {(): Fraction(1)}
        for letter in window:
            nxt: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for prefix, mass in partial.items():
                for observed in range(4):
                    nxt[prefix + (observed,)] += mass * k(letter, observed)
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
    return not any(
        n % d == 0 and all(word[i] == word[i % d] for i in range(n))
        for d in range(1, n)
    )


def spectrum(word: tuple[int, ...], L: int) -> tuple:
    h = len(word)
    counts = Counter(tuple(word[(x + i) % h] for i in range(L)) for x in range(h))
    return tuple(sorted(counts.items()))


def singleton_fibre(word: tuple[int, ...], L: int) -> bool:
    """True iff exactly one rotation class of length len(word) has the spectrum."""
    h = len(word)
    classes = {canon(w) for w in product(range(4), repeat=h)}
    target = spectrum(word, L)
    return sum(1 for c in classes if spectrum(c, L) == target) == 1


def check_refutation_identity() -> int:
    """q_{A^(h-1)B} = q_A (1 + S_B/h) exactly, for small L, h."""
    checks = 0
    for L, h in ((2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5)):
        S = tuple([0] * (h - 1) + [1])
        law = read_law(S, L)
        tilted: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
        for read in product(range(4), repeat=L):
            qa = Fraction(1)
            u = Fraction(0)
            for y in read:
                qa *= k(0, y)
                u += z(1, y)
            tilted[read] = qa * (1 + u / h)
        assert dict(tilted) == law, (L, h, "one-C identity failed")
        checks += 1
    return checks


def same_length_tilted_kl(L: int, h: int) -> float:
    """KL(q_{A^(h-1)B} || q_{A^(h-1)C}) from the exact multinomial law."""
    total = 0.0
    probs = (P_MATCH, P_MISS, P_MISS, 2 * P_MISS)  # letters A, B, C, other under q_A
    for nb in range(L + 1):
        for nc in range(L - nb + 1):
            for no in range(L - nb - nc + 1):
                na = L - nb - nc - no
                weight = Fraction(math.factorial(L), 1) / (
                    math.factorial(nb) * math.factorial(nc)
                    * math.factorial(no) * math.factorial(na)
                )
                weight *= probs[0] ** na * probs[1] ** nb * probs[2] ** nc * probs[3] ** no
                u = float(56 * nb - Fraction(56, 57) * na) / h
                v = float(56 * nc - Fraction(56, 57) * na) / h
                total += float(weight) * (1 + u) * math.log((1 + u) / (1 + v))
    return total


def check_refutation_rate() -> list[tuple[int, int, float]]:
    """KL = (L alpha/h^2)(1+o(1)), so KL < 1/h once h is large."""
    rows = []
    for L in (2, 3):
        for h in (100, 1000):
            value = same_length_tilted_kl(L, h)
            rows.append((L, h, value))
            if h >= 1000:
                assert value < 1.0 / h, (L, h, value)
    return rows


def check_refutation_singleton() -> int:
    checks = 0
    for L, h in ((2, 4), (2, 5), (3, 5)):
        S = tuple([0] * (h - 1) + [1])
        T = tuple([0] * (h - 1) + [2])
        assert primitive(S) and primitive(T)
        assert singleton_fibre(S, L) and singleton_fibre(T, L), (L, h)
        checks += 1
    return checks


def check_transposition() -> list[tuple[int, int, float]]:
    """Equal-composition same-length pair: h*KL decreases (finite evidence)."""
    rows = []
    for L, hs in ((2, (16, 64, 256, 1024)), (3, (16, 64, 256))):
        previous = None
        for h in hs:
            S = tuple([0] * (h - 2) + [1, 2])
            T = tuple([0] * (h - 2) + [2, 1])
            ls, lt = read_law(S, L), read_law(T, L)
            value = max(kl(ls, lt), kl(lt, ls))
            rows.append((L, h, value))
            if previous is not None:
                assert value * h < previous * 0.95, (L, h, value, previous)
            previous = value * h
    for L, h in ((2, 4), (2, 5), (2, 6)):
        S = tuple([0] * (h - 2) + [1, 2])
        T = tuple([0] * (h - 2) + [2, 1])
        assert primitive(S) and primitive(T)
        assert singleton_fibre(S, L) and singleton_fibre(T, L), (L, h)
        assert Counter(S) == Counter(T)
    return rows


def check_pair_marginal() -> int:
    """For integer D with zero row and column sums, K D K^T = lambda^2 D."""
    K = [[k(a, y) for y in range(4)] for a in range(4)]
    cases = []
    base = [
        [0, 1, 0, -1],
        [0, 0, 0, 0],
        [0, -1, 0, 1],
        [0, 0, 0, 0],
    ]
    cases.append([[Fraction(x) for x in row] for row in base])
    cases.append([
        [Fraction(2), Fraction(-1), Fraction(-1), Fraction(0)],
        [Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(2), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(1)],
    ])
    for D in cases:
        for row in D:
            assert sum(row) == 0
        for j in range(4):
            assert sum(D[i][j] for i in range(4)) == 0
        # (K D K^T)(a,b) = sum_{x,y} K(a,x) D(x,y) K(b,y)
        noisy = [
            [sum(K[a][x] * D[x][y] * K[b][y] for x in range(4) for y in range(4)) for b in range(4)]
            for a in range(4)
        ]
        expected = [[LAMBDA * LAMBDA * D[a][b] for b in range(4)] for a in range(4)]
        assert noisy == expected, (noisy, expected)
    return len(cases)


def kstar(S: tuple[int, ...], T: tuple[int, ...], L: int) -> int:
    """Least k <= L with differing k-window distributions, or L+1."""
    for kk in range(1, L + 1):
        cs = Counter(tuple(S[(x + i) % len(S)] for i in range(kk)) for x in range(len(S)))
        ct = Counter(tuple(T[(x + i) % len(T)] for i in range(kk)) for x in range(len(T)))
        # Proportional compositions: compare ct[x] with m * cs[x], m = len(T)/len(S).
        m = len(T) // len(S)
        if any(ct[x] != m * cs[x] for x in set(cs) | set(ct)):
            return kk
    return L + 1


def check_kstar_theorem() -> list[tuple]:
    """Exact examples: KL >= 2 lambda^(2 k*) / h'^2 and k* can reach L."""
    lam = float(LAMBDA)
    cases = [
        ((0, 0, 1), (0, 0, 0, 1, 0, 1), 3),
        ((0, 0, 0, 1), (0, 0, 0, 0, 1, 0, 0, 1), 4),
    ]
    rows = []
    for S, T, L in cases:
        assert primitive(S) and primitive(T)
        assert singleton_fibre(S, L) and singleton_fibre(T, L), (S, T, L)
        ks = kstar(S, T, L)
        ls, lt = read_law(S, L), read_law(T, L)
        value = max(kl(ls, lt), kl(lt, ls))
        bound = 2 * lam ** (2 * ks) / len(T) ** 2
        assert value >= 10 * bound, (S, T, L, ks, value, bound)
        rows.append((S, T, L, ks, value, bound))
    # An explicit k* = L case at L = 4.
    assert rows[1][3] == 4
    return rows


def check_prefilter_lemma() -> int:
    """Integer step: |c'/h' - c/h| <= 1/(50 B^2) forces c'h = c h'."""
    checks = 0
    for B in (2, 3, 5, 10):
        tolerance = Fraction(1, 50 * B * B)
        for h in range(1, B + 1):
            for hp in range(1, B + 1):
                for ca in range(h + 1):
                    c = (ca, h - ca)
                    for cb in range(hp + 1):
                        cp = (cb, hp - cb)
                        if max(abs(Fraction(cp[i], hp) - Fraction(c[i], h)) for i in range(2)) <= tolerance:
                            assert cp[0] * h == c[0] * hp and cp[1] * h == c[1] * hp, (B, h, hp, c, cp)
                            checks += 1
    return checks


def check_proportional_pairs() -> list[tuple]:
    """Explicit promised proportional pairs stay well above L/h'^4."""
    cases = [
        ((0, 0, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
        ((0, 0, 1), (0, 0, 0, 1, 0, 1), 3),
        ((0, 0, 0, 1), (0, 0, 0, 0, 1, 0, 0, 1), 4),
    ]
    rows = []
    for S, T, L in cases:
        assert primitive(S) and primitive(T)
        assert singleton_fibre(S, L) and singleton_fibre(T, L), (S, T, L)
        ls, lt = read_law(S, L), read_law(T, L)
        value = max(kl(ls, lt), kl(lt, ls))
        target = L / len(T) ** 4
        assert value >= 10 * target, (S, T, L, value, target)
        rows.append((S, T, L, value, value / target))
    return rows


def main() -> None:
    n1 = check_refutation_identity()
    rows2 = check_refutation_rate()
    n3 = check_refutation_singleton()
    rows4 = check_transposition()
    n5 = check_pair_marginal()
    rows6 = check_kstar_theorem()
    n7 = check_prefilter_lemma()
    rows8 = check_proportional_pairs()
    print(f"one-C identities={n1}; refutation KL rows={len(rows2)}; "
          f"refutation singleton cases={n3}; transposition rows={len(rows4)}; "
          f"pair-marginal exact cases={n5}; k* examples={len(rows6)}; "
          f"pre-filter integer cases={n7}; proportional pairs={len(rows8)}")
    print("refutation KL (L,h,KL): " + ", ".join(f"({L},{h},{v:.3g})" for L, h, v in rows2))
    print("transposition h*KL: " + ", ".join(f"({L},{h},{v * h:.3g})" for L, h, v in rows4))
    print("k* examples (k*,KL,bound): " + ", ".join(f"({r[3]},{r[4]:.3g},{r[5]:.3g})" for r in rows6))
    print("proportional pairs (L,KL,KL/(L/h'^4)): "
          + ", ".join(f"({r[2]},{r[3]:.3g},{r[4]:.0f})" for r in rows8))


if __name__ == "__main__":
    main()
