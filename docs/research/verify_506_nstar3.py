#!/usr/bin/env python3
"""Bounded exact checks for nstar3-uniform-separation-506.md (issue #506).

Standard library only.  Probabilities are exact ``fractions.Fraction``;
the logarithm in a KL value is the only floating-point operation.  These
are finite checks of identities and small cases, not proofs of the
all-parameter statements in the note.

Blocks
  1. the k* = 2 matrix identity K D K^T = lambda^2 D on a transposition
     difference
  2. the failure at k* = 3: pair 0000101 / 0001001, L = 3, has equal
     2-window marginals but K^{tensor 3} D != lambda^3 D
  3. the corrected l1 bound
     ||K^{tensor 3} D||_1 >= (2 lambda^3 - (19/20)^3) ||D||_1
  4. the transposition pair: exact KL at L = 2 and h = 256..16384 against
     c_2 = v5^2 - beta^2
  5. c_L = (L-1)(v5^2 - beta^2) exactly for L = 2..5
  6. the pre-filter integer step for B <= 10
  7. exact KL and ratio to L/h^4 for three promised pairs
"""

from __future__ import annotations

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction

P_MATCH = Fraction(19, 20)
P_MISS = Fraction(1, 60)
LAMBDA = Fraction(14, 15)
V5 = Fraction(45472, 855)
BETA = Fraction(784, 855)


def k(letter: int, observed: int) -> Fraction:
    return P_MATCH if letter == observed else P_MISS


def read_law(word: tuple[int, ...], L: int) -> dict[tuple[int, ...], Fraction]:
    h = len(word)
    law: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for start in range(h):
        partial = {(): Fraction(1)}
        for i in range(L):
            a = word[(start + i) % h]
            nxt: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for prefix, mass in partial.items():
                for observed in range(4):
                    nxt[prefix + (observed,)] += mass * k(a, observed)
            partial = nxt
        for read, mass in partial.items():
            law[read] += mass / h
    return dict(law)


def kl(p: dict, q: dict) -> float:
    return sum(float(m) * math.log(float(m) / float(q[r])) for r, m in p.items() if m > 0)


def kl_pair(S: tuple[int, ...], T: tuple[int, ...], L: int) -> float:
    p, q = read_law(S, L), read_law(T, L)
    return max(kl(p, q), kl(q, p))


def window_dist(word: tuple[int, ...], kk: int) -> dict[tuple[int, ...], Fraction]:
    h = len(word)
    counts = Counter(tuple(word[(x + i) % h] for i in range(kk)) for x in range(h))
    return {w: Fraction(v, h) for w, v in counts.items()}


def first_differing(S: tuple[int, ...], T: tuple[int, ...], L: int) -> int | None:
    for kk in range(1, L + 1):
        if window_dist(S, kk) != window_dist(T, kk):
            return kk
    return None


def apply_K(measure: dict, order: int) -> dict:
    """K^{tensor order} applied to a signed measure on ``order``-windows."""
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for window, mass in measure.items():
        partial = {(): Fraction(1)}
        for a in window:
            nxt: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for prefix, p in partial.items():
                for observed in range(4):
                    nxt[prefix + (observed,)] += p * k(a, observed)
            partial = nxt
        for read, p in partial.items():
            out[read] += mass * p
    return dict(out)


def l1(measure: dict) -> Fraction:
    return sum(abs(v) for v in measure.values())


def check_k2_identity() -> str:
    """K D K^T = lambda^2 D for the transposition 2-window difference."""
    S, T, L = (0, 0, 1), (0, 1, 0), 2
    PS, PT = window_dist(S, L), window_dist(T, L)
    D = {w: PT.get(w, 0) - PS.get(w, 0) for w in set(PS) | set(PT)}
    D = {w: v for w, v in D.items() if v != 0}
    KD = apply_K(D, L)
    lam = LAMBDA**L
    for w in set(KD) | set(D):
        assert KD.get(w, 0) == lam * D.get(w, 0), w
    return "k2_identity: K D K^T = lambda^2 D exact"


def check_k3_failure() -> str:
    """Equal 2-window marginals but K^{tensor 3} D != lambda^3 D."""
    S, T, L = (0, 0, 0, 0, 1, 0, 1), (0, 0, 0, 1, 0, 0, 1), 3
    assert first_differing(S, T, L) == 3
    PS, PT = window_dist(S, L), window_dist(T, L)
    D = {w: PT.get(w, 0) - PS.get(w, 0) for w in set(PS) | set(PT)}
    D = {w: v for w, v in D.items() if v != 0}
    KD = apply_K(D, L)
    lam = LAMBDA**L
    assert any(KD.get(w, 0) != lam * D.get(w, 0) for w in set(KD) | set(D))
    # the middle-coordinate partial sum is nonzero
    assert sum(D.get((0, b, 0), 0) for b in range(4)) != 0
    return "k3_failure: k*=3 but K^3 D != lambda^3 D"


def check_corrected_l1() -> str:
    """||K^{tensor 3} D||_1 >= (2 lambda^3 - (19/20)^3) ||D||_1, two cases."""
    S, T, L = (0, 0, 0, 0, 1, 0, 1), (0, 0, 0, 1, 0, 0, 1), 3
    PS, PT = window_dist(S, L), window_dist(T, L)
    cases = [{w: PT.get(w, 0) - PS.get(w, 0) for w in set(PS) | set(PT)}]
    # a second case: a signed measure with zero sum, not a difference of laws
    D2: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    D2[(0, 0, 0)] += Fraction(3, 7)
    D2[(1, 1, 1)] -= Fraction(2, 5)
    D2[(2, 3, 1)] -= Fraction(1, 35)
    cases.append(dict(D2))
    bound = 2 * LAMBDA**3 - Fraction(19, 20) ** 3
    for D in cases:
        D = {w: v for w, v in D.items() if v != 0}
        assert sum(D.values()) == 0
        assert l1(apply_K(D, 3)) >= bound * l1(D)
    return f"corrected_l1: bound={float(bound):.4f} holds on 2 cases"


def tilted_parts(word: tuple[int, ...], read: tuple[int, ...], L: int):
    h = len(word)
    f = Fraction(0)
    for x in range(h):
        prod = Fraction(1)
        for i in range(L):
            prod *= k(word[(x + i) % h], read[i])
        f += prod
    qa = Fraction(1)
    for y in read:
        qa *= k(0, y)
    return qa, f


def c_L(L: int) -> Fraction:
    h = 2 * L + 2
    S = tuple([0] * (h - 2) + [1, 2])
    T = tuple([0] * (h - 2) + [2, 1])
    total = Fraction(0)
    for read in itertools.product(range(4), repeat=L):
        qa, fS = tilted_parts(S, read, L)
        _, fT = tilted_parts(T, read, L)
        total += (fS - fT) ** 2 / qa
    return total / 2


def check_transposition() -> str:
    """L = 2: h^2 KL approaches c_2 = v5^2 - beta^2 from below."""
    c2 = V5**2 - BETA**2
    rows = []
    for h in (256, 1024, 4096, 16384):
        S = tuple([0] * (h - 2) + [1, 2])
        T = tuple([0] * (h - 2) + [2, 1])
        value = kl_pair(S, T, 2)
        rows.append((h, value, h * h * value))
    assert abs(rows[-1][2] - float(c2)) / float(c2) < 0.15
    assert rows[-1][2] > rows[0][2]
    return f"transposition_L2: c2={float(c2):.3f}; h^2KL=" + ",".join(f"{r[2]:.1f}" for r in rows)


def check_c_L() -> str:
    """c_L = (L-1)(v5^2 - beta^2) for the exactly computed range."""
    base = V5**2 - BETA**2
    values = []
    for L in range(2, 6):
        value = c_L(L)
        assert value == (L - 1) * base, (L, value)
        values.append(float(value))
    return "c_L=(L-1)(v5^2-beta^2) for L=2..5: " + ",".join(f"{v:.0f}" for v in values)


def check_prefilter() -> str:
    checks = 0
    for B in (2, 3, 5, 10):
        tol = Fraction(1, 50 * B * B)
        for h in range(1, B + 1):
            for hp in range(1, B + 1):
                for ca in range(h + 1):
                    c = (ca, h - ca)
                    for cb in range(hp + 1):
                        cp = (cb, hp - cb)
                        if max(abs(Fraction(cp[i], hp) - Fraction(c[i], h)) for i in range(2)) <= tol:
                            assert cp[0] * h == c[0] * hp
                            checks += 1
    return f"prefilter_integer_cases={checks}"


def check_promised_pairs() -> str:
    cases = [
        ((0, 0, 0, 1, 1), (0, 0, 1, 0, 1), 2, 100.0),
        ((0, 0, 0, 1, 0, 0, 1, 1), (0, 0, 0, 1, 1, 0, 0, 1), 5, 100.0),
        ((0, 0, 0, 1), (0, 0, 0, 0, 1, 0, 0, 1), 4, 400.0),
    ]
    out = []
    for S, T, L, floor in cases:
        if len(S) == len(T):
            assert Counter(S) == Counter(T)
        value = kl_pair(S, T, L)
        B = max(len(S), len(T))
        ratio = value / (L / B**4)
        assert ratio >= floor, (S, T, L, value, ratio)
        out.append(f"({L},{B},{ratio:.0f})")
    return "pair_ratios_to_L/B^4=" + ",".join(out)


def main() -> None:
    print(check_k2_identity())
    print(check_k3_failure())
    print(check_corrected_l1())
    print(check_transposition())
    print(check_c_L())
    print(check_prefilter())
    print(check_promised_pairs())
    print("OK: nstar3 checks passed")


if __name__ == "__main__":
    main()
