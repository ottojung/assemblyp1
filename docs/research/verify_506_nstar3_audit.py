#!/usr/bin/env python3
"""Independent finite checks for nstar3-audit-506.md (issue #506).

Standard library only.  Probabilities are exact ``fractions.Fraction``;
the logarithm in a KL value is the only floating-point operation.  These
are finite checks of identities and small cases, not proofs of the
all-parameter statements in the audit note.

Blocks
  1. the transposition pair is primitive and singleton-fibre for h <= 6
  2. the defect-window count: L+1 distinct windows contain B or C
     (L-1 contain both) for h >= L+1, not 2L-2
  3. c_L = (L-1)(v5^2 - beta^2) exactly for L = 2..6
  4. the transposition exact KL approaches c_2 from below
  5. k* = 2: K^{tensor 2} D = lambda^2 D on H tensor H
  6. the 0000101 / 0001001 counterexample: equal 2-windows, k* = 3,
     middle partial sum -1/7, K^{tensor 3} D != lambda^3 D
  7. the l1 step used for the corrected bound: ||A_J D||_1 is not
     bounded by (1/4)^{|J|} ||D||_1; the valid triangle bound
     ||K^{tensor k} D||_1 >= (2 lambda^k - 1)||D||_1 is positive for
     k <= 10
  8. the constant 2 lambda^4 = 76832/50625, not 1.417 = 2 lambda^5
  9. the sign of 2 lambda^L - (19/20)^L: positive for L <= 39 only
"""

from __future__ import annotations

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction

MATCH = Fraction(19, 20)
MISS = Fraction(1, 60)
LAM = Fraction(14, 15)
V5 = Fraction(45472, 855)
BETA = Fraction(784, 855)


def channel(letter: int, observed: int) -> Fraction:
    return MATCH if letter == observed else MISS


def spectrum(word: tuple[int, ...], length: int) -> Counter:
    h = len(word)
    return Counter(tuple(word[(x + i) % h] for i in range(length)) for x in range(h))


def primitive(word: tuple[int, ...]) -> bool:
    h = len(word)
    return all(word != word[:p] * (h // p) for p in range(1, h) if h % p == 0)


def singleton_fibre(word: tuple[int, ...], length: int) -> bool:
    """Every word of the same length and L-spectrum is a rotation of ``word``."""
    h = len(word)
    spec = spectrum(word, length)
    rotations = {word[x:] + word[:x] for x in range(h)}
    for candidate in itertools.product(range(4), repeat=h):
        if spectrum(candidate, length) == spec and candidate not in rotations:
            return False
    return True


def read_law(word: tuple[int, ...], length: int) -> dict[tuple[int, ...], Fraction]:
    h = len(word)
    law: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for start in range(h):
        for read in itertools.product(range(4), repeat=length):
            mass = Fraction(1)
            for i, observed in enumerate(read):
                mass *= channel(word[(start + i) % h], observed)
            law[read] += mass / h
    return dict(law)


def kl(p: dict, q: dict) -> float:
    return sum(
        float(mass) * math.log(float(mass) / float(q[read]))
        for read, mass in p.items()
        if mass > 0
    )


def apply_K(measure: dict, order: int) -> dict:
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for window, mass in measure.items():
        partial = {(): Fraction(1)}
        for letter in window:
            nxt: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for prefix, p in partial.items():
                for observed in range(4):
                    nxt[prefix + (observed,)] += p * channel(letter, observed)
            partial = nxt
        for read, p in partial.items():
            out[read] += mass * p
    return dict(out)


def l1(measure: dict) -> Fraction:
    return sum(abs(v) for v in measure.values())


def window_dist(word: tuple[int, ...], length: int) -> dict[tuple[int, ...], Fraction]:
    h = len(word)
    counts = Counter(tuple(word[(x + i) % h] for i in range(length)) for x in range(h))
    return {w: Fraction(v, h) for w, v in counts.items()}


def transposition_pair(h: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    return tuple([0] * (h - 2) + [1, 2]), tuple([0] * (h - 2) + [2, 1])


def tilted_parts(word: tuple[int, ...], read: tuple[int, ...], length: int):
    h = len(word)
    f = Fraction(0)
    for x in range(h):
        prod = Fraction(1)
        for i in range(length):
            prod *= channel(word[(x + i) % h], read[i])
        f += prod
    q_a = Fraction(1)
    for observed in read:
        q_a *= channel(0, observed)
    return q_a, f


def c_L(length: int) -> Fraction:
    h = 2 * length + 2
    S, T = transposition_pair(h)
    total = Fraction(0)
    for read in itertools.product(range(4), repeat=length):
        q_a, f_s = tilted_parts(S, read, length)
        _, f_t = tilted_parts(T, read, length)
        total += (f_s - f_t) ** 2 / q_a
    return total / 2


def check_class() -> str:
    for h in range(2, 7):
        S, T = transposition_pair(h)
        assert primitive(S) and primitive(T), h
        for length in range(2, h + 1):
            assert singleton_fibre(S, length), (h, length)
            assert singleton_fibre(T, length), (h, length)
    return "class: transposition pair primitive and singleton-fibre, h<=6"


def check_defect_count() -> str:
    for length in range(2, 6):
        for h in range(length + 1, length + 5):
            S, _ = transposition_pair(h)
            starts_b = [x for x in range(h) if S[x] == 1]
            starts_c = [x for x in range(h) if S[x] == 2]
            windows_b = {(x - i) % h for x in starts_b for i in range(length)}
            windows_c = {(x - i) % h for x in starts_c for i in range(length)}
            assert len(windows_b) == length and len(windows_c) == length
            assert len(windows_b & windows_c) == length - 1
            assert len(windows_b | windows_c) == length + 1
    return "defect_count: union L+1 and intersection L-1 for h>=L+1"


def check_c_L() -> str:
    base = V5**2 - BETA**2
    values = []
    for length in range(2, 7):
        value = c_L(length)
        assert value == (length - 1) * base, (length, value)
        values.append(float(value))
    return "c_L=(L-1)(v5^2-beta^2) for L=2..6: " + ",".join(f"{v:.0f}" for v in values)


def check_transposition() -> str:
    c2 = V5**2 - BETA**2
    rows = []
    for h in (256, 1024, 4096, 16384):
        S, T = transposition_pair(h)
        p, q = read_law(S, 2), read_law(T, 2)
        value = kl(p, q)
        rows.append((h, h * h * value))
    assert all(rows[i][1] < rows[i + 1][1] for i in range(len(rows) - 1))
    assert rows[-1][1] < float(c2)
    assert abs(rows[-1][1] - float(c2)) / float(c2) < 0.15
    return "transposition_L2: h^2KL=" + ",".join(f"{r[1]:.1f}" for r in rows) + f" -> c2={float(c2):.1f}"


def check_k2_identity() -> str:
    one = [Fraction(1, 4)] * 4
    h_basis = []
    for a in range(1, 4):
        v = [Fraction(0)] * 4
        v[a] = Fraction(1)
        h_basis.append([v[i] - one[i] for i in range(4)])
    for u in h_basis:
        for v in h_basis:
            D = {(i, j): u[i] * v[j] for i in range(4) for j in range(4)}
            D = {w: mass for w, mass in D.items() if mass}
            K2 = apply_K(D, 2)
            for w in set(K2) | set(D):
                assert K2.get(w, 0) == LAM**2 * D.get(w, 0), w
    return "k2_identity: K^{tensor 2} D = lambda^2 D on H tensor H"


def check_k3_counterexample() -> str:
    S = (0, 0, 0, 0, 1, 0, 1)
    T = (0, 0, 0, 1, 0, 0, 1)
    length = 3
    assert window_dist(S, 2) == window_dist(T, 2)
    assert window_dist(S, 3) != window_dist(T, 3)
    p_s, p_t = window_dist(S, length), window_dist(T, length)
    D = {w: p_t.get(w, 0) - p_s.get(w, 0) for w in set(p_s) | set(p_t)}
    D = {w: mass for w, mass in D.items() if mass}
    for c in range(3):
        for x in range(4):
            assert sum(mass for w, mass in D.items() if w[c] == x) == 0
    assert sum(D.get((0, b, 0), 0) for b in range(4)) == Fraction(-1, 7)
    K3 = apply_K(D, length)
    assert any(K3.get(w, 0) != LAM**3 * D.get(w, 0) for w in set(K3) | set(D))
    p, q = read_law(S, length), read_law(T, length)
    value = max(kl(p, q), kl(q, p))
    assert value > float(2 * LAM**6 / 49)
    return f"k3_counterexample: k*=3, K^3 D != lambda^3 D, KL={value:.3f}"


def check_l1_step_gap() -> str:
    # The nstar3 proof bounds ||A_J D||_1 by (1/4)^{|J|} ||D||_1.
    # For D = f(x,y) delta_0(z) and J = {2}, A_J D = (1/4) f(x,y) 1_z,
    # whose l1 norm equals ||D||_1, not ||D||_1/4.
    f = [[Fraction(1), Fraction(-1)], [Fraction(-1), Fraction(1)]]
    D = {(x, y, 0): f[x][y] for x in range(2) for y in range(2)}
    D = {w: mass for w, mass in D.items() if mass}
    avg = defaultdict(Fraction)
    for (x, y, _z), mass in D.items():
        avg[(x, y)] += mass
    A_J = {(x, y, z): avg[(x, y)] / 4 for x in range(2) for y in range(2) for z in range(4)}
    assert l1(A_J) == l1(D)
    return "l1_step_gap: ||A_J D||_1 = ||D||_1 for J={2}, so the 1/4^|J| step is false"


def check_triangle_bound() -> str:
    # A valid but weaker bound: ||K^{tensor k} D||_1 >= (2 lambda^k - 1)||D||_1
    # on the zero-one-coordinate-marginal subspace, positive for k <= 10.
    u = [Fraction(3, 4), Fraction(-1, 4), Fraction(-1, 4), Fraction(-1, 4)]
    d = [Fraction(1), Fraction(1), Fraction(1), Fraction(-56)]
    D = {(i, j, l): u[i] * u[j] * d[l] for i in range(4) for j in range(4) for l in range(4)}
    D = {w: mass for w, mass in D.items() if mass}
    for c in range(3):
        for x in range(4):
            assert sum(mass for w, mass in D.items() if w[c] == x) == 0
    K3 = apply_K(D, 3)
    assert l1(K3) >= (2 * LAM**3 - 1) * l1(D)
    for length in range(1, 11):
        assert 2 * LAM**length - 1 > 0, length
    assert 2 * LAM**11 - 1 < 0
    return f"triangle_bound: l1 ratio={float(l1(K3)/l1(D)):.4f} >= 2lambda^3-1={float(2*LAM**3-1):.4f}"


def check_constants() -> str:
    assert 2 * LAM**4 == Fraction(76832, 50625)
    assert 2 * LAM**4 != Fraction(1417, 1000)
    assert abs(float(2 * LAM**5) - 1.417) < 0.001
    for length in range(1, 40):
        assert 2 * LAM**length - Fraction(19, 20) ** length > 0, length
    assert 2 * LAM**40 - Fraction(19, 20) ** 40 < 0
    return "constants: 2lambda^4=76832/50625; 2lambda^L-(19/20)^L>0 iff L<=39"


def main() -> None:
    print(check_class())
    print(check_defect_count())
    print(check_c_L())
    print(check_transposition())
    print(check_k2_identity())
    print(check_k3_counterexample())
    print(check_l1_step_gap())
    print(check_triangle_bound())
    print(check_constants())
    print("OK: nstar3 audit checks passed")


if __name__ == "__main__":
    main()
