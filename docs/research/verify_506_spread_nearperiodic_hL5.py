#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL5-506.md (#506 M2).

Stdlib-only, deterministic. Checks the O(L)-per-read placement-free
histogram/regime gate (background+defect-mass proposer) and the fail-closed
obstruction for large-D genome recovery from histogram-only information.

Usage:
  python3 -I docs/research/verify_506_spread_nearperiodic_hL5.py
  python3 -I docs/research/verify_506_spread_nearperiodic_hL5.py --mutate
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction
from itertools import product
import random

ALPH = "ACGT"
Q = 4
EPS = Fraction(1, 20)


def tau_star(L: int) -> int:
    # sepgen small-separation scale (named regime boundary)
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


def D_a(S: str, a: str) -> int:
    return sum(1 for c in S if c != a)


def hist(S: str) -> dict[str, int]:
    h = {a: 0 for a in ALPH}
    for c in S:
        h[c] += 1
    return h


def D_eff(S: str) -> tuple[int, str]:
    h = hist(S)
    # argmin D_a = argmax n_a; tie-break lexicographic on alphabet (deterministic)
    a_star = min(ALPH, key=lambda a: (D_a(S, a), a))
    return D_a(S, a_star), a_star


def regime_gate(S: str, L: int) -> dict:
    # O(L) one-pass histogram + O(q) argmax
    h = hist(S)
    a_hat = max(ALPH, key=lambda a: (h[a], -ALPH.index(a)))
    # deterministic tie-break: max count then lexicographic smallest letter
    a_hat = min(ALPH, key=lambda a: (-h[a], a))
    D_hat = L - h[a_hat]
    t = tau_star(L)
    return {
        "a_hat": a_hat,
        "D_hat": D_hat,
        "tau_star": t,
        "small_defect": D_hat <= t,
        "large_D": D_hat > t,
        "hist": h,
    }


def constant_proposer(a_hat: str, L: int) -> str:
    return a_hat * L


def hamming(X: str, Y: str) -> int:
    return sum(1 for x, y in zip(X, Y) if x != y)


def min_hamming_over_rotations(S: str, T: str) -> int:
    # exact for small L (verifier only)
    L = len(S)
    return min(hamming(S, T[r:] + T[:r]) for r in range(L))


def all_rotations(S: str) -> list[str]:
    L = len(S)
    return [S[r:] + S[:r] for r in range(L)]


def is_rotation(S: str, T: str) -> bool:
    return T in (S + S)[:-1]


def noisy_read_probs(bg: str) -> dict[str, Fraction]:
    # symmetric substitution epsilon=1/20 over 4 letters
    p = {}
    for b in ALPH:
        p[b] = (Fraction(1, 1) - EPS) if b == bg else (EPS / Fraction(Q - 1, 1))
    return p


def expected_hist_from_genome(S: str) -> dict[str, Fraction]:
    # E[n_b(Y) | S] = sum_j P(Y_j=b | S_j)
    E = {b: Fraction(0, 1) for b in ALPH}
    for sj in S:
        p = noisy_read_probs(sj)
        for b in ALPH:
            E[b] += p[b]
    return E


def check_D_eff_bounds() -> None:
    rng = random.Random(5065)
    for L in [2, 3, 4, 5, 7, 8, 11, 16, 17, 31, 32, 64]:
        for _ in range(30):
            S = "".join(rng.choice(ALPH) for _ in range(L))
            d, a = D_eff(S)
            h = hist(S)
            assert d == L - max(h.values())
            assert d == D_a(S, a)
            assert 0 <= d <= L - math.ceil(L / Q)
            if d == 0:
                assert len(set(S)) == 1
        # constant
        d, a = D_eff("A" * L)
        assert d == 0
        # balanced
        if L % 4 == 0:
            Sbal = ("ACGT" * (L // 4))
            d, a = D_eff(Sbal)
            assert d == L - L // 4
            assert d == 3 * L // 4


def check_regime_gate_correctness() -> None:
    rng = random.Random(50651)
    for L in [4, 8, 11, 16, 31, 32, 64, 101]:
        for _ in range(40):
            S = "".join(rng.choice(ALPH) for _ in range(L))
            g = regime_gate(S, L)
            d_eff, a_eff = D_eff(S)
            # gate computes exact histogram argmax/min-defect
            assert g["D_hat"] == d_eff
            assert D_a(S, g["a_hat"]) == d_eff
            assert g["D_hat"] == L - g["hist"][g["a_hat"]]
            assert g["tau_star"] == tau_star(L)
            assert g["small_defect"] == (g["D_hat"] <= tau_star(L))
            assert g["large_D"] == (g["D_hat"] > tau_star(L))
            assert g["small_defect"] != g["large_D"]
    # explicit boundary witnesses
    # small-defect: two defects
    L = 101
    S = list("A" * L)
    S[0] = "C"
    S[10] = "C"
    S = "".join(S)
    g = regime_gate(S, L)
    assert g["D_hat"] == 2
    assert g["a_hat"] == "A"
    assert g["small_defect"]
    # large-D balanced
    L = 32
    S = "ACGT" * 8
    g = regime_gate(S, L)
    assert g["D_hat"] == 24
    assert g["large_D"]


def check_constant_proposer_cost_and_error() -> None:
    # O(L) per read: one pass histogram + one pass fill/compare; verifier models exact output.
    for L in [8, 16, 32, 64]:
        S = "ACGT" * (L // 4)
        g = regime_gate(S, L)
        T = constant_proposer(g["a_hat"], L)
        assert len(T) == L
        # constant proposer error equals D_a_hat(S)
        assert hamming(S, T) == g["D_hat"]
        assert hamming(S, T) == 3 * L // 4
        # also minimum over rotations is same for constant string
        assert min_hamming_over_rotations(S, T) == 3 * L // 4

    # small-defect case: constant proposer is close in Hamming but loses pattern
    L = 101
    S = list("A" * L)
    S[0] = "C"
    S[10] = "G"
    S = "".join(S)
    g = regime_gate(S, L)
    T = constant_proposer(g["a_hat"], L)
    assert g["a_hat"] == "A"
    assert hamming(S, T) == 2
    # but T is not a rotation of S
    assert not is_rotation(S, T)


def check_histogram_only_obstruction_witness() -> None:
    # Large-D explicit witness family: same histogram, different genomes, not
    # recoverable by any function of histogram alone.
    L = 16
    S1 = "ACGT" * 4                 # period 4
    S2 = "AACCGGTT" * 2             # period 8, same multiset
    S3 = "AAAACCCCGGGGTTTT"         # block-balanced
    assert len(S1) == len(S2) == len(S3) == L
    h1, h2, h3 = hist(S1), hist(S2), hist(S3)
    assert h1 == h2 == h3 == {"A": 4, "C": 4, "G": 4, "T": 4}
    # all are large-D
    for S in [S1, S2, S3]:
        g = regime_gate(S, L)
        assert g["D_hat"] == 12
        assert g["large_D"]
    # different as circular words (not rotations)
    assert not is_rotation(S1, S2)
    assert not is_rotation(S1, S3)
    assert not is_rotation(S2, S3)
    # histogram-only proposer gives identical output/input summary
    assert regime_gate(S1, L)["hist"] == regime_gate(S2, L)["hist"]
    # expected noisy-read histogram also identical because it depends only on
    # the symbol multiset counts (sum of per-position channel columns)
    E1 = expected_hist_from_genome(S1)
    E2 = expected_hist_from_genome(S2)
    E3 = expected_hist_from_genome(S3)
    assert E1 == E2 == E3
    # explicit expected values: for balanced multiset, every output letter has
    # E[n_b] = L/4 regardless of b (symmetric channel + balanced input)
    for b in ALPH:
        assert E1[b] == Fraction(L, 4)

    # Therefore any proposer that is a function only of H(Y) (or of E[H(Y)|S],
    # which is histogram-only here) cannot distinguish S1,S2,S3.
    # Witness: constant proposer from histogram gives same a_hat under same tie
    # (lexicographic) and same Hamming error 12, but the genomes differ by
    # large circular Hamming distance.
    d12 = min_hamming_over_rotations(S1, S2)
    d13 = min_hamming_over_rotations(S1, S3)
    d23 = min_hamming_over_rotations(S2, S3)
    assert d12 == 12
    assert d13 == 12
    assert d23 == 12


def check_large_D_regime_boundary() -> None:
    # large D means D_eff > tau_*(L); show explicit families
    for L in [16, 32, 64, 256]:
        Sbal = ("ACGT" * (L // 4))
        g = regime_gate(Sbal, L)
        assert g["D_hat"] == 3 * L // 4
        assert g["large_D"]
        assert g["D_hat"] > g["tau_star"]
        # constant proposer is far from every rotation (Hamming 3L/4)
        T = constant_proposer(g["a_hat"], L)
        assert min_hamming_over_rotations(Sbal, T) == 3 * L // 4

    # small-defect family stays below boundary for relevant L
    for L in [64, 256, 1024]:
        S = list("A" * L)
        S[0] = "C"
        S[L // 3] = "G"
        g = regime_gate("".join(S), L)
        assert g["D_hat"] == 2
        assert g["small_defect"]
        assert g["D_hat"] <= g["tau_star"]


def check_expected_histogram_small_defect_signal() -> None:
    # For small-defect genome, background letter has larger expected count.
    L = 100
    S = ["A"] * L
    for i in [0, 10, 20]:
        S[i] = "C"
    S = "".join(S)
    E = expected_hist_from_genome(S)
    # E[n_A] = (L-D)(1-eps) + D*eps/3
    D = 3
    assert E["A"] == Fraction(L - D, 1) * (Fraction(1, 1) - EPS) + Fraction(D, 1) * (EPS / Fraction(3, 1))
    # E[n_C] = D*(1-eps) + (L-D)*eps/3
    assert E["C"] == Fraction(D, 1) * (Fraction(1, 1) - EPS) + Fraction(L - D, 1) * (EPS / Fraction(3, 1))
    assert E["A"] > E["C"]
    assert E["A"] > E["G"] == E["T"]
    # margin is large: (L-2D)(1-4eps/3)
    margin = E["A"] - E["C"]
    assert margin == Fraction(L - 2 * D, 1) * (Fraction(1, 1) - Fraction(4, 1) * EPS / Fraction(3, 1))
    assert margin == Fraction(94, 1) * Fraction(14, 15)


def check_route_level_costs() -> None:
    # Explicit counting witnesses (route-level, not lower bounds).
    for L in [8, 32, 256, 1024]:
        # histogram gate: one pass over L symbols + q-way argmax
        hist_ops = L + Q
        assert hist_ops == L + 4
        # direct all-lag O(L^2)
        direct = L * (L - 1)
        # FFT model O(L log L)
        fft = math.ceil(L * math.log2(L)) if L > 1 else 1
        assert direct >= fft
        assert hist_ops <= L + 4
        # histogram gate is O(L) and strictly cheaper than all-lag routes
        assert hist_ops <= direct
    # large-D worst case: direct is quadratic
    L = 256
    Sbal = "ACGT" * (L // 4)
    D = D_eff(Sbal)[0]
    assert D == 192
    direct_defect = L + D * L
    fft_env = 9 * 512 * 9  # 2q+1 padded FFTs for L=256 -> pad 512, log2 9
    assert direct_defect == 49408
    assert fft_env == 41472
    assert direct_defect > fft_env  # matches hL3 witness
    # but histogram gate is just 260
    assert L + Q == 260


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    checks = [
        ("D_eff_bounds", check_D_eff_bounds),
        ("regime_gate_correctness", check_regime_gate_correctness),
        ("constant_proposer_cost_and_error", check_constant_proposer_cost_and_error),
        ("histogram_only_obstruction_witness", check_histogram_only_obstruction_witness),
        ("large_D_regime_boundary", check_large_D_regime_boundary),
        ("expected_histogram_small_defect_signal", check_expected_histogram_small_defect_signal),
        ("route_level_costs", check_route_level_costs),
    ]

    if args.mutate:
        # Flip one assertion: balanced genome should NOT be large-D.
        L = 32
        Sbal = "ACGT" * 8
        g = regime_gate(Sbal, L)
        assert not g["large_D"]  # deliberately false
        print("MUTATION SURVIVED")
        return

    for name, fn in checks:
        fn()
        print(f"ok {name}")
    print("verify_506_spread_nearperiodic_hL5: OK")


if __name__ == "__main__":
    main()
