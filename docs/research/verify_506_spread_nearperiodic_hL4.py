#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL4-506.md (#506 M2).

Stdlib-only, deterministic. Checks the explicit O(L log L) per-read all-lag
convolution identity / certificate boundary for the small-defect regime
D_def(S)=|P| <= tau_*(L), and the fail-closed boundary outside it.

Usage:
  python3 -I docs/research/verify_506_spread_nearperiodic_hL4.py
  python3 -I docs/research/verify_506_spread_nearperiodic_hL4.py --mutate
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction
from itertools import product

# --- constants (epsilon = 1/20) ---
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)  # 1 - 1/60
S0 = Fraction(171, 3136)
S1 = Fraction(3195, 3136)
A_COEFF = Fraction(57, 56)
B_COEFF = Fraction(-3, 56)


def tau_star(L: int) -> int:
    # tau_*(L) = ceil((ln(2.5 L) + ln(8.7 L)) / 1.255)  (sepgen-506.md)
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


def chi(z: int) -> Fraction:
    # z in {0,1}
    return Fraction(60 * z - 3, 56)


def marks_from_word(word: list[str], bg: str = "a") -> list[int]:
    return [0 if c == bg else 1 for c in word]


def chi_vec(zs: list[int]) -> list[Fraction]:
    return [chi(z) for z in zs]


def direct_autocorr(x: list[Fraction]) -> list[Fraction]:
    L = len(x)
    out = []
    for d in range(L):
        s = Fraction(0, 1)
        for j in range(L):
            s += x[j] * x[(j + d) % L]
        out.append(s)
    return out


def c_profile(P: list[int], L: int) -> list[int]:
    # c_P(d) = number of x in P with x+d in P
    Pset = set(P)
    out = []
    for d in range(L):
        out.append(sum(1 for x in P if (x + d) % L in Pset))
    return out


def dft_complex(vec: list[complex]) -> list[complex]:
    L = len(vec)
    out = []
    for k in range(L):
        s = 0j
        for j, v in enumerate(vec):
            ang = 2.0 * math.pi * k * j / L
            s += v * complex(math.cos(ang), math.sin(ang))
        out.append(s)
    return out


def idft_complex(vec: list[complex]) -> list[complex]:
    L = len(vec)
    out = []
    for d in range(L):
        s = 0j
        for k, v in enumerate(vec):
            ang = -2.0 * math.pi * k * d / L
            s += v * complex(math.cos(ang), math.sin(ang))
        out.append(s / L)
    return out


def fft_autocorr_real(x: list[float]) -> list[float]:
    # O(L log L) algorithmic route (real FFT representation via DFT for verifier)
    L = len(x)
    X = dft_complex([complex(v, 0.0) for v in x])
    power = [v.conjugate() * v for v in X]  # |X_k|^2
    corr = idft_complex(power)
    return [c.real for c in corr]


def is_close(a: float, b: float, tol: float = 1e-8) -> bool:
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


# --- checks ---

def check_constants() -> None:
    assert P_BG == Fraction(1, 20)
    assert P_DEF == Fraction(59, 60)
    assert chi(0) == Fraction(-3, 56)
    assert chi(1) == Fraction(57, 56)
    # E[chi|bg] = p_bg*chi(1) + (1-p_bg)*chi(0)
    E_bg = P_BG * chi(1) + (1 - P_BG) * chi(0)
    E_def = P_DEF * chi(1) + (1 - P_DEF) * chi(0)
    assert E_bg == 0
    assert E_def == 1
    E2_bg = P_BG * chi(1) ** 2 + (1 - P_BG) * chi(0) ** 2
    E2_def = P_DEF * chi(1) ** 2 + (1 - P_DEF) * chi(0) ** 2
    assert E2_bg == S0
    assert E2_def == S1


def check_convolution_identity() -> None:
    # Exact algebraic identity: direct cyclic autocorrelation equals IDFT(|DFT|^2).
    # Checked exactly via direct formula equality and numerically via DFT for
    # small deterministic vectors (including chi-valued vectors).
    rng_cases: list[list[Fraction]] = []
    # all binary vectors small
    for L in range(2, 8):
        for bits in product([0, 1], repeat=L):
            rng_cases.append(chi_vec(list(bits)))
    # some structured rational cases
    rng_cases.append([Fraction(1, 3), Fraction(-2, 5), Fraction(7, 2), Fraction(0, 1)])
    rng_cases.append([Fraction(0, 1)] * 7)
    rng_cases.append([Fraction(1, 1)] + [Fraction(0, 1)] * 10)
    # a spread near-periodic-like case
    for L, P in [(17, [0, 3]), (31, [0, 5, 12]), (16, [0, 4])]:
        z = [1 if i in set(P) else 0 for i in range(L)]
        rng_cases.append(chi_vec(z))

    for x in rng_cases:
        L = len(x)
        direct = direct_autocorr(x)
        # identity: sum_d direct[d] = (sum_j x_j)^2
        assert sum(direct, Fraction(0, 1)) == sum(x, Fraction(0, 1)) ** 2
        # DFT route numeric check (exact in real arithmetic up to fp)
        xf = [float(v) for v in x]
        fftc = fft_autocorr_real(xf)
        for d in range(L):
            assert is_close(fftc[d], float(direct[d])), (L, d, fftc[d], direct[d])
        # symmetry: X_{-d} = X_d
        for d in range(L):
            assert direct[d] == direct[(-d) % L]


def check_mean_profile_identity() -> None:
    # Noisy expectation identity (imported fact, finite exhaustive check here):
    # for R=0, independent marks, E[chi_j]=1_{j in P}, E[chi_j^2]=s1 on defects
    # and s0 on background. Therefore E[X_d|R=0]=c_P(d) for d!=0 and
    # E[X_0|R=0]=f*s1+(L-f)*s0.
    # We verify by exhaustive enumeration over mark patterns z in {0,1}^L.
    for L, P in [(5, [0, 2]), (6, [0, 1, 3]), (7, [0, 3])]:
        S = ["a"] * L
        for x in P:
            S[x] = "b"
        cp = c_profile(P, L)
        f = len(P)
        Pset = set(P)
        EX = [Fraction(0, 1) for _ in range(L)]
        total = Fraction(0, 1)
        for z in product([0, 1], repeat=L):
            prob = Fraction(1, 1)
            for j, zj in enumerate(z):
                p1 = P_DEF if j in Pset else P_BG
                prob *= p1 if zj == 1 else (1 - p1)
            Xv = direct_autocorr(chi_vec(list(z)))
            total += prob
            for d in range(L):
                EX[d] += prob * Xv[d]
        assert total == 1
        for d in range(1, L):
            assert EX[d] == Fraction(cp[d], 1), (L, P, d, EX[d], cp[d])
        assert EX[0] == f * S1 + (L - f) * S0


def check_small_defect_profile_sparsity() -> None:
    # Small-defect regime: D_def(S)=f <= tau_*(L).
    # Then number of nonzero lags is <= f*(f-1) <= tau_*(L)*(tau_*(L)-1)
    # and total mass sum_{d!=0} c_P(d) = f*(f-1).
    for L in [16, 17, 31, 64, 101, 256, 401, 1024, 4096]:
        t = tau_star(L)
        assert t >= 1
        # verify tau_* is logarithmic-scale sanity (not linear)
        assert t < L  # for these L
        # generic small-defect bound
        for f in [0, 1, 2, 3, min(t, L // 8)]:
            if f > L:
                continue
            # construct a spread defect set
            P = [(i * (L // max(f, 1))) % L for i in range(f)]
            # make unique if collisions
            P = sorted(set(P))
            # pad if collision reduced count (rare)
            cur = 0
            while len(P) < f:
                if cur not in set(P):
                    P.append(cur)
                cur += 1
            P = sorted(P[:f])
            cp = c_profile(P, L)
            support = [d for d in range(1, L) if cp[d] != 0]
            assert sum(cp[1:]) == f * (f - 1)
            assert len(support) <= f * (f - 1)
            assert len(support) <= L - 1
            if f <= t:
                assert len(support) <= t * (t - 1)


def check_unique_lag_small_defect_certificate() -> None:
    # In the unique-lag two-defect family (a small-defect regime instance),
    # the full profile is an indicator with support {d0,L-d0}.
    for L in [11, 17, 31, 101, 401]:
        t = tau_star(L)
        for d0 in [1, 2, min((L - 1) // 2, 5), (L - 1) // 2]:
            P = [0, d0 % L]
            f = 2
            assert f <= t or L < 5  # two defects are within tau_*(L) for relevant L
            cp = c_profile(P, L)
            support = [d for d in range(1, L) if cp[d] != 0]
            assert sorted(support) == sorted([d0 % L, (-d0) % L])
            assert all(cp[d] == 1 for d in support)


def check_fft_route_boundary() -> None:
    # Cost boundary: direct all-lag is L*(L-1) position-lag evaluations;
    # FFT/convolution route is O(L log2 L) arithmetic operations (standard
    # algorithmic model). We record the explicit counts/comparison.
    for L in [5, 17, 101, 401, 4096, 65536]:
        direct_ops = L * (L - 1)
        fft_ops_model = int(math.ceil(L * max(1.0, math.log2(L))))  # model count
        assert direct_ops == L * L - L
        assert fft_ops_model > 0
        # FFT is asymptotically smaller but not O(L): ratio = log2(L)
        ratio = (math.log2(L) if L > 1 else 1.0)
        assert ratio >= 1.0
        # fail-closed for M2 O(L) budget: fft_ops_model is not <= C*L for
        # constant C independent of L (witnessed by growth of log2(L)).
        if L >= 1024:
            assert fft_ops_model > 8 * L  # concrete witness: exceeds 8L


def check_fail_closed_large_defect() -> None:
    # Outside small-defect regime: f can be Theta(L), support can be Theta(L).
    # This does not make FFT wrong, but removes the sparse-profile shortcut.
    L = 101
    t = tau_star(L)
    # dense-ish defect set: f = floor(L/8) > tau_*(L) for moderate L
    f = L // 8
    assert f > t  # confirms this is outside the named small-defect regime
    P = list(range(f))
    cp = c_profile(P, L)
    support = [d for d in range(1, L) if cp[d] != 0]
    # support is large (all lags 1..f-1 and their complements appear)
    assert len(support) >= 2 * (f - 1) - 1
    # mass
    assert sum(cp[1:]) == f * (f - 1)
    # direct/FFT cost formulas still as before
    assert L * (L - 1) > 8 * L


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    tests = [
        ("constants", check_constants),
        ("convolution_identity", check_convolution_identity),
        ("mean_profile_identity", check_mean_profile_identity),
        ("small_defect_profile_sparsity", check_small_defect_profile_sparsity),
        ("unique_lag_small_defect_certificate", check_unique_lag_small_defect_certificate),
        ("fft_route_boundary", check_fft_route_boundary),
        ("fail_closed_large_defect", check_fail_closed_large_defect),
    ]

    if args.mutate:
        # Flip one assertion in the most load-bearing check.
        # Mutated claim: small-defect support can exceed f*(f-1) bound.
        L, P = 17, [0, 3, 7]
        cp = c_profile(P, L)
        f = len(P)
        support = [d for d in range(1, L) if cp[d] != 0]
        assert len(support) > f * (f - 1)  # intentionally false
        return

    for name, fn in tests:
        fn()
        print(f"ok {name}")
    print(f"ALL OK ({len(tests)} checks)")


if __name__ == "__main__":
    main()
