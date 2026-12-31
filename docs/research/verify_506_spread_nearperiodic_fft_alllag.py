#!/usr/bin/env python3
"""Finite/exact checks for spread-nearperiodic-fft-alllag-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.

This verifier checks the O(L log L) FFT/convolution computation route for the
all-lag chi autocorrelation X_d and the ALLLAG pass/fail witness on the
two-defect unique-lag family. It does NOT claim M2 closure: the FFT route is
O(L log L) per read (log L over the O(L) budget) and finite-sample statistical
attainment is not proved here.
"""
from __future__ import annotations

import argparse
import cmath
import math
from fractions import Fraction

# Channel / chi constants (epsilon = 1/20, symmetric substitution on DNA, |A|=4).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)        # chi when marked
B = Fraction(-3, 56)        # chi when unmarked
S0 = Fraction(171, 3136)    # E[chi^2 | bg]
S1 = Fraction(3195, 3136)   # E[chi^2 | def]


def chi_int(z: int) -> int:
    """Scaled chi: 56*chi(z) is integer."""
    return 57 if z else -3


def chi_frac(z: int) -> Fraction:
    return A if z else B


def direct_autocorr_int(v: list[int]) -> list[int]:
    """Exact circular autocorrelation N_v(d)=sum_j v_j*v_{j+d}, O(L^2)."""
    L = len(v)
    out = [0] * L
    for d in range(L):
        s = 0
        for j in range(L):
            s += v[j] * v[(j + d) % L]
        out[d] = s
    return out


def _fft_pow2(x: list[complex], inverse: bool = False) -> list[complex]:
    """Cooley-Tukey FFT for power-of-two length. Forward: unscaled DFT."""
    n = len(x)
    if n == 1:
        return [x[0]]
    assert n & (n - 1) == 0
    even = _fft_pow2(x[0::2], inverse)
    odd = _fft_pow2(x[1::2], inverse)
    ang = 2 * math.pi / n * (1 if inverse else -1)
    out = [0j] * n
    for k in range(n // 2):
        t = cmath.exp(1j * ang * k) * odd[k]
        out[k] = even[k] + t
        out[k + n // 2] = even[k] - t
    return out


def dft(x: list[complex], inverse: bool = False) -> list[complex]:
    """DFT/IDFT for arbitrary length via Bluestein when needed, O(L log L)."""
    n = len(x)
    if n == 0:
        return []
    if n & (n - 1) == 0:
        y = _fft_pow2(x, inverse)
    else:
        m = 1
        while m < 2 * n - 1:
            m <<= 1
        # chirp[k] = exp(-pi*i*k^2/n) for forward, exp(+pi*i*k^2/n) for inverse
        ang = math.pi / n * (1 if inverse else -1)
        chirp = [cmath.exp(1j * ang * ((k * k) % (2 * n))) for k in range(n)]
        a = [0j] * m
        b = [0j] * m
        for k in range(n):
            a[k] = x[k] * chirp[k]
            b[k] = chirp[k].conjugate()
        for k in range(1, n):
            b[m - k] = chirp[k].conjugate()
        fa = _fft_pow2(a, False)
        fb = _fft_pow2(b, False)
        fc = [fa[i] * fb[i] for i in range(m)]
        cconv = _fft_pow2(fc, True)
        cconv = [v / m for v in cconv]
        y = [chirp[k] * cconv[k] for k in range(n)]
    if inverse:
        return [v / n for v in y]
    return y


def fft_autocorr_int(v: list[int]) -> list[int]:
    """Circular autocorrelation via FFT, O(L log L), rounded to exact integers."""
    L = len(v)
    V = dft([complex(x) for x in v], inverse=False)
    W = [Vk.conjugate() * Vk for Vk in V]  # |V_k|^2
    x = dft(W, inverse=True)
    out = []
    for d in range(L):
        val = x[d].real
        r = int(round(val))
        if abs(val - r) > 1e-5:
            raise AssertionError(f"non-integer FFT autocorr at d={d}: {val}")
        out.append(r)
    return out


def x_d_direct_scaled(zvec: list[int], d: int) -> int:
    """(56^2) * X_d as exact integer."""
    L = len(zvec)
    v = [chi_int(z) for z in zvec]
    return sum(v[j] * v[(j + d) % L] for j in range(L))


def all_x_scaled_direct(zvec: list[int]) -> list[int]:
    L = len(zvec)
    v = [chi_int(z) for z in zvec]
    return direct_autocorr_int(v)


def all_x_scaled_fft(zvec: list[int]) -> list[int]:
    L = len(zvec)
    v = [chi_int(z) for z in zvec]
    return fft_autocorr_int(v)


def c_p(defects: set[int], L: int, d: int) -> int:
    return sum(1 for x in defects if (x + d) % L in defects)


def profile(defects: set[int], L: int) -> dict[int, int]:
    return {d: c_p(defects, L, d) for d in range(1, L)}


def empirical_profile_scaled(reads: list[list[int]], use_fft: bool) -> dict[int, Fraction]:
    """barX_d over reads, as Fraction (unscaled)."""
    n = len(reads)
    L = len(reads[0])
    acc = [0] * L
    for zvec in reads:
        vals = all_x_scaled_fft(zvec) if use_fft else all_x_scaled_direct(zvec)
        for d in range(L):
            acc[d] += vals[d]
    # X_d = scaled / 56^2
    return {d: Fraction(acc[d], n * 56 * 56) for d in range(1, L)}


def err(bar: dict[int, Fraction], prof: dict[int, int]) -> Fraction:
    return max(abs(bar[d] - Fraction(prof[d], 1)) for d in prof)


def sep(prof_p: dict[int, int], other_profiles: list[dict[int, int]]) -> int:
    best = None
    for q in other_profiles:
        m = max(abs(prof_p[d] - q[d]) for d in prof_p)
        best = m if best is None else min(best, m)
    assert best is not None
    return best


def alllag_certificate(bar: dict[int, Fraction], cand: dict[int, int],
                       other_profiles: list[dict[int, int]], gamma: Fraction) -> tuple[bool, Fraction, int]:
    e = err(bar, cand)
    s = sep(cand, other_profiles)
    return (e < gamma / 2 and Fraction(s, 1) >= gamma), e, s


def two_defect_family(L: int) -> list[set[int]]:
    assert L % 2 == 1 and L >= 5
    return [{0, d0} for d0 in range(1, (L - 1) // 2 + 1)]


def make_read(L: int, defects: set[int], rng_seed: int) -> list[int]:
    # Deterministic pseudo-random read (LCG) so verifier is stdlib-only and stable.
    # Not a channel simulation claim; used only to produce a concrete finite witness.
    x = rng_seed & 0xFFFFFFFFFFFFFFFF
    out = []
    for j in range(L):
        x = (6364136223846793005 * x + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        u = (x >> 11) & ((1 << 53) - 1)
        # threshold in [0,1)
        # bg: P(mark)=1/20, def: P(mark)=59/60
        if j in defects:
            mark = u < (59 / 60.0) * ((1 << 53) - 1)
        else:
            mark = u < (1 / 20.0) * ((1 << 53) - 1)
        out.append(1 if mark else 0)
    return out


def check_constants() -> None:
    assert P_BG == Fraction(3, 60)
    assert P_DEF == Fraction(59, 60)
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1


def check_fft_matches_direct() -> None:
    # Exact integer identity: FFT circular autocorrelation equals direct for all tested L.
    for L in [2, 3, 4, 5, 7, 8, 11, 16, 17, 31, 32, 64, 65, 127, 128]:
        for defects, seed in [({0, 1 % L}, 1), ({0, (L - 1) // 2}, 2), (set(), 3)]:
            z = make_read(L, defects, seed + 1000 * L)
            direct = all_x_scaled_direct(z)
            fftv = all_x_scaled_fft(z)
            assert direct == fftv, (L, defects, seed)
    # A structured nonrandom check
    for L in [11, 17, 31]:
        v = [chi_int(1 if j in {0, 3 % L} else 0) for j in range(L)]
        assert direct_autocorr_int(v) == fft_autocorr_int(v)


def check_affine_identity() -> None:
    # Lemma: X_d = L*B^2 + 2*(A-B)*B*Z + (A-B)^2 * N(d), with N(d)=sum z_j z_{j+d}.
    for L in [5, 7, 11, 17, 32]:
        for defects in [{0, 1}, {0, 2 % L}, {0, min(3, L - 1)}]:
            z = [1 if j in defects else 0 for j in range(L)]
            Z = sum(z)
            N = direct_autocorr_int(z)
            v = [chi_int(zj) for zj in z]
            Xscaled = direct_autocorr_int(v)
            for d in range(L):
                lhs = Fraction(Xscaled[d], 56 * 56)
                rhs = L * B * B + 2 * (A - B) * B * Z + (A - B) * (A - B) * N[d]
                assert lhs == rhs, (L, defects, d, lhs, rhs)


def check_pass_fail_witness_fft() -> None:
    # Explicit finite pass/fail witness on two-defect unique-lag family.
    gamma = Fraction(1, 1)
    L = 11
    fam = two_defect_family(L)
    profs = {tuple(sorted(p)): profile(p, L) for p in fam}
    P = {0, 3}
    cP = profs[tuple(sorted(P))]
    others_P = [profs[k] for k in profs if k != tuple(sorted(P))]

    # PASS witness: empirical mean from concrete deterministic reads, computed
    # by the O(L log L) FFT autocorrelation route and matched by direct route.
    reads11 = [make_read(L, P, seed) for seed in range(200)]
    bar_fft = empirical_profile_scaled(reads11, use_fft=True)
    bar_direct = empirical_profile_scaled(reads11, use_fft=False)
    assert bar_fft == bar_direct
    ok, e, s = alllag_certificate(bar_fft, cP, others_P, gamma)
    assert ok is True
    assert e < gamma / 2
    assert s == 1

    # FAIL witness: wrong candidate evaluated against the same empirical profile.
    Q = {0, 1}
    cQ = profs[tuple(sorted(Q))]
    others_Q = [profs[k] for k in profs if k != tuple(sorted(Q))]
    ok_q, e_q, s_q = alllag_certificate(bar_fft, cQ, others_Q, gamma)
    assert ok_q is False
    assert e_q > gamma / 2
    assert s_q == 1

    # FAIL witness: null-like sample (all-zero empirical profile).
    bar_null = {d: Fraction(0, 1) for d in cP}
    ok_n, e_n, s_n = alllag_certificate(bar_null, cP, others_P, gamma)
    assert ok_n is False
    assert e_n == 1

    # Borderline FAIL: error exactly gamma/2.
    bar_border = dict(bar_fft)
    # force one coordinate to be exactly gamma/2 away from truth
    bar_border[3] = Fraction(cP[3], 1) + gamma / 2
    ok_b, e_b, _ = alllag_certificate(bar_border, cP, others_P, gamma)
    assert e_b >= Fraction(1, 2)
    assert ok_b is False

    # A noisier concrete finite sample (deterministic LCG) still gives a witness.
    # This is only a finite witness, not a concentration proof.
    L2 = 17
    fam2 = two_defect_family(L2)
    profs2 = {tuple(sorted(p)): profile(p, L2) for p in fam2}
    P2 = {0, 5}
    cP2 = profs2[tuple(sorted(P2))]
    others2 = [profs2[k] for k in profs2 if k != tuple(sorted(P2))]
    reads = [make_read(L2, P2, seed) for seed in range(200)]
    bar2 = empirical_profile_scaled(reads, use_fft=True)
    bar2d = empirical_profile_scaled(reads, use_fft=False)
    assert bar2 == bar2d
    ok2, e2, s2 = alllag_certificate(bar2, cP2, others2, gamma)
    # The deterministic sample should pass comfortably for this family/witness.
    assert s2 == 1
    assert ok2 is True
    assert e2 < Fraction(1, 2)


def check_cost_boundary() -> None:
    # Exact arithmetic for the cost boundary (no M2 closure).
    for L in [17, 257, 65537]:
        n = 7 * L
        direct = n * L * L          # O(n L^2)
        fft_route = n * L * (max(1, int(math.ceil(math.log2(L)))))  # O(n L log L)
        budget = n * L              # O(nL)
        assert direct > budget
        assert fft_route > budget  # log L factor remains
        assert fft_route < direct or L <= 2


def run_all(mutated: bool = False) -> None:
    check_constants()
    check_fft_matches_direct()
    check_affine_identity()
    check_pass_fail_witness_fft()
    check_cost_boundary()
    if mutated:
        # Flip the key witness: claim wrong candidate passes.
        L = 11
        gamma = Fraction(1, 1)
        fam = two_defect_family(L)
        profs = {tuple(sorted(p)): profile(p, L) for p in fam}
        P = {0, 3}
        cP = profs[tuple(sorted(P))]
        bar_fft = {d: Fraction(cP[d], 1) for d in cP}
        Q = {0, 1}
        cQ = profs[tuple(sorted(Q))]
        others_Q = [profs[k] for k in profs if k != tuple(sorted(Q))]
        ok_q, _, _ = alllag_certificate(bar_fft, cQ, others_Q, gamma)
        assert ok_q is True  # intentionally false


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        run_all(mutated=args.mutate)
    except Exception as e:
        print(f"verify_506_spread_nearperiodic_fft_alllag: FAIL: {e}")
        raise SystemExit(1)
    print("verify_506_spread_nearperiodic_fft_alllag: OK")


if __name__ == "__main__":
    main()
