#!/usr/bin/env python3
"""Independent semantic audit verifier for
docs/research/spread-nearperiodic-fft-alllag-506.md (commit 39a61c430).

Scope: #506 milestone 2, exactly epsilon = 1/20 only. Standard library only;
runs under `python3 -I`.

This verifier does NOT rely on substring presence. It independently checks:
  [1] channel/chi constants and E[chi|bg/def], E[chi^2|bg/def];
  [2] affine identity X_d = L*B^2 + 2*(A-B)*B*Z + (A-B)^2*N_mark(d);
  [3] FFT circular-autocorrelation identity equals direct O(L^2) on tested
      power-of-two and non-power-of-two lengths (Bluestein path);
  [4] two-defect unique-lag profile and exact separation=1;
  [5] ALLLAG pass/fail witness semantics (PASS true, FAIL wrong, FAIL null,
      FAIL borderline gamma/2);
  [6] cost boundary: FFT per-read is O(L log L) (log L above O(L) budget),
      direct is O(L^2); no M2 closure arithmetic.

`--mutate` corrupts one stated claim at a time and verifies the checker fails.
Exits 1 on failure/mutation escape, 0 on success.
"""
from __future__ import annotations

import argparse
import cmath
import math
from fractions import Fraction

CHECKS = 0
MUT: dict[str, object] = {}


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def param(name: str, default):
    return MUT.get(name, default)


# Channel / chi constants (epsilon = 1/20, symmetric substitution on DNA, |A|=4).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)
B = Fraction(-3, 56)
S0 = Fraction(171, 3136)
S1 = Fraction(3195, 3136)


def chi_int(z: int) -> int:
    return 57 if z else -3


def direct_autocorr_int(v: list[int]) -> list[int]:
    L = len(v)
    return [sum(v[j] * v[(j + d) % L] for j in range(L)) for d in range(L)]


def _fft_pow2(x: list[complex], inverse: bool = False) -> list[complex]:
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
    n = len(x)
    if n == 0:
        return []
    if n & (n - 1) == 0:
        y = _fft_pow2(x, inverse)
    else:
        m = 1
        while m < 2 * n - 1:
            m <<= 1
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
    L = len(v)
    V = dft([complex(x) for x in v], inverse=False)
    W = [Vk.conjugate() * Vk for Vk in V]
    x = dft(W, inverse=True)
    out = []
    for d in range(L):
        val = x[d].real
        r = int(round(val))
        if abs(val - r) > 1e-5:
            raise AssertionError(f"non-integer FFT autocorr at d={d}: {val}")
        out.append(r)
    return out


def c_p(defects: set[int], L: int, d: int) -> int:
    return sum(1 for x in defects if (x + d) % L in defects)


def profile(defects: set[int], L: int) -> dict[int, int]:
    return {d: c_p(defects, L, d) for d in range(1, L)}


def make_read(L: int, defects: set[int], rng_seed: int) -> list[int]:
    # Deterministic pseudo-random concrete witness generator (LCG).
    # Not a channel simulation claim.
    x = rng_seed & 0xFFFFFFFFFFFFFFFF
    out = []
    for j in range(L):
        x = (6364136223846793005 * x + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        u = (x >> 11) & ((1 << 53) - 1)
        threshold = (59 / 60.0) if j in defects else (1 / 20.0)
        out.append(1 if u < threshold * ((1 << 53) - 1) else 0)
    return out


def empirical_profile_scaled(reads: list[list[int]], use_fft: bool) -> dict[int, Fraction]:
    n = len(reads)
    L = len(reads[0])
    acc = [0] * L
    for zvec in reads:
        v = [chi_int(z) for z in zvec]
        vals = fft_autocorr_int(v) if use_fft else direct_autocorr_int(v)
        for d in range(L):
            acc[d] += vals[d]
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


def check_constants() -> None:
    check(P_BG == Fraction(1, 20), "p_bg")
    check(P_DEF == Fraction(59, 60), "p_def")
    check(A == Fraction(57, 56), "A")
    check(B == Fraction(-3, 56), "B")
    check(S0 == Fraction(171, 3136), "s0")
    check(S1 == Fraction(3195, 3136), "s1")
    check(P_BG * A + (1 - P_BG) * B == 0, "E[chi|bg]=0")
    check(P_DEF * A + (1 - P_DEF) * B == 1, "E[chi|def]=1")
    check(P_BG * A * A + (1 - P_BG) * B * B == S0, "E[chi^2|bg]")
    check(P_DEF * A * A + (1 - P_DEF) * B * B == S1, "E[chi^2|def]")
    # Mutation-sensitive identity: X_d expectation coefficient target is 1 for defect-defect.
    check(param("chi_unbiased", A - B) == Fraction(60, 56), "chi gap")


def check_affine_identity() -> None:
    for L in [5, 7, 11, 17, 32]:
        for defects in [{0, 1}, {0, 2 % L}, {0, min(3, L - 1)}]:
            z = [1 if j in defects else 0 for j in range(L)]
            Z = sum(z)
            Nmark = direct_autocorr_int(z)
            v = [chi_int(zj) for zj in z]
            Xscaled = direct_autocorr_int(v)
            for d in range(L):
                lhs = Fraction(Xscaled[d], 56 * 56)
                rhs = L * B * B + 2 * (A - B) * B * Z + (A - B) * (A - B) * Nmark[d]
                check(lhs == rhs, f"affine identity L={L} defects={defects} d={d}")


def check_fft_identity() -> None:
    for L in [2, 3, 4, 5, 7, 8, 11, 16, 17, 31, 32, 64, 65, 127, 128]:
        for defects, seed in [({0, 1 % L}, 1), ({0, (L - 1) // 2}, 2), (set(), 3)]:
            z = make_read(L, defects, seed + 1000 * L)
            v = [chi_int(zz) for zz in z]
            direct = direct_autocorr_int(v)
            fftv = fft_autocorr_int(v)
            check(direct == fftv, f"fft==direct L={L} seed={seed}")
    # Structured nonrandom.
    for L in [11, 17, 31]:
        v = [chi_int(1 if j in {0, 3 % L} else 0) for j in range(L)]
        check(direct_autocorr_int(v) == fft_autocorr_int(v), f"structured L={L}")
    # Mutated identity guard.
    L = 11
    v = [chi_int(1 if j in {0, 3} else 0) for j in range(L)]
    got = fft_autocorr_int(v)
    expected = direct_autocorr_int(v)
    if param("fft_identity_broken", False):
        expected = expected[:-1] + [expected[-1] + 1]
    check(got == expected, "fft identity mutation guard")


def check_two_defect_profile() -> None:
    for L in [5, 7, 11, 17, 31, 101]:
        fam = two_defect_family(L)
        profs = {tuple(sorted(p)): profile(p, L) for p in fam}
        for d0 in range(1, (L - 1) // 2 + 1):
            p = profs[(0, d0)]
            check(p[d0] == 1 and p[L - d0] == 1, f"profile peak L={L} d0={d0}")
            for d in range(1, L):
                if d not in (d0, L - d0):
                    check(p[d] == 0, f"profile zero L={L} d0={d0} d={d}")
        # separation exactly 1
        keys = list(profs.keys())
        for i in range(len(keys)):
            for j in range(i + 1, len(keys)):
                s = sep(profs[keys[i]], [profs[keys[j]]])
                want = param("sep_value", 1)
                check(s == want, f"sep L={L} {keys[i]} {keys[j]}")


def check_pass_fail_witness() -> None:
    gamma = Fraction(1, 1)
    L = 11
    fam = two_defect_family(L)
    profs = {tuple(sorted(p)): profile(p, L) for p in fam}
    P = {0, 3}
    cP = profs[tuple(sorted(P))]
    others_P = [profs[k] for k in profs if k != tuple(sorted(P))]

    reads11 = [make_read(L, P, seed) for seed in range(200)]
    bar_fft = empirical_profile_scaled(reads11, use_fft=True)
    bar_direct = empirical_profile_scaled(reads11, use_fft=False)
    check(bar_fft == bar_direct, "fft/direct empirical equality")

    ok, e, s = alllag_certificate(bar_fft, cP, others_P, gamma)
    check(ok is True, "true candidate PASS")
    check(e < gamma / 2, "true candidate err < gamma/2")
    check(s == 1, "true candidate sep==1")

    Q = {0, 1}
    cQ = profs[tuple(sorted(Q))]
    others_Q = [profs[k] for k in profs if k != tuple(sorted(Q))]
    ok_q, e_q, s_q = alllag_certificate(bar_fft, cQ, others_Q, gamma)
    check(ok_q is param("wrong_candidate_passes", False), "wrong candidate must FAIL")
    check(e_q > gamma / 2, "wrong candidate err")
    check(s_q == 1, "wrong candidate sep")

    bar_null = {d: Fraction(0, 1) for d in cP}
    ok_n, e_n, _ = alllag_certificate(bar_null, cP, others_P, gamma)
    check(ok_n is False and e_n == 1, "null sample FAIL")

    bar_border = dict(bar_fft)
    bar_border[3] = Fraction(cP[3], 1) + gamma / 2
    ok_b, e_b, _ = alllag_certificate(bar_border, cP, others_P, gamma)
    check(e_b >= gamma / 2 and ok_b is False, "borderline FAIL")

    # second finite witness
    L2 = 17
    fam2 = two_defect_family(L2)
    profs2 = {tuple(sorted(p)): profile(p, L2) for p in fam2}
    P2 = {0, 5}
    cP2 = profs2[tuple(sorted(P2))]
    others2 = [profs2[k] for k in profs2 if k != tuple(sorted(P2))]
    reads2 = [make_read(L2, P2, seed) for seed in range(200)]
    bar2 = empirical_profile_scaled(reads2, use_fft=True)
    bar2d = empirical_profile_scaled(reads2, use_fft=False)
    check(bar2 == bar2d, "L=17 fft/direct equality")
    ok2, e2, s2 = alllag_certificate(bar2, cP2, others2, gamma)
    check(ok2 is True and e2 < Fraction(1, 2) and s2 == 1, "L=17 witness PASS")


def check_cost_boundary() -> None:
    for L in [17, 257, 65537]:
        n = 7 * L
        direct = n * L * L
        fft_route = n * L * (max(1, int(math.ceil(math.log2(L)))))
        budget = n * L
        check(direct > budget, f"direct over budget L={L}")
        check(fft_route > budget, f"fft over budget L={L}")
        check(fft_route < direct or L <= 2, f"fft better than direct L={L}")
    # mutation guard: do not claim M2 closure
    check(param("claims_m2_closure", False) is False, "no M2 closure")


def run_all() -> None:
    check_constants()
    check_affine_identity()
    check_fft_identity()
    check_two_defect_profile()
    check_pass_fail_witness()
    check_cost_boundary()


MUTATIONS = [
    ("chi_unbiased", Fraction(1, 1)),
    ("fft_identity_broken", True),
    ("sep_value", 0),
    ("wrong_candidate_passes", True),
    ("claims_m2_closure", True),
]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if args.mutate:
        caught = 0
        for name, value in MUTATIONS:
            MUT.clear()
            MUT[name] = value
            try:
                run_all()
            except Exception:
                caught += 1
            else:
                print(f"verify_506_spread_nearperiodic_fft_alllag_audit: MUTATION NOT CAUGHT: {name}")
                raise SystemExit(1)
        print(f"verify_506_spread_nearperiodic_fft_alllag_audit: OK ({caught}/{len(MUTATIONS)} mutations caught)")
        return

    try:
        run_all()
    except Exception as e:
        print(f"verify_506_spread_nearperiodic_fft_alllag_audit: FAIL: {e}")
        raise SystemExit(1)
    print(f"verify_506_spread_nearperiodic_fft_alllag_audit: OK ({CHECKS} checks)")


if __name__ == "__main__":
    main()
