#!/usr/bin/env python3
"""Exact finite checks for short-read-long-genome-final-506.md (#506).

Standard library only.  Every check is exact integer or Fraction
arithmetic; there is no floating point and no Monte Carlo.

What is checked, for L = 2..399:

  A. the regime arithmetic K = ceil(L sqrt(V^L)), K4, D = 4^L:
     K >= 6L/5, K4 >= 64K, K4^4 >= D K L;
  B. c_L = 2 lambda^2 (28/31)^(2L) > 0, c_L >= 2^-130, and kappa(L) > 0;
  C. every defining inequality of C0(L) (the eight-term maximum of the
     note), at the worst confidence u = 3 where each inequality is
     linear in u: the two guards, the two "s >= A" bounds, the
     "X >= 128 A s" bound, the Bernstein-exponent bound, verifier
     completeness A^2/2 >= (u+1)ln2 + ln(2D), and the 3A^2/26 exponent
     including the union over M <= 5K candidates;
  D. the holdout repair: n2 = n - floor(n/2) = ceil(n/2) >= n/2, and
     C0'(L) = 2 C0(L) >= C0(L); C0* = max_{L<400} C0'(L) is attained at
     L = 399 and C0* < 2^2599 < 2^4096;
  E. the divergence C0(L) >= c L^2 (961/196)^L with
     c = 2^27 3 (384/5) 210000 225/392, so C0(L) -> infinity.

The script proves no analytical statement: A-E are finite computations
for the stated range, and the inequalities they check are the ones the
note's proofs use.
"""

from __future__ import annotations

from fractions import Fraction

CB = Fraction(1, 52500)          # c_B of X5(2)
LAMBDA = Fraction(14, 15)
C_U = 1 << 13                   # guarded ceiling coefficient C_U = 2^13
L_MAX = 399


# ---------------------------------------------------------------------------
# Exact rational helpers
# ---------------------------------------------------------------------------

def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def isqrt_ceil(num: int) -> int:
    """Smallest s >= 0 with s^2 >= num."""
    if num <= 0:
        return 0
    r = 0
    bit = 1 << ((num.bit_length() + 1) // 2)
    while bit:
        if (r + bit) * (r + bit) < num:
            r += bit
        bit >>= 1
    return r + 1 if r * r < num else r


def kth_root_ceil(num: int, k: int) -> int:
    """Smallest s >= 0 with s^k >= num (integer binary search)."""
    if num <= 0:
        return 0
    lo, hi = 0, 1
    while hi ** k < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ln2_bracket(terms: int = 40) -> tuple[Fraction, Fraction]:
    """Rigorous rational bracket for ln 2 = 2 atanh(1/3).

    The partial sum of the positive series is a lower bound; the geometric
    tail z^(2m+1)/((2m+1)(1-z^2)) with z = 1/3 is an upper bound for the
    remaining tail.
    """
    z = Fraction(1, 3)
    partial = Fraction(0)
    for j in range(terms):
        partial += z ** (2 * j + 1) / (2 * j + 1)
    tail = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * partial, 2 * (partial + tail)


LN2_LB, LN2_UB = ln2_bracket()


# ---------------------------------------------------------------------------
# The constants of the note
# ---------------------------------------------------------------------------

def K_of(L: int) -> int:
    # K = ceil(L sqrt(V^L)), V = 3307/3136: smallest k with
    # k^2 * 3136^L >= L^2 * 3307^L.
    target = L * L * pow(3307, L)
    den = pow(3136, L)
    k = isqrt_ceil(target // den)
    while k * k * den < target:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= target:
        k -= 1
    return k


def K4_of(L: int, K: int) -> int:
    D = 4 ** L
    return max(64 * K, kth_root_ceil(D * K * L, 4))


def c_L(L: int) -> Fraction:
    return Fraction(2 * LAMBDA * LAMBDA * 28 ** (2 * L), 31 ** (2 * L))


def kappa(L: int, K: int) -> Fraction:
    return c_L(L) * min(
        CB / (4 * L),
        CB * L ** 3 / (64 * K ** 4),
        Fraction(1, 10 ** 8 * L * (L + 2 * K) ** 2),
    )


def C0_terms(L: int, K: int, K4: int, kap: Fraction) -> list[int]:
    D = 4 ** L
    return [
        ceil_frac(Fraction(C_U * 4, 3 * CB)),                  # U >= h
        36,                                                    # training guard
        16384,                                                 # m >= 4096 s
        23334,                                                 # D <= n/4
        ceil_frac(Fraction(C_U * 3 * K4 * 60 ** L, CB * L ** 3)),
        ceil_frac(Fraction(C_U * 3 * K4 * 60 ** L, L) * 10 ** 8),
        ceil_frac(Fraction((1 << 27) * 3 * K4 * D, 1) / kap),
        ceil_frac(Fraction(52 * D, 3 * kap) * (K + Fraction(3, 2))),
    ]


def C0_of(L: int, K: int, K4: int, kap: Fraction) -> int:
    return max(C0_terms(L, K, K4, kap))


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_constants() -> list[str]:
    out: list[str] = []
    max_C0 = 0
    max_C0_L = 0
    max_K4 = 0
    max_K4_L = 0
    min_cL = Fraction(1)
    min_kap = Fraction(1)

    for L in range(2, L_MAX + 1):
        K = K_of(L)
        K4 = K4_of(L, K)
        D = 4 ** L
        assert 5 * K >= 6 * L, (L, "K >= 6L/5")
        assert K4 >= 64 * K, (L, "K4 >= 64K")
        assert K4 ** 4 >= D * K * L, (L, "K4^4 >= D K L")

        cl = c_L(L)
        assert cl > 0
        assert cl * 2 ** 130 >= 1, (L, "c_L >= 2^-130")
        kap = kappa(L, K)
        assert kap > 0, (L, "kappa > 0")

        C0 = C0_of(L, K, K4, kap)

        # Guards (Lemma 6.1): D <= n/4 and U >= h.
        assert C0 * CB * 3 * K >= 4, (L, "D <= n/4")
        assert C0 * CB >= Fraction(C_U * 4, 3), (L, "U >= h")

        # s >= A at B > L and at B = L.
        assert C0 * CB * L ** 3 >= C_U * 3 * K4 * 60 ** L, (L, "s >= A, B>L")
        assert C0 * Fraction(1, 10 ** 8) * L >= C_U * 3 * K4 * 60 ** L, (
            L, "s >= A, B=L")

        # X >= 2(As + A^2) route: n K0 >= 2^14 A^2 D.
        assert C0 * kap >= (1 << 27) * 3 * K4 * D, (L, "X >= 128 A s")

        # Bernstein exponent: C0 kappa 3/(52 D) >= K + 3/2.
        assert C0 * kap * 3 >= 52 * D * (K + Fraction(3, 2)), (
            L, "Bernstein exponent")

        # Verifier completeness at u = 3:
        # A^2/2 = 2^12 (3 + K4 + L + 1) >= (5 + 2L) ln 2.
        assert 2 ** 12 * (3 + K4 + L + 1) >= (5 + 2 * L) * LN2_UB, (
            L, "verifier completeness")

        # 3A^2/26 exponent at u = 3:
        #   3A^2/26 >= (K + 3/2) 3 ln 2, and
        #   (K + 3/2) 3 ln 2 >= 7 ln 2 + ln M with M <= 5K.
        # ln M <= bit_length(5K) ln 2, and a lower bracket LN2_LB is used
        # on the left.
        lhs = Fraction(3 * 2 ** 13 * (3 + K4 + L + 1), 26)
        assert lhs >= Fraction(3) * (K + Fraction(3, 2)) * LN2_UB, (
            L, "3A^2/26 vs (K+3/2)u ln2")
        assert Fraction(3) * (K + Fraction(3, 2)) * LN2_LB >= (
            Fraction(7) * LN2_UB + (5 * K).bit_length() * LN2_UB), (
            L, "union bound over M <= 5K")

        if C0 > max_C0:
            max_C0, max_C0_L = C0, L
        if K4 > max_K4:
            max_K4, max_K4_L = K4, L
        min_cL = min(min_cL, cl)
        min_kap = min(min_kap, kap)

    out.append(
        "A-C: L=2..%d passed; max C0 at L=%d (bit length %d); "
        "max K4 at L=%d (bit length %d); min c_L >= 2^-130 and "
        "min kappa > 0 (both exact Fractions)"
        % (L_MAX, max_C0_L, max_C0.bit_length(), max_K4_L,
           max_K4.bit_length())
    )
    return out


def check_holdout_and_C0_star() -> list[str]:
    # n2 = n - floor(n/2) = ceil(n/2) >= n/2, exactly.
    for n in range(1, 10001):
        n2 = n - n // 2
        assert 2 * n2 >= n, (n, "holdout >= n/2")

    Cs = []
    for L in range(2, L_MAX + 1):
        K = K_of(L)
        K4 = K4_of(L, K)
        kap = kappa(L, K)
        Cs.append((L, C0_of(L, K, K4, kap)))

    C0_star = max(2 * C0 for _, C0 in Cs)
    star_L = max(Cs, key=lambda t: 2 * t[1])[0]
    assert C0_star == 2 * max(C0 for _, C0 in Cs)
    assert star_L == L_MAX, (star_L, "C0* attained at L=399")
    # The doubling is exactly consumed by the holdout half: at the promise
    # n = C0'(L) N*, the holdout has n2 = ceil(n/2) >= C0(L) N* reads.
    for L, C0 in Cs:
        n = 2 * C0
        n2 = n - n // 2
        assert n2 >= C0, (L, "holdout consumes the doubling")
    assert C0_star < 2 ** 2599, "C0* < 2^2599"
    assert 2 ** 2599 <= 2 ** 4096, "2^2599 <= 2^4096"
    # The short-read branch's absolute constants dominate the R4 constant.
    for _, C0 in Cs:
        assert 2 * C0 <= 2 ** 4096

    return [
        "D: holdout n2 = ceil(n/2) >= n/2 for n <= 10000; "
        "C0* = max_{L<400} 2 C0(L) attained at L=%d, "
        "bit length %d, and C0* < 2^2599 < 2^4096"
        % (star_L, C0_star.bit_length())
    ]


def check_divergence() -> list[str]:
    const = Fraction((1 << 27) * 3 * 384 * 210000 * 225, 5 * 392)
    prev = Fraction(0)
    for L in range(2, L_MAX + 1):
        K = K_of(L)
        K4 = K4_of(L, K)
        kap = kappa(L, K)
        C0 = C0_of(L, K, K4, kap)
        # K4 >= 64 K >= 64 (6L/5), kappa <= c_L c_B/(4L), D = 4^L.
        lb = const * L * L * Fraction(961, 196) ** L
        assert C0 >= lb, (L, "C0 >= c L^2 (961/196)^L")
        assert lb > prev, (L, "lower bound increasing")
        prev = lb
    return [
        "E: C0(L) >= %s * L^2 * (961/196)^L for L=2..%d, strictly "
        "increasing; hence C0(L) -> infinity" % (const, L_MAX)
    ]


def main() -> int:
    lines: list[str] = []
    lines += check_constants()
    lines += check_holdout_and_C0_star()
    lines += check_divergence()
    for line in lines:
        print(line)
    print("short-read-long-genome final checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
