#!/usr/bin/env python3
"""Independent exact checks for the audit of short-read-long-genome-final-506.md (#506).

Standard library only.  Exact integers and Fractions, plus a rigorous
rational bracket for ln 2.  No floating point, no Monte Carlo, and no
import of the audited verifier or of any shipped verifier.

What is checked (L = 2..399 unless stated):

  A. regime arithmetic from the definitions: K = ceil(L sqrt(V^L)) by the
     exact integer comparison (K-1)^2 3136^L < L^2 3307^L <= K^2 3136^L,
     K >= 6L/5, K4 = max(64K, ceil((D K L)^(1/4))) with K4 >= 64K and
     K4^4 >= D K L, D = 4^L;
  B. c_L = 2 lambda^2 (28/31)^(2L) > 0, c_L >= 2^-130, kappa > 0;
  C. every defining inequality of C0(L) at u = 3, independently coded:
     the two guards, the two s >= A bounds, the 2^27 / X >= 128 A s bound,
     the 52/3 Bernstein-exponent bound, verifier completeness, and the
     3A^2/26 exponent with the union bound over M <= 5K;
  D. the holdout arithmetic: n2 = n - floor(n/2) = ceil(n/2) >= n/2,
     C0'(L) = 2 C0(L) >= C0(L), and at n = C0'(L) the holdout has at least
     C0(L) reads; the union-bound arithmetic 2^-7+2^-1+2^-3 <= 1;
  E. the uniform constant: C0* = max_{L<400} 2 C0(L) is attained at L=399,
     C0(399) has 2598 bits, C0* has 2599 bits, 2^2598 <= C0* < 2^2599,
     and 2^2599 < 2^4096;
  F. the combined short-read arithmetic: C0* <= 2^4096, the short-read
     completeness constant 2^4096 max(52500, 10^8 400^2) <= 2^4140, and
     2^4096 is the dominating soundness constant;
  G. the divergence C0(L) >= c L^2 (961/196)^L with the exact
     c = 26091926323200000/7, strictly increasing, and 4/V^2 > 3 for the
     work-constant divergence;
  H. the L-only work factors K4, D, 5K and D^2 L have finite maxima on
     L < 400, all at L = 399.

The script proves no analytical statement.  In particular Lemma 2.1
(conditional independence of the holdout block) and the promise implications
are proofs in the notes; D only checks their arithmetic consequences.
"""

from __future__ import annotations

from fractions import Fraction

CHECKS = 0


def ok(condition: bool, label: str) -> None:
    global CHECKS
    assert condition, label
    CHECKS += 1


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------

def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def sqrt_ceil(num: int) -> int:
    """Smallest s >= 0 with s^2 >= num (exact integer Newton)."""
    if num <= 0:
        return 0
    r = 0
    bit = 1 << ((num.bit_length() + 1) // 2)
    while bit:
        if (r + bit) * (r + bit) < num:
            r += bit
        bit >>= 1
    return r + 1 if r * r < num else r


def fourth_root_ceil(num: int) -> int:
    """Smallest s >= 0 with s^4 >= num (integer binary search)."""
    if num <= 0:
        return 0
    lo, hi = 0, 1
    while hi ** 4 < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ln2_bracket(terms: int = 60) -> tuple[Fraction, Fraction]:
    """Rigorous rational bracket for ln 2 = 2 atanh(1/3)."""
    z = Fraction(1, 3)
    partial = Fraction(0)
    for j in range(terms):
        partial += z ** (2 * j + 1) / (2 * j + 1)
    tail = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * partial, 2 * (partial + tail)


LN2_LB, LN2_UB = ln2_bracket()

V = Fraction(3307, 3136)
LAMBDA = Fraction(14, 15)
CB = Fraction(1, 52500)
CU = 1 << 13
L_MAX = 399


# ---------------------------------------------------------------------------
# The note's constants, recomputed from their definitions
# ---------------------------------------------------------------------------

def K_of(L: int) -> int:
    target = L * L * pow(3307, L)
    den = pow(3136, L)
    k = sqrt_ceil(target // den)
    while k * k * den < target:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= target:
        k -= 1
    return k


def K4_of(L: int, K: int) -> int:
    return max(64 * K, fourth_root_ceil(4 ** L * K * L))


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
        ceil_frac(Fraction(CU * 4, 3 * CB)),
        36,
        16384,
        23334,
        ceil_frac(Fraction(CU * 3 * K4 * 60 ** L, CB * L ** 3)),
        ceil_frac(Fraction(CU * 3 * K4 * 60 ** L, L) * 10 ** 8),
        ceil_frac(Fraction((1 << 27) * 3 * K4 * D, 1) / kap),
        ceil_frac(Fraction(52 * D, 3 * kap) * (K + Fraction(3, 2))),
    ]


def C0_of(L: int, K: int, K4: int, kap: Fraction) -> int:
    return max(C0_terms(L, K, K4, kap))


def table() -> list[tuple[int, int, int, Fraction, int]]:
    rows = []
    for L in range(2, L_MAX + 1):
        K = K_of(L)
        K4 = K4_of(L, K)
        rows.append((L, K, K4, kappa(L, K), C0_of(L, K, K4, kappa(L, K))))
    return rows


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_regime_and_constants(rows) -> list[str]:
    max_C0 = max_K4 = max_D = max_5K = max_D2L = 0
    max_C0_L = max_K4_L = max_D_L = max_5K_L = max_D2L_L = 0
    min_cL = Fraction(1)
    min_kappa = Fraction(1)

    for L, K, K4, kap, C0 in rows:
        D = 4 ** L
        # K is exactly ceil(L sqrt(V^L)).
        ok((K - 1) ** 2 * pow(3136, L) < L * L * pow(3307, L)
           <= K * K * pow(3136, L), (L, "K exact"))
        ok(5 * K >= 6 * L, (L, "K >= 6L/5"))
        ok(K4 == max(64 * K, fourth_root_ceil(D * K * L)), (L, "K4 definition"))
        ok(K4 >= 64 * K, (L, "K4 >= 64K"))
        ok(K4 ** 4 >= D * K * L, (L, "K4^4 >= D K L"))

        cl = c_L(L)
        ok(cl > 0, (L, "c_L > 0"))
        ok(cl * 2 ** 130 >= 1, (L, "c_L >= 2^-130"))
        ok(kap > 0, (L, "kappa > 0"))

        terms = C0_terms(L, K, K4, kap)
        ok(all(isinstance(t, int) and t > 0 for t in terms), (L, "C0 terms positive ints"))
        ok(C0 == max(terms), (L, "C0 is the maximum of its terms"))

        # Guards: D <= n/4 and U >= h.
        ok(C0 * CB * 3 * K >= 4, (L, "D <= n/4"))
        ok(C0 * CB >= Fraction(CU * 4, 3), (L, "U >= h"))

        # s >= A in the B > L and B = L cases.
        ok(C0 * CB * L ** 3 >= CU * 3 * K4 * 60 ** L, (L, "s >= A, B > L"))
        ok(C0 * Fraction(1, 10 ** 8) * L >= CU * 3 * K4 * 60 ** L,
           (L, "s >= A, B = L"))

        # X >= 128 A s and the Bernstein exponent.
        ok(C0 * kap >= (1 << 27) * 3 * K4 * D, (L, "X >= 128 A s"))
        ok(C0 * kap * 3 >= 52 * D * (K + Fraction(3, 2)), (L, "Bernstein exponent"))

        # Verifier completeness and the 3A^2/26 exponent at u = 3.
        A2 = (1 << 13) * (3 + K4 + L + 1)
        ok(Fraction(A2, 2) >= (5 + 2 * L) * LN2_UB, (L, "verifier completeness"))
        ok(Fraction(3 * A2, 26) >= 3 * (K + Fraction(3, 2)) * LN2_UB,
           (L, "3A^2/26 vs (K+3/2) u ln2"))
        ok(3 * (K + Fraction(3, 2)) * LN2_LB
           >= 7 * LN2_UB + (5 * K).bit_length() * LN2_UB,
           (L, "union bound over M <= 5K"))

        if C0 > max_C0:
            max_C0, max_C0_L = C0, L
        if K4 > max_K4:
            max_K4, max_K4_L = K4, L
        if D > max_D:
            max_D, max_D_L = D, L
        if 5 * K > max_5K:
            max_5K, max_5K_L = 5 * K, L
        if D * D * L > max_D2L:
            max_D2L, max_D2L_L = D * D * L, L
        min_cL = min(min_cL, cl)
        min_kappa = min(min_kappa, kap)

    ok(max_C0_L == 399, "max C0 at L=399")
    ok(max_K4_L == 399, "max K4 at L=399")
    ok(max_D_L == 399, "max D at L=399")
    ok(max_5K_L == 399, "max 5K at L=399")
    ok(max_D2L_L == 399, "max D^2 L at L=399")

    return [
        "A-C: L=2..%d passed; max C0 at L=%d (%d bits); max K4 at L=%d (%d bits); "
        "min c_L >= 2^-130; min kappa > 0"
        % (L_MAX, max_C0_L, max_C0.bit_length(), max_K4_L, max_K4.bit_length()),
        "H: L-only work factors finite on L<400; maxima at L=399: "
        "K4 (%d bits), D (%d bits), 5K (%d bits), D^2 L (%d bits)"
        % (max_K4.bit_length(), max_D.bit_length(), max_5K.bit_length(),
           max_D2L.bit_length()),
    ]


def check_holdout(rows) -> list[str]:
    for n in range(1, 100001):
        n2 = n - n // 2
        ok(2 * n2 >= n, (n, "n2 >= n/2"))

    for L, K, K4, kap, C0 in rows:
        C0p = 2 * C0
        ok(C0p >= C0, (L, "C0' >= C0"))
        n2 = C0p - C0p // 2
        ok(n2 >= C0, (L, "holdout consumes the doubling"))

    # 2^-u-7 + 2^-u-1 + 2^-u-3 <= 2^-u.
    ok(Fraction(1, 128) + Fraction(1, 2) + Fraction(1, 8) <= 1, "union bound")
    return [
        "D: holdout n2 = ceil(n/2) >= n/2 for n <= 100000; at n = 2 C0(L), "
        "n2 >= C0(L); 2^-7 + 2^-1 + 2^-3 = 81/128 <= 1"
    ]


def check_uniform_constant(rows) -> list[str]:
    best_C0, best_L = 0, 0
    for L, K, K4, kap, C0 in rows:
        if 2 * C0 > best_C0:
            best_C0, best_L = 2 * C0, L
    C0_star = best_C0
    ok(best_L == 399, (best_L, "C0* attained at L=399"))
    for L, K, K4, kap, C0 in rows:
        ok(2 * C0 <= C0_star, (L, "C0* dominates 2 C0(L)"))

    K_399 = K_of(399)
    C0_399 = C0_of(399, K_399, K4_of(399, K_399), kappa(399, K_399))
    ok(C0_399.bit_length() == 2598, "C0(399) has 2598 bits")
    ok(C0_star.bit_length() == 2599, "C0* has 2599 bits")
    ok(C0_star >= 2 ** 2598, "C0* >= 2^2598")
    ok(C0_star < 2 ** 2599, "C0* < 2^2599")
    ok(2 ** 2599 < 2 ** 4096, "2^2599 < 2^4096")
    return [
        "E: C0* = max_{L<400} 2 C0(L) attained at L=399; C0(399) %d bits, "
        "C0* %d bits, 2^2598 <= C0* < 2^2599 < 2^4096"
        % (C0_399.bit_length(), C0_star.bit_length())
    ]


def check_combined(rows) -> list[str]:
    C0_star = max(2 * C0 for _, _, _, _, C0 in rows)
    ok(C0_star <= 2 ** 4096, "C0* <= 2^4096")
    ok(2 ** 4096 <= 2 ** 4140, "2^4096 <= 2^4140")
    short_cq = (1 << 4096) * max(52500, 10 ** 8 * 400 * 400)
    ok(short_cq <= 2 ** 4140, "short-read c_q <= 2^4140")
    ok(max(C0_star, 1 << 4096) == 1 << 4096, "2^4096 dominates soundness")
    ok(max(C0_star, short_cq) <= 2 ** 4140, "2^4140 dominates completeness")
    return [
        "F: C0* <= 2^4096 and short-read c_q = 2^4096 max(52500, 10^8 400^2) "
        "<= 2^4140; 2^4096 is the dominating soundness constant"
    ]


def check_divergence(rows) -> list[str]:
    c = Fraction((1 << 27) * 3 * 384 * 210000 * 225, 5 * 392)
    ok(c == Fraction(26091926323200000, 7), "c equals the note's value")
    prev = Fraction(0)
    for L, K, K4, kap, C0 in rows:
        lb = c * L * L * Fraction(961, 196) ** L
        ok(C0 >= lb, (L, "C0 >= c L^2 (961/196)^L"))
        ok(lb > prev, (L, "lower bound increasing"))
        prev = lb
    ok(Fraction(961, 196) > 1, "961/196 > 1")
    ok(4 / (V * V) > 3, "4/V^2 > 3 (work constant diverges)")
    return [
        "G: C0(L) >= 26091926323200000/7 * L^2 * (961/196)^L for L=2..%d, "
        "strictly increasing; 4/V^2 > 3" % L_MAX
    ]


def check_cross_reference(rows) -> list[str]:
    # Independent agreement with the audited parent context (short-read
    # long-genome audit, Sec. 4.3): C0(2) is this exact integer.
    C0_2 = rows[0][4]
    ok(C0_2 == 13654425106278272488504, "C0(2) cross-check")
    return ["I: C0(2) = 13654425106278272488504 agrees with the parent audit"]


def main() -> int:
    rows = table()
    lines: list[str] = []
    lines += check_regime_and_constants(rows)
    lines += check_holdout(rows)
    lines += check_uniform_constant(rows)
    lines += check_combined(rows)
    lines += check_divergence(rows)
    lines += check_cross_reference(rows)
    for line in lines:
        print(line)
    print("OK: %d independent final-audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
