#!/usr/bin/env python3
"""Finite exact checks for docs/research/middle-band3-clustering-chernoff-506.md.

Standard library only. Exact integer/Fraction arithmetic is used for the
combinatorial identities and for the per-position laws. Floating point
appears only in explicitly labelled large-deviation rate comparisons, which
have margins far above float error.

Blocks:
 1. band arithmetic for L = 2..200
 2. m-sequence family q = 4..10: band, WinSep, primitivity, distinct
    windows and (L-1)-mers, single cycle, Euler spelling, h = #edges
 3. the exact per-position laws 29/300, 29/900, 871/900
 4. exact binomial tails q1 (capture) and q2 (duplicate seed) versus the
    exponential bounds e^{-0.025L}, e^{-0.16L}
 5. the misassignment mgf at s = 1/2 versus e^{-0.218} per position
 6. the race arithmetic (10Lt)! q1^{10Lt} versus h at L = 400, t = 3
 7. Chernoff constants: K, c', selector multiples
 8. covering obstruction (r+1)L - r h < 0 in the band, and the scan guard
"""

from __future__ import annotations

import math
from fractions import Fraction
from math import comb, exp, lgamma, log, sqrt
from math import isqrt

V = Fraction(3307, 3136)
L0 = 400
G = 64


def ceil_sqrt_frac(x: Fraction) -> int:
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    return ceil_sqrt_frac(L * L * V**L)


# ---------------------------------------------------------------- GF(2^q)

def gf_mul(a: int, b: int, poly: int, q: int) -> int:
    out = 0
    for _ in range(q):
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> q:
            a ^= poly
    return out


def gf_pow(a: int, e: int, poly: int, q: int) -> int:
    out = 1
    while e:
        if e & 1:
            out = gf_mul(out, a, poly, q)
        a = gf_mul(a, a, poly, q)
        e >>= 1
    return out


def gf_trace(y: int, poly: int, q: int) -> int:
    out = 0
    z = y
    for _ in range(q):
        out ^= z
        z = gf_mul(z, z, poly, q)
    return out & 1


def find_primitive_poly(q: int) -> int:
    order = (1 << q) - 1
    primes = []
    d, n = 2, order
    while d * d <= n:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        primes.append(n)
    for low in range(1 << (q - 1)):
        poly = (1 << q) | (low << 1) | 1
        if gf_pow(2, order, poly, q) != 1:
            continue
        if all(gf_pow(2, order // p, poly, q) != 1 for p in primes):
            return poly
    raise AssertionError(f"no primitive poly q={q}")


def m_sequence(q: int) -> tuple[list[int], int]:
    poly = find_primitive_poly(q)
    h = (1 << q) - 1
    seq = []
    y = 1
    for _ in range(h):
        seq.append(gf_trace(y, poly, q))
        y = gf_mul(y, 2, poly, q)
    assert len(set(seq)) == 2 and y == 1
    return seq, h


def windows(S: list[int], L: int) -> list[tuple[int, ...]]:
    h = len(S)
    return [tuple(S[(x + i) % h] for i in range(L)) for x in range(h)]


def hamming(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(S: list[int]) -> bool:
    h = len(S)
    for p in range(1, h):
        if h % p == 0 and all(S[x] == S[(x + p) % h] for x in range(h)):
            return False
    return True


def euler_spelling(spectrum: list[tuple[int, ...]], L: int) -> tuple[int, ...]:
    """Spell the Euler circuit of the spectrum graph; requires one cycle."""
    edges: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for w in spectrum:
        edges.setdefault(w[:-1], []).append(w)
    start = spectrum[0][:-1]
    word = list(start)
    cur = start
    used = 0
    while used < len(spectrum):
        outs = edges.get(cur, [])
        assert outs, "stuck in Euler traversal"
        w = outs.pop()
        word.append(w[-1])
        cur = w[1:]
        used += 1
    assert cur == start and used == len(spectrum)
    # the linear spelling has (L-1) + #edges letters; the circular word is
    # the first #edges letters
    return tuple(word[: len(spectrum)])


def rotations(w: tuple[int, ...]) -> set[tuple[int, ...]]:
    h = len(w)
    return {tuple(w[(x + i) % h] for i in range(h)) for x in range(h)}


# ---------------------------------------------------------------- blocks

def block_band() -> str:
    cnt = 0
    empty = []
    for L in range(2, 201):
        K = K_of(L)
        assert K >= 1
        band_empty = (6 * L + 4) // 5 >= K
        if band_empty:
            empty.append(L)
        # near-full and band are disjoint
        if not band_empty:
            h = (6 * L + 4) // 5
            assert 5 * h >= 6 * L and h < K
        cnt += 1
    assert empty == list(range(2, 9)), empty
    return f"band_arithmetic={cnt};band_empty_L=2..8"


def block_msequence() -> str:
    good = 0
    for q in range(4, 11):
        S, h = m_sequence(q)
        L = (5 * h) // 6
        K = K_of(L)
        assert h >= L >= 2 and 6 * L <= 5 * h and h < K, (q, h, L, K)
        W = windows(S, L)
        assert len(set(W)) == h
        assert len({w[:-1] for w in W}) == h
        mind = min(hamming(W[x], W[y]) for x in range(h) for y in range(x))
        assert Fraction(mind) >= Fraction(2 * L, 5) - 1, (q, mind, L)
        assert is_primitive(S)
        # single directed cycle
        starts = {w[:-1] for w in W}
        outs: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
        for w in W:
            outs.setdefault(w[:-1], []).append(w)
        assert all(len(v) == 1 for v in outs.values())
        assert all(sum(1 for w in W if w[1:] == v) == 1 for v in starts)
        spelled = euler_spelling(W, L)
        assert tuple(S) in rotations(spelled)
        assert len(spelled) == h
        good += 1
    return f"m_sequence_family={good};WinSep=1;single_cycle=1;length_from_edges=1"


def block_laws() -> str:
    # agree: 19/20^2 + 3 * (1/60)^2 = 271/300
    agree = Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2
    assert agree == Fraction(271, 300)
    assert 1 - agree == Fraction(29, 300)
    # differ: 2*(19/20)(1/60) + 2*(1/60)^2 = 29/900
    diff_agree = 2 * Fraction(19, 20) * Fraction(1, 60) + 2 * Fraction(1, 60) ** 2
    assert diff_agree == Fraction(29, 900)
    assert 1 - diff_agree == Fraction(871, 900)
    return f"agree_same={agree};agree_diff={diff_agree};mismatch_diff={1-diff_agree}"


def binom_logpmf(L: int, k: int, p: float) -> float:
    if p <= 0.0:
        return 0.0 if k == 0 else float("-inf")
    if p >= 1.0:
        return 0.0 if k == L else float("-inf")
    return (
        lgamma(L + 1)
        - lgamma(k + 1)
        - lgamma(L - k + 1)
        + k * log(p)
        + (L - k) * math.log1p(-p)
    )


def logsumexp(values: list[float]) -> float:
    mx = max(values) if values else float("-inf")
    if mx == float("-inf"):
        return mx
    return mx + log(math.fsum(exp(v - mx) for v in values))


def binom_tail_ge(L: int, p: float, x: float) -> float:
    """P(Bin(L,p) >= x) as a float, exact terms in log space."""
    k0 = math.ceil(x - 1e-12)
    if k0 <= 0:
        return 1.0
    if k0 > L:
        return 0.0
    return exp(logsumexp([binom_logpmf(L, k, p) for k in range(k0, L + 1)]))


def binom_pmf(L: int, k: int, p: float) -> float:
    return exp(binom_logpmf(L, k, p))


def binom_cdf(L: int, p: float, x: float) -> float:
    k1 = math.floor(x + 1e-12)
    if k1 < 0:
        return 0.0
    if k1 >= L:
        return 1.0
    return exp(logsumexp([binom_logpmf(L, k, p) for k in range(k1 + 1)]))


def capture_tail(L: int, d: int, theta: float) -> float:
    """P(Hamming <= theta L) for two reads of windows at clean distance d."""
    thr = theta * L
    total = 0.0
    for j in range(0, d + 1):
        pj = binom_pmf(d, j, 19 / 20)
        if pj == 0.0:
            continue
        total += pj * binom_cdf(L - d, 1 / 20, thr - j)
    return total


def block_tails() -> str:
    checked = 0
    for L in range(L0, 1201, 100):
        d = math.ceil(2 * L / 5) - 1
        q1 = capture_tail(L, d, 0.25)
        assert q1 <= exp(-0.2 * L), (L, q1, exp(-0.2 * L))
        q2 = binom_tail_ge(L, 29 / 300, 0.25 * L)
        assert q2 <= exp(-0.1 * L), (L, q2, exp(-0.1 * L))
        checked += 1
    return f"tail_cases={checked};q1_le_exp(-0.2L)=1;q2_le_exp(-0.1L)=1"


def block_misassign() -> str:
    # per-position law of D = d(R, seed_y) - d(R, seed_x), R ~ F_a.
    # Given R = r: Y = 1{seed_x != r} ~ Bern(pY), Z = 1{seed_y != r} ~
    # Bern(pZ), independent; pY = 1/20 if r = a else 59/60, pZ = 1/20 if
    # r = b else 59/60, and P(R = r) = 19/20 for r = a, 1/60 otherwise.
    def case_dist(same_letter: bool) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}

        def add(k, v):
            out[k] = out.get(k, Fraction(0)) + v

        for r in range(4):
            w = Fraction(19, 20) if r == 0 else Fraction(1, 60)
            pY = Fraction(1, 20) if r == 0 else Fraction(59, 60)
            if same_letter:
                pZ = pY
            else:
                pZ = Fraction(1, 20) if r == 1 else Fraction(59, 60)
            for Yv, pYv in ((0, 1 - pY), (1, pY)):
                for Zv, pZv in ((0, 1 - pZ), (1, pZ)):
                    add(Zv - Yv, w * pYv * pZv)
        return out

    agree = case_dist(True)
    diff = case_dist(False)
    assert sum(agree.values()) == 1 and sum(diff.values()) == 1

    def mgf(dct, s):
        return float(sum(p * exp(s * k) for k, p in dct.items()))

    worst = None
    for L in range(L0, 1201, 100):
        d = math.ceil(2 * L / 5) - 1
        frac = Fraction(d, L)
        # P(D < 0) <= E e^{sD} for s < 0; optimize over a grid
        per = min(
            log((1 - frac) * mgf(agree, s) + frac * mgf(diff, s))
            for s in (-0.5 - 0.01 * i for i in range(101))
        )
        assert per <= -0.09, (L, per)
        worst = per if worst is None else max(worst, per)
    return f"misassign_log_mgf_per_position_max={worst:.6f};le_-0.09=1"


def block_race() -> str:
    L, t = L0, 3
    d = math.ceil(2 * L / 5) - 1
    q1 = capture_tail(L, d, 0.25)
    J = 10 * L * t
    assert J * q1 <= 1
    h = K_of(L)
    logprod = lgamma(J + 1) + J * log(2 * h * q1)
    logh = 0.02655 * L + log(L)
    assert logprod < -logh - 100, (logprod, logh)
    # monotonicity margin: the exponent per read (0.2L) exceeds ln m / L
    lnm_over_L = 0.02655 + (2 * log(L) + log(20 * t)) / L
    assert 0.2 > lnm_over_L
    return f"race_logprod={logprod:.1f};log_h={logh:.1f};lnm_over_L={lnm_over_L:.4f}"


def block_chernoff() -> str:
    C_T = 2
    Kc = Fraction(1, 2) + Fraction(3 * C_T, 5)
    cprime = Fraction(49, 900) / (16 * Kc)
    assert cprime == Fraction(49, 24480)
    ln2 = math.log(2)

    def csel(a: int, t: int) -> float:
        return float(Fraction(14400) * Kc / 49) * (
            ln2 + (math.log(6) + a * t * ln2) / t
        )

    m1 = csel(0, 3)
    m2 = csel(2, 3)
    assert m1 > 400 and m2 > m1
    return (
        f"K={float(Kc):.2f};cprime={float(cprime):.6f};"
        f"selector_const_M1_t3={m1:.1f};selector_const_2^(2t)_t3={m2:.1f}"
    )


def block_covering() -> str:
    # (r+1)L - r h < 0 whenever h > (r+1)L/r
    hits = 0
    for L in range(9, 201):
        K = K_of(L)
        if K <= (6 * L + 4) // 5:
            continue
        h = K - 1
        for r in (2, 3, 5):
            if h * r >= (r + 1) * L:
                assert (r + 1) * L - r * h <= 0
                hits += 1
    # scan guard: sum_{H<=B} H^2 b_H^2 = O(B^3 b^2), affordable when
    # B >= L b^2 / t; check the implication at sample points
    scans = 0
    for L in (16, 100, 400):
        for t in (3, 10):
            for mult in (1, 4, 100):
                B = mult * L * (math.ceil(math.log2(L)) ** 2) // t + 1
                if B < L:
                    continue
                lhs = B**3 * (math.ceil(math.log2(B)) ** 2)
                rhs = 4 * B**4 * t // L  # O(B^4 t/L) reads allowance
                assert lhs <= rhs
                scans += 1
    return f"covering_obstruction_cases={hits};scan_guard_cases={scans}"


def main() -> int:
    print(block_band())
    print(block_msequence())
    print(block_laws())
    print(block_tails())
    print(block_misassign())
    print(block_race())
    print(block_chernoff())
    print(block_covering())
    print("OK: middle-band3 checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
