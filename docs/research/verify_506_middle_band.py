#!/usr/bin/env python3
"""Finite exact checks for the middle-band note (docs/research/middle-band-506.md).

Standard library only.  These are exact finite arithmetic and small-instance
checks, not proofs of the unbounded statements they accompany.

Blocks
  1. band arithmetic: K > 6L/5 and the dense/near-full/marker thresholds
  2. the m-sequence band family: band membership, primitivity, singleton
     fibre, pairwise distance, and failure of the bounded-close-start radius
  3. count-one degree: no count-one pattern of degree <= q-2 (exhaustive for
     small q, rank-formula samples for larger q), and a count-one pattern of
     degree q-1
  4. the placement-average cost factor (alpha^2)^(q-1) against h^4 t/L
  5. the explicit L=30, h=60 witness of the coverage map
  6. sample arithmetic for the positive composition (h^3 <= h^4/L)
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from math import isqrt

V = Fraction(3307, 3136)
ALPHA2 = Fraction(59 * 59, 56 * 56)  # alpha = 59/56
DNA = "ACGT"


def ceil_sqrt_frac(x: Fraction) -> int:
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    """K = ceil(L sqrt(V^L)) as in the dense-prefix conditions."""
    return ceil_sqrt_frac(L * L * V**L)


def ceil_log2(n: int) -> int:
    return (n - 1).bit_length()


# ---------------------------------------------------------------------------
# GF(2^q) arithmetic used for the m-sequence family
# ---------------------------------------------------------------------------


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
    """A monic degree-q primitive polynomial over GF(2), as a bit mask."""
    order = (1 << q) - 1
    for low in range(1 << (q - 1)):
        poly = (1 << q) | (low << 1) | 1
        if gf_pow(2, order, poly, q) != 1:
            continue
        # order of x is exactly 2^q-1 if it is not a proper divisor; the
        # full-order test below is sufficient for the small q used here.
        ok = True
        for p in range(2, order + 1):
            if order % p == 0 and gf_pow(2, order // p, poly, q) == 1:
                ok = False
                break
        if ok:
            return poly
    raise AssertionError(f"no primitive polynomial found for q={q}")


def m_sequence(q: int) -> tuple[list[int], int]:
    poly = find_primitive_poly(q)
    h = (1 << q) - 1
    seq = []
    y = 1
    for _ in range(h):
        seq.append(gf_trace(y, poly, q))
        y = gf_mul(y, 2, poly, q)
    return seq, poly


def primitive_word(w: str) -> bool:
    h = len(w)
    return all(not (h % p == 0 and w == w[:p] * (h // p)) for p in range(1, h))


def all_windows_distinct(w: str, j: int) -> bool:
    h = len(w)
    return len({(w + w)[i : i + j] for i in range(h)}) == h


def window_counts(w: str, L: int) -> dict[str, int]:
    h = len(w)
    out: dict[str, int] = {}
    for i in range(h):
        x = (w + w)[i : i + L]
        out[x] = out.get(x, 0) + 1
    return out


def de_bruijn_single_cycle(w: str, L: int) -> bool:
    """The L-spectrum graph on (L-1)-mers is one directed Eulerian cycle."""
    h = len(w)
    ws = [(w + w)[i : i + L] for i in range(h)]
    out_deg: dict[str, int] = {}
    in_deg: dict[str, int] = {}
    for x in ws:
        out_deg[x[:-1]] = out_deg.get(x[:-1], 0) + 1
        in_deg[x[1:]] = in_deg.get(x[1:], 0) + 1
    if set(out_deg) != set(in_deg):
        return False
    if any(out_deg[v] != 1 or in_deg[v] != 1 for v in out_deg):
        return False
    # walk the deterministic successor and check all h edges are visited
    start = ws[0][:-1]
    seen = 0
    v = start
    succ = {x[:-1]: x[1:] for x in ws}
    for _ in range(h):
        v = succ[v]
        seen += 1
    return v == start and seen == h and len(out_deg) == h


def pattern_count(S: list[int], offsets: tuple[int, ...], letters: tuple[int, ...]) -> int:
    h = len(S)
    return sum(
        1
        for x in range(h)
        if all(S[(x + d) % h] == a for d, a in zip(offsets, letters))
    )


def gf2_rank(vectors: list[int]) -> int:
    basis: list[int] = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


def rank_formula_count(rank: int, q: int, target_zero: bool) -> int:
    """Count of starts matching a pattern whose offset functionals have rank."""
    if target_zero:
        return (1 << (q - rank)) - 1
    return 1 << (q - rank)


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------


def check_band_arithmetic() -> str:
    empty = []
    for L in range(2, 201):
        K = K_of(L)
        lo = max(L, (6 * L + 4) // 5)  # ceil(6L/5)
        assert Fraction(6 * L, 5) <= K, (L, K)
        if lo >= K:
            empty.append(L)
        assert L < K
        # near-full band lies strictly below the middle band
        hmax_near_full = (6 * L - 1) // 5
        assert 5 * hmax_near_full < 6 * L
        assert hmax_near_full < Fraction(6 * L, 5)
    assert empty == [2, 3, 4, 5, 6, 7, 8], empty
    # the middle band starts above the near-full band and ends below K
    # (the dense guard h >= K) and far below 64K.
    for L in range(2, 65):
        assert L < K_of(L) < 64 * K_of(L)
    # analytic band-membership inequality used for the m-sequence family:
    # V^(h/3) > h/L with L = floor(5h/6)
    for h in range(15, 1001):
        L = (5 * h) // 6
        assert V ** Fraction(h, 3) > Fraction(h, L), (h, L)
    # the marker band 3h<4L overlaps the bottom of the middle band
    # (h<4L/3); its upper end relative to K depends on L, so only the
    # overlap with the band start is asserted.
    for L in range(2, 201):
        assert Fraction(6 * L, 5) < Fraction(4 * L, 3)
    return "band_arithmetic=199;band_empty_L=2..8;band_nonempty_from_L=9"


def check_m_sequence_family(max_q: int = 10) -> str:
    checked = 0
    for q in range(4, max_q + 1):
        seq, poly = m_sequence(q)
        h = len(seq)
        assert h == (1 << q) - 1
        L = (5 * h) // 6
        # band membership
        assert L >= 2 and L <= h
        assert 5 * h >= 6 * L  # h >= 6L/5
        assert h < K_of(L), (q, h, L, K_of(L))
        # near-full band is excluded
        assert not (5 * h < 6 * L)
        # pairwise Hamming distance 2^(q-1)
        w = "".join("AC"[b] for b in seq)
        dists = {
            sum(a != b for a, b in zip(w, w[s:] + w[:s])) for s in range(1, h)
        }
        assert dists == {1 << (q - 1)}, (q, dists)
        # primitive and singleton own-length L-spectrum fibre
        assert primitive_word(w)
        assert L > (h + 1) // 2
        assert all_windows_distinct(w, L - 1)
        assert de_bruijn_single_cycle(w, L)
        counts = window_counts(w, L)
        assert len(counts) == h and all(c == 1 for c in counts.values())
        # balanced: outside the bounded-defect class for every fixed Q<h/3
        assert sum(seq) == (1 << (q - 1))
        # bounded-close-start radius: for Q=1..6 the radius exceeds h/2,
        # so every start is close and (C_Q) fails for Q<h.
        b = ceil_log2(L)
        for Q in range(1, 7):
            A = Q + 32
            a = isqrt(A * L * b)
            while a * a < A * L * b:
                a += 1
            tau = 12 * (Q + 1) * a
            assert tau > (h + 1) // 2, (q, Q, tau, h)
        checked += 1
    return f"m_sequence_family={checked}"


def check_count_one_degree() -> str:
    exhaustive = 0
    sampled = 0
    witness = 0
    for q in (4, 5):
        seq, poly = m_sequence(q)
        h = len(seq)
        L = (5 * h) // 6
        for r in range(1, q - 1):  # degree <= q-2
            for offsets in combinations(range(L), r):
                for letters in product((0, 1), repeat=r):
                    c = pattern_count(seq, offsets, letters)
                    assert c != 1, (q, offsets, letters, c)
                    exhaustive += 1
        # degree q-1: the all-zero consecutive pattern has count one
        offsets = tuple(range(q - 1))
        letters = (0,) * (q - 1)
        assert pattern_count(seq, offsets, letters) == 1
        witness += 1
    # rank formula agrees with direct counts, and forbids count one for
    # degree <= q-2 at larger q
    rng = 12345
    for q in range(6, 10):
        seq, poly = m_sequence(q)
        h = len(seq)
        L = (5 * h) // 6
        for _ in range(300):
            rng = (1103515245 * rng + 12345) % (1 << 31)
            r = 1 + rng % max(1, min(q - 2, 5))
            rng = (1103515245 * rng + 12345) % (1 << 31)
            offsets = tuple(sorted({(rng >> 3) % L for _ in range(r)}))
            if len(offsets) != r:
                continue
            vectors = [gf_pow(2, d, poly, q) for d in offsets]
            rank = gf2_rank(vectors)
            assert rank <= q - 2
            for letters in ((0,) * r, tuple((i * 7) % 2 for i in range(r))):
                c = pattern_count(seq, offsets, letters)
                if all(a == 0 for a in letters):
                    assert c == rank_formula_count(rank, q, True)
                else:
                    assert c in (0, rank_formula_count(rank, q, False))
                assert c != 1
                sampled += 1
    return (
        f"count_one_exhaustive_no_one={exhaustive};"
        f"count_one_rank_samples_no_one={sampled};"
        f"count_one_degree_q_minus_1_witness={witness}"
    )


def check_cost_factor() -> str:
    prev = Fraction(0)
    for q in range(4, 21):
        factor = ALPHA2 ** (q - 1)
        assert factor > 1
        assert factor > prev
        prev = factor
    # relative to the band sample scale h^4 t/L, the length stage of any
    # count-one witness costs at least this factor.
    q = 12
    h = (1 << q) - 1
    L = (5 * h) // 6
    factor = ALPHA2 ** (q - 1)
    assert factor * Fraction(h**4, L) > Fraction(h**4, L)
    return f"cost_factor_q12={float(factor):.6f}"


def check_explicit_witness() -> str:
    W = "GCTAAAGACAATTACATAACATACACGTCA"
    Wp = "GCTAAAGACTATTACATATCATACACGTCA"
    L = len(W)
    S = W + Wp
    h = len(S)
    assert h == 2 * L and L == 30
    assert primitive_word(S)
    assert all_windows_distinct(S, L - 1)
    counts = window_counts(S, L)
    assert len(counts) == h and all(c == 1 for c in counts.values())
    assert 5 * h >= 6 * L  # in the middle band
    assert not (5 * h < 6 * L)
    assert not (3 * h < 4 * L)
    assert h < K_of(L)
    for b in DNA:
        assert sum(1 for x in S if x != b) > 6
    for p in range(1, L):
        assert sum(1 for i in range(h) if S[i] != S[(i + p) % h]) > 6
    return "explicit_L30_h60_witness=1"


def check_positive_composition_arithmetic() -> str:
    # the spectrum stage costs O_Q(h^3 t) reads; h^3 <= h^4/L for h >= L
    for h in range(2, 500):
        for L in range(2, h + 1):
            assert Fraction(h**3, 1) <= Fraction(h**4, L)
    # the count-one length stage dominates it: W h^4 t / L >= h^4 t / L
    return "spectrum_stage_within_band_budget=1"


def main() -> int:
    out = []
    out.append(check_band_arithmetic())
    out.append(check_m_sequence_family())
    out.append(check_count_one_degree())
    out.append(check_cost_factor())
    out.append(check_explicit_witness())
    out.append(check_positive_composition_arithmetic())
    print("\n".join(out))
    print("OK: middle-band checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
