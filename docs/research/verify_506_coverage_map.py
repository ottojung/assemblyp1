#!/usr/bin/env python3
"""Finite checks for the #506 coverage map (docs/research/coverage-map-506.md).

Standard library only.  These are exact finite arithmetic and small-instance
checks, not proofs of the unbounded analytical claims they accompany.

Blocks
  1. order-(L-1) de Bruijn truths: primitive, singleton fibre, dense coverage
  2. dense / near-full regime disjointness and threshold crossings
  3. sample-bound comparisons against the B>L and B=L lower-bound scales
  4. union-bound and guard arithmetic for a composed selector
  5. two-defect full-length truth versus the B=L positive subclasses
  6. an explicit middle-regime truth outside the standard subclasses
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt

V = Fraction(3307, 3136)
C_UV = Fraction(59, 3307)  # c = U/V
DNA = "ACGT"


def ceil_sqrt_frac(x: Fraction) -> int:
    """Smallest integer k with k^2 >= x."""
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    """K = ceil(L sqrt(V^L)) as in #551/#553."""
    return ceil_sqrt_frac(L * L * V ** L)


def de_bruijn(k: int, n: int) -> list[int]:
    """FKM de Bruijn sequence of order n over k letters."""
    a = [0] * (k * n)
    seq: list[int] = []

    def db(t: int, p: int) -> None:
        if t > n:
            if n % p == 0:
                seq.extend(a[1 : p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return seq


def primitive(w: str) -> bool:
    h = len(w)
    return all(not (h % p == 0 and w == w[:p] * (h // p)) for p in range(1, h))


def window_counts(w: str, L: int) -> dict[str, int]:
    h = len(w)
    out: dict[str, int] = {}
    for i in range(h):
        x = (w + w)[i : i + L]
        out[x] = out.get(x, 0) + 1
    return out


def all_L_minus_1_windows_distinct(w: str, L: int) -> bool:
    h = len(w)
    ws = {(w + w)[i : i + L - 1] for i in range(h)}
    return len(ws) == h


def check_de_bruijn() -> None:
    print("[1] order-(L-1) de Bruijn truths")
    first_551 = None
    for L in range(2, 201):
        h = 4 ** (L - 1)
        D = 4 ** L
        K = K_of(L)
        # exact dense inequalities
        cond550 = h ** 4 >= L * D and Fraction(h * h) >= L * L * V ** L
        cond551 = h >= 64 * K and h ** 4 >= D * K * K
        cond553 = h >= 64 * K and h ** 4 >= D * K * L
        if L <= 5:
            seq = "".join(DNA[i] for i in de_bruijn(4, L - 1))
            assert len(seq) == h, (L, len(seq), h)
            assert primitive(seq), L
            assert all_L_minus_1_windows_distinct(seq, L), L
            counts = window_counts(seq, L)
            assert len(counts) == h and all(c == 1 for c in counts.values()), L
            # no heavy edges, so #550 condition (A) holds
            assert cond550, L
        if L >= 6:
            assert cond551 and cond553, L
        if cond551 and first_551 is None:
            first_551 = L
        if L <= 12:
            print(
                f"  L={L:2d} h={h:>8d} K={K:>3d} "
                f"550(D)={int(cond550)} 551={int(cond551)} 553={int(cond553)} "
                f"near-full={int(5 * h < 6 * L)}"
            )
    assert first_551 == 6, first_551
    print("  first L with h>=64K and h^4>=D K^2: L=6")
    # L=2..5 are still covered by #550: no heavy edge, dense (D) holds.
    for L in range(2, 6):
        h = 4 ** (L - 1)
        assert h ** 4 >= L * 4 ** L and Fraction(h * h) >= L * L * V ** L
    print("  L=2..5: #550 dense (D) holds and the heavy-cycle set is empty")


def check_regimes() -> None:
    print("[2] dense / near-full disjointness")
    for L in range(2, 201):
        hmax = (6 * L - 1) // 5  # largest h with 5h < 6L
        assert hmax < K_of(L), (L, hmax, K_of(L))
        assert hmax < 64 * K_of(L)
        assert K_of(L) <= 64 * K_of(L)
    print("  for L=2..200 every near-full h (5h<6L) is below K and 64K")
    for L in range(2, 65):
        assert L < K_of(L)
        assert L < 64 * K_of(L)
    print("  every h=L is below K and 64K (dense results never apply at B=L)")


def check_sample_comparisons() -> None:
    print("[3] sample-bound comparisons")
    t = 3
    # dense-split at B=h versus the B>L lower-bound scale
    ratios = []
    for L in range(2, 31):
        h = 4 ** (L - 1)
        n_dense = Fraction(4 ** L) + t * h ** 4 * V ** L * (C_UV + Fraction(1, h))
        lb = Fraction(h ** 4 * t, L)
        ratios.append(n_dense / lb)
    for L in range(7, 31):
        assert ratios[L - 2] > ratios[L - 3], L
    assert ratios[30 - 2] > 1
    print(
        "  dense-split / (h^4 t/L): "
        + ", ".join(f"L={L}:{float(ratios[L-2]):.2f}" for L in (2, 5, 10, 20, 30))
    )
    print("  the ratio is increasing for L>=7 and exceeds 1 by L=20")
    # bounded defect / sparse lag at B=L
    for L in range(2, 101):
        assert L ** 3 * t > L * (t + L.bit_length())
    print("  at B=L: L^3 t exceeds L(t+log2 L) for L=2..100, t=3")
    # at B>L: h^4 t/L <= B^4 t/L and L^3 t <= B^4 t/L
    for B in range(2, 65):
        for h in range(2, B + 1):
            assert h ** 4 <= B ** 4
        for L in range(2, B + 1):
            assert L ** 3 <= Fraction(B ** 4, L)
    print("  at B>L: h^4 t/L <= B^4 t/L and L^3 t <= B^4 t/L")
    # near-full band h<6L/5: h^4/L <= (6/5)^4 L^3
    for L in range(2, 201):
        h = (6 * L - 1) // 5
        assert Fraction(h ** 4, L) <= Fraction(6 ** 4, 5 ** 4) * L ** 3
    print("  near-full band: h^4/L <= (6/5)^4 L^3")


def check_union_arithmetic() -> None:
    print("[4] union-bound and guard arithmetic")
    for t in range(3, 11):
        base = Fraction(1, 2 ** t)
        for k in range(1, 6):
            composed = k * Fraction(1, 2 ** (t + 2))
            if k <= 3:
                assert composed < base, (t, k)
            else:
                assert composed >= base, (t, k)
        # #551 internal failure sum
        s551 = Fraction(1, 2 ** (t + 7)) + Fraction(1, 2 ** (t + 4)) + base / 4
        assert s551 < base
        # #550 internal failure sum
        s550 = Fraction(1, 2 ** (t + 7)) + Fraction(1, 2 ** (t + 4))
        assert s550 < base
        # filtered-spectrum three-branch union at exponent t+2
        assert 3 * Fraction(1, 2 ** (t + 2)) < base
        assert Fraction(t + 2, t) <= Fraction(5, 3)
    print("  k branches at exponent t+2 fit 2^-t exactly for k<=3, fail at k>=4")
    print("  internal sums of #551, #550 and filtered-spectrum are below 2^-t")


def hamming(u: str, v: str) -> int:
    return sum(a != b for a, b in zip(u, v))


def check_two_defect() -> None:
    print("[5] two-defect full-length truth versus B=L subclasses")
    for L in (8, 9, 10, 16, 30, 60):
        S = "C" + "A" * (L - 1)
        # more than one C: use positions 0 and d
        for d in (1, max(1, L // 3), (L - 1) // 2):
            if not (0 < d < L / 2):
                continue
            w = ["A"] * L
            w[0] = w[d] = "C"
            w = "".join(w)
            dists = [hamming(w, w[s:] + w[:s]) for s in range(L)]
            assert dists[0] == 0
            assert sum(1 for x in dists[1:] if x <= 4) == L - 1
            b = (L - 1).bit_length()  # ceil(log2 L)
            for Q in range(1, 7):
                a = isqrt((Q + 32) * L * b) + 1
                tau = 12 * (Q + 1) * a
                close = sum(1 for x in dists if x < tau)
                if L - 1 > Q:
                    assert close > Q, (L, d, Q, close)
                # bounded-ambiguity (A): L-1 shifts at distance <=4 < 5a
                assert 5 * a > 4
                # separated premise D^2 >= 64 L b fails (D <= 4)
                assert 4 * 4 < 64 * L * b
    print("  for L=8..60: (C) and (A) fail at Q=1..6; separated premise fails")


def check_middle_witness() -> None:
    print("[6] explicit middle-regime truth")
    W = "GCTAAAGACAATTACATAACATACACGTCA"
    Wp = "GCTAAAGACTATTACATATCATACACGTCA"
    L = len(W)
    assert len(Wp) == L
    S = W + Wp
    h = len(S)
    assert h == 2 * L
    assert primitive(S)
    assert all_L_minus_1_windows_distinct(S, L)
    counts = window_counts(S, L)
    assert len(counts) == h and all(c == 1 for c in counts.values())
    # outside near-full, marker and dense #550/#551 regimes
    assert not (5 * h < 6 * L)
    assert not (3 * h < 4 * L)
    assert h < K_of(L), (h, K_of(L))
    assert h < 64 * K_of(L)
    # outside bounded-defect Q<=6 and sparse-lag P,Q<=6
    for b in DNA:
        assert sum(1 for x in S if x != b) > 6
    for p in range(1, L):
        assert sum(1 for i in range(h) if S[i] != S[(i + p) % h]) > 6
    # outside (C*) for Q<=6: its radius already exceeds L, so every start is close
    for Q in range(1, 7):
        Vscale = 32 * Q * h
        bV = Vscale.bit_length()
        aV = isqrt((Q + 32) * L * bV) + 1
        tau = 24 * (Q + 1) * aV
        assert tau > L
        assert h > Q
    print(f"  L={L} h={h}: primitive singleton fibre, outside all standard subclasses")
    print(f"  K={K_of(L)}, h<K so #550 dense (D) fails; h<64K so #551/#553 fail")


def main() -> int:
    check_de_bruijn()
    check_regimes()
    check_sample_comparisons()
    check_union_arithmetic()
    check_two_defect()
    check_middle_witness()
    print("OK: coverage-map checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
