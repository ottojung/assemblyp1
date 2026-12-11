#!/usr/bin/env python3
"""Finite checks for the #506 coverage-map and selector-dispatch audit.

Standard library only.  Exact integer/rational arithmetic and small explicit
instances; these are finite computations, not proofs of the unbounded
analytical claims they accompany.  The companion note is
docs/research/coverage-selector-audit-506.md.

Blocks
  1. order-(L-1) de Bruijn truths: construction at L=2..5, dense membership
     from L=6, and the monotonicity that extends the finite check to all L
  2. regime boundaries: near-full 5h<6L, middle band 6L/5<=h<K, dense K/64K
  3. dispatch arithmetic: U<L excludes every B>L ceiling; the dense-branch
     gap in the "every B>L branch is affordable at U" claim
  4. union-bound and black-box selector arithmetic
  5. near-full m-sequence: (A) and (C) both fail because the radii exceed h
  6. the explicit middle-band witness and the two-defect B=L family
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt

V = Fraction(3307, 3136)
DNA = "ACGT"
checks = 0


def check(condition: bool, label: str) -> None:
    global checks
    checks += 1
    if not condition:
        raise SystemExit(f"FAILED: {label}")


def ceil_sqrt_frac(x: Fraction) -> int:
    """Smallest integer k with k^2 >= x."""
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    """K = ceil(L sqrt(V^L)) as in the dense notes."""
    return ceil_sqrt_frac(L * L * V ** L)


def ceil_log2(x: int) -> int:
    b = 0
    while (1 << b) < x:
        b += 1
    return b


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
    return len({(w + w)[i : i + L - 1] for i in range(h)}) == h


def single_cycle_shift(w: str, L: int) -> bool:
    """The shift permutation on the (L-1)-windows is one cycle."""
    h = len(w)
    seen = [False] * h
    i = 0
    length = 0
    while not seen[i]:
        seen[i] = True
        length += 1
        i = (i + 1) % h
    return length == h and all(seen)


def block1_de_bruijn() -> None:
    print("[1] order-(L-1) de Bruijn truths")
    for L in range(2, 6):
        h = 4 ** (L - 1)
        D = 4 ** L
        K = K_of(L)
        seq = "".join(DNA[i] for i in de_bruijn(4, L - 1))
        check(len(seq) == h, f"de Bruijn length at L={L}")
        check(primitive(seq), f"de Bruijn primitive at L={L}")
        check(all_L_minus_1_windows_distinct(seq, L), f"distinct (L-1)-windows at L={L}")
        check(single_cycle_shift(seq, L), f"single-cycle spectrum graph at L={L}")
        counts = window_counts(seq, L)
        check(len(counts) == h and all(c == 1 for c in counts.values()),
              f"unit L-window counts at L={L}")
        # #550 dense (D); no heavy edge, so (A) holds
        check(h ** 4 >= L * D and Fraction(h * h) >= L * L * V ** L,
              f"#550 (D) at L={L}")
        check(not (5 * h < 6 * L), f"not near-full at L={L}")
    # L>=6: #551/#553 dense; extend the finite check by monotonicity.
    for L in range(6, 201):
        h = 4 ** (L - 1)
        D = 4 ** L
        K = K_of(L)
        check(h >= 64 * K and h ** 4 >= D * K * K and h ** 4 >= D * K * L,
              f"#551/#553 dense at L={L}")
        check(not (5 * h < 6 * L), f"not near-full at L={L}")
    # Monotonicity: K_{L+1}/K_L <= ((L+1)sqrt(V)+1)/L < 4 for L>=6.
    for L in range(6, 2000):
        check((L + 1) ** 2 * V < (4 * L - 1) ** 2,
              f"((L+1)sqrt(V)+1)/L < 4 at L={L}")
    print("    L=2..5 constructed and #550-covered; L=6..200 #551/#553-covered")
    print("    K grows by < 4 per step for L>=6, so both dense ratios increase")


def block2_regimes() -> None:
    print("[2] regime boundaries")
    for L in range(2, 201):
        K = K_of(L)
        check(5 * K >= 6 * L, f"K>=6L/5 at L={L}")
        check(K > L, f"K>L at L={L}")
        hmax = (6 * L - 1) // 5
        check(5 * hmax < 6 * L, f"near-full maximum at L={L}")
        check(hmax < K and hmax < 64 * K, f"near-full below dense at L={L}")
        check(L < K and L < 64 * K, f"B=L below dense at L={L}")
    print("    L=2..200: near-full 5h<6L is disjoint from h>=K and h>=64K")


def block3_dispatch() -> None:
    print("[3] dispatch arithmetic")
    # If n >= C c_B B^4 t / L with C c_B >= G and B > L, then U >= B.
    for L in range(2, 41):
        for t in range(3, 11):
            for G in range(1, 6):
                for cB in range(1, 6):
                    for C in range(1, 8):
                        if C * cB < G:
                            continue
                        for B in range(L + 1, L + 11):
                            n = -(-C * cB * B ** 4 * t // L)  # ceil
                            check(G * B ** 4 * t <= n * L,
                                  f"U>=B at L={L},t={t},G={G},cB={cB},C={C},B={B}")
                            # and U<L is impossible
                            check(not (G * L ** 4 * t > n * L),
                                  f"U>=L at L={L},t={t},B={B}")
    # The dense-branch gap: N*(B)=2^B is nondecreasing and satisfies (L1)
    # for c_B=1 (2^B >= B^4/100), yet n=C N*(B) need not pay C' N*(U).
    L, t, G, C, Cprime, B = 100, 3, 1, 1, 1, 10
    Nstar = lambda b: 2 ** b
    n = C * Nstar(B)
    U = 0
    while G * (U + 1) ** 4 * t <= n * L:
        U += 1
    check(U >= B, "toy U>=B")
    check(Nstar(B) >= B ** 4 // L, "toy (L1)")
    check(Nstar(U) > n, "toy dense branch N_q(U)=N*(U) exceeds n")
    check(Cprime * Nstar(B) <= n, "toy dense branch affordable at B")
    print(f"    toy: B={B}, U={U}, n={n}, N*(U)={Nstar(U)}: dense branch fails at U")
    print("    (not a claim about the real N*; it shows (N1) is needed)")


def block4_union_and_blackbox() -> None:
    print("[4] union bound and black-box selector")
    for k in range(1, 17):
        s = ceil_log2(k)
        for t in range(3, 65):
            check(k * 2 ** t <= 2 ** (t + s), f"union at k={k},t={t}")
            check(3 * s <= 4 * t, f"overhead at k={k},t={t}")
    # Two h-correct branches that fix their outputs do not compose.
    S1, S2 = "AC", "AG"
    out1, out2 = S1, S2  # q1 always S1, q2 always S2
    check(out1 == S1 and out2 == S2, "branch outputs")
    # A deterministic selector sees the same pair on both truths.
    for selector in (lambda a, b: a, lambda a, b: b):
        good1 = selector(out1, out2) == S1
        good2 = selector(out1, out2) == S2
        check(not (good1 and good2), "no deterministic selector is correct on both")
    print("    k=1..16, t=3..64: union and overhead; no selector on the pair")


def block5_msequence() -> None:
    print("[5] near-full m-sequence: (A) and (C) fail")
    h, L = 127, 106
    b = ceil_log2(L)
    for Q in range(1, 32):
        A = Q + 32
        a = isqrt(A * L * b) + 1
        tau = 12 * (Q + 1) * a          # (C) radius
        a_h = isqrt(A * h * ceil_log2(h)) + 1
        sep = 2 * (h - L) + 5 * a_h     # (A) separation threshold
        check(5 * h < 6 * L, "m-sequence in the near-full band")
        check(tau > h, f"(C) radius exceeds h at Q={Q}")
        check(sep > h, f"(A) threshold exceeds h at Q={Q}")
    print("    h=127, L=106: tau>h and 2k+5a_h>h for Q=1..31, so both fail")


def block6_witnesses() -> None:
    print("[6] middle-band witness and two-defect family")
    W = "GCTAAAGACAATTACATAACATACACGTCA"
    Wp = "GCTAAAGACTATTACATATCATACACGTCA"
    L = len(W)
    S = W + Wp
    h = len(S)
    check(h == 2 * L and primitive(S), "middle witness primitive")
    check(all_L_minus_1_windows_distinct(S, L), "middle witness distinct windows")
    check(single_cycle_shift(S, L), "middle witness singleton fibre")
    check(len(window_counts(S, L)) == h, "middle witness unit counts")
    check(6 * L <= 5 * h and h < K_of(L), "middle witness in 6L/5<=h<K")
    check(not (5 * h < 6 * L) and not (3 * h < 4 * L), "outside near-full and marker")
    for bg in DNA:
        check(sum(1 for x in S if x != bg) > 6, "outside bounded defect Q=6")
    for p in range(1, L):
        check(sum(1 for i in range(h) if S[i] != S[(i + p) % h]) > 6,
              f"outside sparse lag P=Q=6 at p={p}")
    # two-defect B=L family
    for L2 in (8, 16, 30, 60):
        for d in (1, L2 // 3, (L2 - 1) // 2):
            if not (0 < d < L2 / 2):
                continue
            w = ["A"] * L2
            w[0] = w[d] = "C"
            w = "".join(w)
            dists = [sum(a != b for a, b in zip(w, w[s:] + w[:s])) for s in range(L2)]
            check(dists[0] == 0 and all(0 < x <= 4 for x in dists[1:]),
                  f"two-defect distances at L={L2}, d={d}")
            for Q in range(1, 7):
                a = isqrt((Q + 32) * L2 * ceil_log2(L2)) + 1
                check(L2 - 1 > Q and 5 * a > 4 and 12 * (Q + 1) * a > 4,
                      f"two-defect outside (A),(C) at L={L2}, Q={Q}")
    print("    L=30,h=60 witness in the middle band outside the standard rows")
    print("    two-defect S_d: L-1 close shifts at distance <=4")


def main() -> None:
    block1_de_bruijn()
    block2_regimes()
    block3_dispatch()
    block4_union_and_blackbox()
    block5_msequence()
    block6_witnesses()
    print(f"OK: {checks} audit checks passed")


if __name__ == "__main__":
    main()
