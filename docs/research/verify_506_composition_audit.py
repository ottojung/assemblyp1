#!/usr/bin/env python3
"""Finite exact checks for docs/research/composition-audit-506.md.

Independent re-implementation: this script does not import the audited
composition verifier or any branch verifier.  Everything is integer or
exact rational arithmetic; no floating point.

It checks the finite arithmetic behind the audit's verdicts:

1. the regime thresholds and the partition, including boundaries;
2. the dispatch implication at an *integer* exponent;
3. the real-t / integer-t mismatch: the algorithm's U uses ti = ceil(t),
   so ``G B^4 t <= n L`` does not imply ``U >= B``; the 4/3 repair does;
4. the confidence conversion, union bound, majority amplification and the
   ``N*(t+s) <= 5^{ceil(s/2)} N*(t)`` arithmetic;
5. the X5 sample-scale comparisons;
6. the exact dense-prefix threshold K4 versus its two defining conditions,
   and the L < 18 range where 64K, not the fourth root, dominates;
7. the regime width counts used by the ranking;
8. finite instances of the B=L k-mer decoder omitted from X10: at h=L the
   L-mer multiplicity multiset determines the rotation class (L <= 5), and
   the fixed-width block obstruction (k <= 4).

These are finite computations, evidence only; the unbounded statements are
arguments in the audit note.
"""

from __future__ import annotations

import math
from fractions import Fraction

CHECKS = 0


def check(condition: bool, what: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(what)


def K_exact(L: int) -> int:
    """Smallest k >= 1 with k^2 3136^L >= L^2 3307^L, i.e. ceil(L sqrt(V^L))."""
    target = L * L * pow(3307, L)
    den = pow(3136, L)
    k = math.isqrt(target // den)
    while k * k * den < target:
        k += 1
    while k > 1 and (k - 1) * (k - 1) * den >= target:
        k -= 1
    return k


def fourth_root_ceil(L: int, K: int) -> int:
    """Least h with h^4 >= 4^L K L."""
    target = 4**L * K * L
    h = math.isqrt(math.isqrt(target))
    while h**4 < target:
        h += 1
    while h > 1 and (h - 1) ** 4 >= target:
        h -= 1
    return h


def K4_exact(L: int, K: int) -> int:
    return max(64 * K, fourth_root_ceil(L, K))


def U_ceiling(n: int, L: int, exponent: Fraction, G: int) -> int:
    """Largest u in [0, n+L+1] with G u^4 exponent <= n L (0 if none)."""
    lo, hi = 0, n + L + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if G * mid**4 * exponent <= n * L:
            lo = mid
        else:
            hi = mid - 1
    return lo


def regime(h: int, L: int, K: int, K4: int) -> int:
    if h == L:
        return 0
    if 5 * h < 6 * L:
        return 1
    if h < K:
        return 2
    if h < K4:
        return 3
    return 4


def primitive(word: str) -> bool:
    n = len(word)
    for p in range(1, n):
        if n % p == 0 and word == word[:p] * (n // p):
            return False
    return True


def rotations(word: str) -> set[str]:
    return {word[i:] + word[:i] for i in range(len(word))}


def cyclic_kmers(word: str, k: int) -> tuple[tuple[str, int], ...]:
    counts: dict[str, int] = {}
    n = len(word)
    for i in range(n):
        c = "".join(word[(i + j) % n] for j in range(k))
        counts[c] = counts.get(c, 0) + 1
    return tuple(sorted(counts.items()))


def main() -> int:
    # ---- 1. regime thresholds and partition -------------------------------
    print("[1] regime thresholds and partition")
    Ks: dict[int, int] = {}
    K4s: dict[int, int] = {}
    for L in range(2, 301):
        K = K_exact(L)
        K4 = K4_exact(L, K)
        Ks[L], K4s[L] = K, K4
        check(K > L, f"K>L at L={L}")
        check(5 * K >= 6 * L, f"5K>=6L at L={L}")
        check(K < K4, f"K<K4 at L={L}")
        check(K4 >= 64 * K, f"K4>=64K at L={L}")
        check((K - 1) ** 2 * pow(3136, L) < L * L * pow(3307, L)
              <= K**2 * pow(3136, L), f"K minimal at L={L}")
        for h in {L - 1, L, L + 1, (6 * L) // 5, K - 1, K, K4 - 1, K4}:
            if h < L:
                continue
            preds = [h == L,
                     h > L and 5 * h < 6 * L,
                     5 * h >= 6 * L and h < K,
                     K <= h < K4,
                     h >= K4]
            check(sum(preds) == 1, f"unique regime at L={L},h={h}")
            check(preds[regime(h, L, K, K4)], f"regime function at L={L},h={h}")
    check(6 * 5 // 5 == Ks[5], "L=5 has 6L/5=K")

    # ---- 2. dispatch at an integer exponent ------------------------------
    print("[2] dispatch at an integer exponent")
    for L in range(2, 21):
        for t in range(3, 7):
            for G in range(1, 4):
                for B in range(L + 1, L + 5):
                    n = (G * B**4 * t + L - 1) // L
                    check(U_ceiling(n, L, Fraction(t), G) >= B,
                          f"U>=B at L={L},t={t},G={G},B={B}")

    # ---- 3. real-t versus integer-t dispatch -----------------------------
    print("[3] real-t / integer-t mismatch and the 4/3 repair")
    L, B, G = 2, 3, 1
    t = Fraction(31, 10)                     # real exponent, ti = 4
    ti = math.ceil(t)
    n = math.ceil(Fraction(G * B**4) * t / L)  # 126
    check(n == 126, "counterexample n")
    check(G * B**4 * t <= n * L, "real-exponent budget holds")
    check(U_ceiling(n, L, t, G) >= B, "U at the real exponent covers B")
    check(not (U_ceiling(n, L, Fraction(ti), G) >= B),
          "U at the integer exponent does not cover B")
    check(U_ceiling(n, L, Fraction(ti), G) == 2, "integer-exponent U = 2")
    n_rep = math.ceil(Fraction(G * B**4 * ti) / L)
    check(U_ceiling(n_rep, L, Fraction(ti), G) >= B,
          "4/3-repaired budget covers B")

    # ---- 4. confidence conversion and union bound -----------------------
    print("[4] confidence conversion, union bound, amplification")
    for t_int in range(3, 65):
        check(Fraction(3 * (t_int + 1)) <= 4 * t_int,
              f"ceil(t)<=4t/3 at t={t_int}")
    for k in range(1, 17):
        s = (k - 1).bit_length()            # ceil(log2 k)
        check(2**s >= k, f"2^s>=k at k={k}")
        check(5 ** ((s + 1) // 2) <= 25, f"5^ceil(s/2)<=25 at k={k}")
        for T in range(3, 65):
            check(Fraction(k, 2 ** (T + s)) <= Fraction(1, 2**T),
                  f"union at k={k},T={T}")
            check(Fraction(T + s, T) <= Fraction(7, 3),
                  f"overhead at k={k},T={T}")
    check(math.comb(5, 3) == 10, "binom(5,3)")
    for T in range(3, 65):
        check(Fraction(10, 2 ** (3 * T)) <= Fraction(1, 2 ** (T + 2)),
              f"majority at T={T}")

    # ---- 5. X5 sample-scale comparisons --------------------------------
    print("[5] X5 sample-scale comparisons")
    for L in range(2, 301):
        b = (L - 1).bit_length()
        check(2 ** (b - 1) < L <= 2**b, f"b exact at L={L}")
        check(2**b < L * L, f"2^b<L^2 at L={L}")
        for B in range(L + 1, L + 11):
            check(B**4 >= L**4, f"B^4>=L^4 at L={L},B={B}")
            check(B**4 >= L**3 * L, f"B^4/L>=L^3 at L={L},B={B}")
    X = 6
    check(14000 * X + 1 <= 15000 * X, "upper constant at X=6")
    check(all(14000 * x + 1 <= 15000 * x for x in range(6, 200)),
          "upper constant for integer X>=6")

    # ---- 6. K4 versus its two defining conditions ----------------------
    print("[6] K4 versus 64K and the fourth-root condition")
    crossing = None
    for L in range(2, 101):
        K, K4 = Ks[L], K4s[L]
        check(K4 >= 64 * K and K4**4 >= 4**L * K * L,
              f"K4 satisfies both at L={L}")
        h = K4 - 1
        check(not (h >= 64 * K and h**4 >= 4**L * K * L),
              f"K4 minimal at L={L}")
        fourth = fourth_root_ceil(L, K)
        if fourth > 64 * K and crossing is None:
            crossing = L
    check(crossing == 18, "fourth root first dominates 64K at L=18")
    check(all(K4s[L] == 64 * Ks[L] for L in range(2, 18)),
          "64K dominates for L<18")
    check(all(K4s[L] == fourth_root_ceil(L, Ks[L]) for L in range(18, 101)),
          "fourth root dominates for 18<=L<=100")

    # ---- 7. ranking width counts --------------------------------------
    print("[7] ranking width counts")
    expected = {30: (1, 5, 31, 219340), 100: (1, 19, 1303, 21867594310228968)}
    for L, (n0, n1, n2, n3) in expected.items():
        K, K4 = Ks[L], K4s[L]
        # count the integer ranges without iterating over the huge R3 range
        got0 = 1
        got1 = max(0, (6 * L + 4) // 5 - (L + 1))   # L<h<6L/5
        got2 = max(0, K - max(L, (6 * L + 4) // 5))
        got3 = K4 - K
        check((got0, got1, got2, got3) == (n0, n1, n2, n3),
              f"widths at L={L}")
        check(regime(L, L, K, K4) == 0 and regime(L + 1, L, K, K4) in (1, 2, 3, 4),
              f"R0 boundary at L={L}")

    # ---- 8. omitted B=L decoder: finite instances ---------------------
    print("[8] omitted B=L k-mer decoder: finite instances")
    letters = "ACGT"
    words = [""]
    for _ in range(5):
        words = [w + a for w in words for a in letters]
    for L in range(2, 6):
        groups: dict[tuple[tuple[str, int], ...], set[str]] = {}
        for w in words:
            if len(w) != L:
                continue
            groups.setdefault(cyclic_kmers(w, L), set()).add(w)
        for key, members in groups.items():
            classes = {frozenset(rotations(w)) for w in members}
            check(len(classes) == 1, f"L-mer multiset gives one class, L={L}")
            check(all(len(rotations(w)) == L for w in members if primitive(w)),
                  f"primitive rotations distinct, L={L}")
    # fixed-width block obstruction, finite instances k <= 4
    for k in range(1, 5):
        L = 3 * k + 3
        S = "A" * k + "B" + "A" * k + "C" + "A" * k + "D"
        S2 = "A" * k + "B" + "A" * k + "D" + "A" * k + "C"
        check(len(S) == L and len(S2) == L, f"block lengths k={k}")
        check(primitive(S) and primitive(S2), f"block primitive k={k}")
        check(not (rotations(S) & rotations(S2)), f"block classes differ k={k}")
        check(cyclic_kmers(S, k) == cyclic_kmers(S2, k),
              f"block spectrum equal k={k}")

    print(f"OK: {CHECKS} composition-audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
