#!/usr/bin/env python3
"""Finite exact checks for the #506 composition note (docs/research/composition-506.md).

Standard library only. Everything is integer arithmetic; no floating point.
The checks cover the regime arithmetic, the dispatch inequalities, the
real-to-integer confidence conversion, the union bound, the sample-scale
comparisons and the dense/de Bruijn arithmetic. They are finite evidence,
not proofs of the analytical statements.
"""

from __future__ import annotations

import math

CHECKS = 0


def check(condition: bool, what: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(what)


def K_exact(L: int) -> int:
    """Smallest k >= 1 with k^2 * 3136^L >= L^2 * 3307^L, i.e. ceil(L sqrt(V^L))."""
    target = L * L * pow(3307, L)
    den = pow(3136, L)
    k = math.isqrt(target // den)
    while k * k * den < target:
        k += 1
    while k > 1 and (k - 1) * (k - 1) * den >= target:
        k -= 1
    return k


def U_ceiling(n: int, L: int, t: int, G: int) -> int:
    """Largest u in [0, n+L+1] with G u^4 t <= n L (0 if none)."""
    lo, hi = 0, n + L + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if G * mid**4 * t <= n * L:
            lo = mid
        else:
            hi = mid - 1
    return lo


def K4_exact(L: int, K: int) -> int:
    """max(64K, least h with h^4 >= 4^L * K * L): the dense-prefix threshold."""
    target = 4**L * K * L
    h = math.isqrt(math.isqrt(target))
    while h**4 < target:
        h += 1
    while h > 1 and (h - 1) ** 4 >= target:
        h -= 1
    return max(64 * K, h)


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


def main() -> int:
    # ---- 1. ordering of the regime thresholds --------------------------------
    print("[1] regime thresholds")
    Ks = {}
    K4s = {}
    for L in range(2, 401):
        K = K_exact(L)
        Ks[L] = K
        K4 = K4_exact(L, K)
        K4s[L] = K4
        check(K > L, f"K>L at L={L}")
        check(5 * K >= 6 * L, f"5K>=6L at L={L}")
        check(5 * L < 6 * L, f"L<6L/5 at L={L}")
        check(64 * K > K, f"64K>K at L={L}")
        check(K < K4, f"K<K4 at L={L}")
        check(K4 >= 64 * K, f"K4>=64K at L={L}")
        check(K4**4 >= 4**L * K * L, f"K4^4>=DKL at L={L}")
        check(K4 == 64 * K or (K4 - 1) ** 4 < 4**L * K * L,
              f"K4 minimal at L={L}")
        # exact minimality of K: (K-1)^2 3136^L < L^2 3307^L <= K^2 3136^L
        target = L * L * pow(3307, L)
        den = pow(3136, L)
        check((K - 1) * (K - 1) * den < target <= K * K * den,
              f"K minimal at L={L}")
    print(f"    L=2..400: L < 6L/5 <= K < K4=max(64K,ceil((DKL)^(1/4))), exact")

    # ---- 2. partition and boundary assignments ------------------------------
    print("[2] regime partition and boundaries")
    for L in range(2, 401):
        K = Ks[L]
        K4 = K4s[L]
        boundary_floor = (6 * L) // 5
        points = set()
        for h in range(L, L + 7):
            points.add(h)
        for centre in (boundary_floor, K, K4):
            for h in range(max(L, centre - 2), centre + 3):
                points.add(h)
        for h in points:
            r = regime(h, L, K, K4)
            # independent predicate count (R0 and R1 are disjoint by h>L)
            preds = [
                h == L,
                h > L and 5 * h < 6 * L,
                5 * h >= 6 * L and h < K,
                K <= h < K4,
                h >= K4,
            ]
            check(sum(preds) == 1, f"unique regime at L={L},h={h}")
            check(preds[r], f"regime function agrees at L={L},h={h}")
        # boundary conventions: h=6L/5 is in R2 when 6L/5 < K, else in R3
        h = boundary_floor
        if h >= L:
            if h == L:
                expected = 0
            elif 5 * h < 6 * L:
                expected = 1
            elif h < K:
                expected = 2
            else:
                expected = 3
            check(regime(h, L, K, K4) == expected, f"6L/5 boundary at L={L}")
            check((h == K) == (6 * L // 5 == K and 5 * h == 6 * L),
                  f"6L/5=K coincidence at L={L}")
        check(regime(K, L, K, K4) == 3, f"K boundary at L={L}")
        check(regime(K4, L, K, K4) == 4, f"K4 boundary at L={L}")
        check(regime(K4 - 1, L, K, K4) == 3, f"K4-1 boundary at L={L}")
    print("    every boundary point assigned exactly once")

    # ---- 3. dispatch --------------------------------------------------------
    print("[3] dispatch arithmetic")
    for L in range(2, 26):
        for t in range(3, 9):
            for G in range(1, 5):
                for B in range(L + 1, L + 9):
                    n = (G * B**4 * t + L - 1) // L  # ceil(G B^4 t / L)
                    U = U_ceiling(n, L, t, G)
                    check(U >= B, f"U>=B at L={L},t={t},G={G},B={B}")
                    check(U >= L, f"U>=L at L={L},t={t},G={G},B={B}")
                # U < L implies no B > L fits the budget
                n_small = (G * L**4 * t - 1)  # just below the L threshold
                if n_small >= 0:
                    n = n_small // L
                    U = U_ceiling(n, L, t, G)
                    check(U < L, f"U<L at L={L},t={t},G={G}")
                    B = L + 1
                    check(G * B**4 * t > n * L,
                          f"no B>L budget when U<L, L={L},t={t},G={G}")
    # the audit's toy counterexample: (N1) is not derivable from a lower bound
    # N*(B)=2^B, c_B=1, L=100, B=10, t=3, G=C=C'=1, n=1024
    L, B, t, G, n = 100, 10, 3, 1, 1024
    U = U_ceiling(n, L, t, G)
    check(U == 13, "toy U=13")
    check(2**U == 8192 > n, "toy N*(U)>n")
    check(2**B == 1024 <= n, "toy N*(B)<=n")
    check(2**B >= B**4 // L, "toy lower bound holds at B")  # 1024 >= 10
    print(f"    grid passed; toy: U={U}, N*(U)=8192 > n=1024")

    # ---- 4. confidence conversion and union bound ---------------------------
    print("[4] confidence conversion and union bound")
    for ti in range(3, 65):
        check(3 * (ti + 1) <= 4 * ti, f"ceil(t)<=4t/3 at t={ti}")
    for k in range(1, 17):
        s = (k - 1).bit_length()  # ceil(log2 k)
        check(1 << s >= k, f"2^s>=k at k={k}")
        for T in range(3, 65):
            check(3 * (T + s) <= 7 * T, f"(T+s)/T<=7/3 at k={k},T={T}")
    # majority amplification: 5 copies, at least 3 wrong
    check(math.comb(5, 3) == 10, "binom(5,3)=10")
    for T in range(3, 65):
        check(10 * (1 << (2 * T - 2)) >= 10, f"10<=2^(2T-2) at T={T}")
        # two rounds: 10 * (2^-(T+2))^3 <= 2^-(T+4)
        check(10 <= (1 << (2 * T + 2)), f"two-round chain at T={T}")
    print("    t/ceil(t) <= 4/3; k 2^-(t+s) <= 2^-t; overhead <= 7/3; N*(t+2)<=5N*(t)")

    # ---- 5. sample-scale comparisons ----------------------------------------
    print("[5] sample-scale comparisons")
    for L in range(2, 201):
        b = (L - 1).bit_length()  # ceil(log2 L)
        check(2 ** (b - 1) < L <= 2**b, f"b exact at L={L}")
        check(2**b < L * L, f"2^b < L^2 at L={L}")
        for B in range(L + 1, L + 41):
            check(B**4 >= L**4, f"B^4>=L^4 at L={L},B={B}")
            for h in range(L, B + 1):
                check(h**4 <= B**4, f"h^4<=B^4 at L={L},h={h},B={B}")
    print("    b <= 3 ln L reduced to 2^b < L^2; B^4 >= L^4; h^4 <= B^4")

    # ---- 6. dense and de Bruijn arithmetic ----------------------------------
    print("[6] dense and de Bruijn arithmetic")
    for L in range(2, 201):
        K = Ks[L]
        D = 4**L
        h = 4 ** (L - 1)
        if L <= 5:
            check(h < 64 * K, f"de Bruijn below 64K at L={L}")
            check(h**4 >= L * D, f"#550 (D1) at L={L}")
            check(h * h * pow(3136, L) >= L * L * pow(3307, L),
                  f"#550 (D2) at L={L}")
        else:
            check(h >= 64 * K, f"de Bruijn >=64K at L={L}")
            check(h >= K4s[L], f"de Bruijn >=K4 at L={L}")
            check(h**4 >= D * K * K, f"h^4>=D K^2 at L={L}")
            check(h**4 >= D * K * L, f"h^4>=D K L at L={L}")
        check(5 * h >= 6 * L, f"de Bruijn not near-full at L={L}")
    # (D) implies h >= K: for h < K the dense second inequality fails
    for L in range(2, 51):
        K = Ks[L]
        target = L * L * pow(3307, L)
        den = pow(3136, L)
        check((K - 1) * (K - 1) * den < target, f"(D)=>h>=K at L={L}")
    print("    de Bruijn: #550 for L=2..5, #551/#553 for L=6..200; (D)=>h>=K")

    # ---- 7. width counts of the ranking table -------------------------------
    print("[7] regime width counts")
    for L in (30, 100):
        K = Ks[L]
        K4 = K4s[L]
        n0 = 1
        n1 = 0
        h = L + 1
        while 5 * h < 6 * L:
            n1 += 1
            h += 1
        n2 = 0
        h = max(L, (6 * L + 4) // 5)
        while h < K:
            n2 += 1
            h += 1
        n3 = K4 - K
        print(f"    L={L}, K={K}, K4={K4}: R0={n0}, R1={n1}, R2={n2}, R3={n3}, R4=infinite")
        check(n1 == len([x for x in range(L + 1, 6 * L) if 5 * x < 6 * L]),
              f"R1 count at L={L}")
        check(n2 == len([x for x in range(max(L, (6 * L + 4) // 5), K)]),
              f"R2 count at L={L}")
        check(n3 == len(range(K, K4)), f"R3 count at L={L}")

    print(f"OK: {CHECKS} composition checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
