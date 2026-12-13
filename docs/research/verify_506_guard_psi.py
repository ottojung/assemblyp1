#!/usr/bin/env python3
"""Exact finite checks for the Lean module Noisy5BLGuardPsi (#506).

Standard library and fractions.Fraction only; exact arithmetic; no
randomness and no floating point in any decision.  The checks are finite
evidence for the constants and identities of the module, not a substitute
for the kernel proofs.
"""

from fractions import Fraction
from itertools import product

DNA = range(4)
LAM = Fraction(14, 15)
M = lambda a, y: Fraction(59, 56) if a == y else Fraction(-1, 56)


def base_channel(x, y):
    return Fraction(19, 20) if x == y else Fraction(1, 60)


def read_channel(W, Y):
    out = Fraction(1)
    for x, y in zip(W, Y):
        out *= base_channel(x, y)
    return out


def window(S, L, rho):
    h = len(S)
    return [S[(rho + d) % h] for d in range(L)]


def noisy_law(S, L, Y):
    h = len(S)
    return sum(read_channel(window(S, L, r), Y) for r in range(h)) / h


def lag(S, t, a, b):
    h = len(S)
    return Fraction(sum(1 for i in range(h) if S[i] == a and S[(i + t) % h] == b), h)


def xi(Y, s, a, b):
    return M(a, Y[0]) * M(b, Y[len(Y) - s])


def ceil_log2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def count_a(reads, a):
    return sum(1 for x in reads if x == a)


def require(cond, name):
    if not cond:
        raise SystemExit(f"FAIL: {name}")


def main():
    # [A] exact constants
    for L in range(1, 9):
        require(Fraction(29 * L, 300) + 2 * Fraction(49 * L, 900)
                == Fraction(29 * L, 300) + Fraction(49 * L, 450), "[A] Theta")
        require(Fraction(171, 3600) + Fraction(49, 225) == Fraction(955, 3600),
                "[A] CV_cond")
        require(Fraction(955, 3600) <= Fraction(27, 100), "[A] 955/3600 <= 27/100")
    require(2 ** 29 >= 14 * 10 ** 6, "[A] 2^29 >= 14*10^6")
    require(2 ** 28 * 25 <= 2 ** 200, "[A] 2^28 * 25 <= 2^200")
    require(2 ** 44 * 5 ** 17 <= 2 ** 200, "[A] 2^44 * 5^17 <= 2^200")
    require(25 * 2 ** 200 <= 2 ** 205, "[A] 25*2^200 <= 2^205")
    require(5 * 2 ** 205 <= 2 ** 208, "[A] 5*2^205 <= 2^208")
    for L in range(1, 65):
        require(ceil_log2(L) == (L - 1).bit_length(), f"[A] ceilLog2 {L}")
    for L in range(1, 7):
        for g in product(DNA, repeat=L):
            total = sum(Fraction(19 * count_a(g, a), 400)
                        + Fraction(59 * (L - count_a(g, a)), 3600) for a in DNA)
            require(total == Fraction(29 * L, 300), f"[A] sum_Va L={L}")
            require(total == Fraction(29 * L, 300) + Fraction(49 * L, 450)
                    - Fraction(49 * L, 450), f"[A] sum_Va = Theta - 49L/450 L={L}")
    print("[ok] [A] exact guard constants (Theta, CV_cond, imports, ceilLog2, sum_Va)")

    # [B] Ustat = sum_a Vhat on small read tuples
    for L in (2, 3):
        for n in (2, 3, 5):
            reads = [tuple((i + j) % 4 for j in range(L)) for i in range(n)]
            xbar = [Fraction(sum(count_a(reads[i], a) for i in range(n)), n)
                    for a in DNA]
            vhat = [Fraction(1, n - 1) * sum((count_a(reads[i], a) - xbar[a]) ** 2
                                            for i in range(n)) for a in DNA]
            ustat = Fraction(1, n - 1) * sum(
                (count_a(reads[i], a) - xbar[a]) ** 2 for i in range(n) for a in DNA)
            require(ustat == sum(vhat), f"[B] Ustat L={L} n={n}")
            varhat = [Fraction(1, n) * sum((count_a(reads[i], a) - xbar[a]) ** 2
                                          for i in range(n)) for a in DNA]
            require(all(varhat[a] == Fraction(n - 1, n) * vhat[a] for a in DNA),
                    f"[B] Varhat = (n-1)/n Vhat L={L} n={n}")
    print("[ok] [B] Ustat = sum_a Vhat and Varhat = (n-1)/n Vhat on the checked tuples")

    # [C] the balanced consecutive partition
    for u in (3, 4, 7):
        G = 6 * u + 25
        require(G % 2 == 1, "[C] GQ odd")
        require(G // 2 + 1 == (G + 1) // 2, "[C] median rank")
        for n in list(range(1, 60)) + [10 ** 7, 10 ** 7 + 1, 2 ** 32 + 17]:
            starts = [j * n // G for j in range(G)]
            stops = [(j + 1) * n // G for j in range(G)]
            sizes = [stops[j] - starts[j] for j in range(G)]
            require(starts[0] == 0 and stops[-1] == n, f"[C] endpoints n={n}")
            require(all(stops[j] == starts[j + 1] for j in range(G - 1)),
                    f"[C] consecutive n={n}")
            if n <= 100000:
                flat = [i for j in range(G) for i in range(starts[j], stops[j])]
                require(flat == list(range(n)), f"[C] partition n={n}")
            require(max(sizes) - min(sizes) <= 1, f"[C] balanced n={n}")
            if n >= G:
                require(2 * G * min(sizes) >= n, f"[C] min size n={n}")
    print("[ok] [C] GQ odd and the consecutive groups are a balanced partition")

    # [D] median threshold form for odd G
    for u in (3, 5):
        G = 6 * u + 25
        lists = [tuple((i * i + j) % 3 for i in range(G)) for j in range(20)]
        lists += [tuple([0] * (G // 2 + 1) + [2] * (G // 2)),
                  tuple([2] * (G // 2) + [0] * (G // 2 + 1))]
        for vals in lists:
            srt = sorted(vals)
            for t in (0, 1, 2):
                require((srt[G // 2] <= t)
                        == (sum(1 for v in vals if v <= t) >= G // 2 + 1),
                        f"[D] median u={u} t={t}")
    print("[ok] [D] for odd G, median <= t iff at least (G+1)/2 groups are <= t")

    # [E] population mean identities (exact enumeration of the read law)
    for L in (2, 3):
        reads = list(product(DNA, repeat=L))
        for h in range(L, 2 * L):
            for S in product(range(2), repeat=h):  # binary genomes A,C
                for a in DNA:
                    mean = sum(noisy_law(S, L, Y) * Fraction(count_a(Y, a), L)
                               for Y in reads)
                    require(mean == LAM * Fraction(count_a(S, a), h) + Fraction(1, 60),
                            f"[E] E[Xbar_a/L] L={L} h={h}")
                for s in range(1, L):
                    for a in DNA:
                        for b in DNA:
                            mean = sum(noisy_law(S, L, Y) * xi(Y, s, a, b)
                                       for Y in reads)
                            require(mean == lag(S, L - s, a, b),
                                    f"[E] E[xi] L={L} h={h}")
                            require(lag(S, L - s, a, b) == lag(S, h - L + s, b, a),
                                    f"[E] R symmetry L={L} h={h}")
    print("[ok] [E] E[Xbar_a/L] = lambda p_a + 1/60, E[xi] = R_S(L-s;a,b) = R_S(h-L+s;b,a)")

    # [F] tail arithmetic
    for u in range(3, 61):
        require(Fraction(1, 2 ** (u + 2)) <= Fraction(1, 2 ** u), "[F] strong tail")
        require(Fraction(13, 16) <= 1 and Fraction(9, 16) <= 1, "[F] allocations")
        require(Fraction(5, 7) + Fraction(1, 2 ** (u + 2))
                <= Fraction(5, 7) + Fraction(1, 2 ** u), "[F] monotone")
    print("[ok] [F] 2^-(u+2) <= 2^-u and the 13/16, 9/16 allocations")

    print("OK: all guard-Psi checks passed")


if __name__ == "__main__":
    main()
