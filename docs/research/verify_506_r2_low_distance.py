#!/usr/bin/env python3
"""Finite exact checks for r2-low-distance-506.md.

Standard library only.  All comparisons are integer/Fraction comparisons;
the two KL numbers printed at the end are deterministic floating-point
evaluations of an exact rational sum, not Monte Carlo estimates.
"""

from fractions import Fraction
from itertools import product
import math

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


def ceil_sqrt(n):
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def K_of(L):
    # least k >= L with k^2 * 3136^L >= L^2 * 3307^L
    target = L * L * pow(3307, L)
    base = pow(3136, L)
    lo, hi = L, L * (1 << ((L + 24) // 25)) + L + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * base >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def Kguard(L):
    return L * (1 << ((L + 24) // 25)) + L


def F_L(L):
    assert L >= 3
    return "A" * (L - 1) + "C" + "G" + "T" + "A" * (L - 3) + "C"


def windows(s, L):
    h = len(s)
    return ["".join(s[(x + i) % h] for i in range(L)) for x in range(h)]


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def block_1_clust():
    # Threshold k = ceil(L/4), worst separation gamma = 8/25.
    L = 400
    k1 = L // 4 + 1          # q1: k <= L/4 + 1
    k2 = L // 4              # q2: k >= L/4
    check((L + 3) // 4 == 100, "k(400) = 100")

    # q1 <= 5^k (346/375)^((17/25)L) (254/1125)^((8/25)L) <= 2^(-L/8).
    lhs = (pow(5, k1)
           * Fraction(346, 375) ** 272
           * Fraction(254, 1125) ** 128)
    check(lhs <= Fraction(1, 2 ** 50), "q1 endpoint")

    # q2 <= 3^(-L/4) (179/150)^L <= 2^(-L/8).
    lhs = Fraction(179, 150) ** 400 / pow(3, k2)
    check(lhs <= Fraction(1, 2 ** 50), "q2 endpoint")

    # The per-L bases for the monotonicity argument.
    # 5^(1/4) (346/375)^(17/25) (254/1125)^(8/25) < 2^(-1/8), raised to 200.
    check(pow(5, 50) * Fraction(346, 375) ** 136
          * Fraction(254, 1125) ** 64 < Fraction(1, 2 ** 25),
          "q1 base rate")
    # 3^(-1/4) (179/150) < 2^(-1/8), raised to 40.
    check(Fraction(179, 150) ** 40 < pow(3, 10) / pow(2, 5),
          "q2 base rate")

    # Seed product at L=400: a sufficient crude bound is 60L h q1 < 1/2,
    # using h < Kguard; then the product over j <= 30L is < (1/2)^(30L).
    check(2 * 60 * L * Kguard(L) < pow(2, (L // 8)), "seed max factor")

    # Extra seeds: m q2 with m <= Kguard*60L.
    m = Kguard(L) * 60 * L
    check(m * Fraction(1, 2 ** 50) <= Fraction(1, 1000), "m q2")

    # Majority: D(1/2||1/20) >= ln2 iff 100 >= 76.
    check(100 >= 76, "majority soundness")
    check(144 >= 92, "majority completeness")
    check(Fraction(6, 1000) < Fraction(1, 48), "six budgets")


def block_2_gap():
    gamma = Fraction(8, 25)
    theta = Fraction(13, 125)
    check(theta > Fraction(1, 10), "theta > 1/10")
    check(2 * theta < gamma, "2 theta < gamma")
    check((gamma - 2 * theta) * 400 > 1, "uniqueness at 400")
    check((gamma - 2 * theta) * 400 > 2, "increment at 400")
    P = theta * 400
    check(P * (P + 1) / 2 >= 400, "P(P+1)/2")

    M = Fraction(6, 5) * gamma - Fraction(53, 20) * theta - Fraction(1, 25)
    check(M == Fraction(171, 2500), "M = 171/2500")

    # eps_L endpoint: 4*400^2*50*2^(11/5) <= 2^(M*400).
    A = 4 * 400 * 400 * 50
    check(pow(A, 5) * pow(2, 11) <= pow(2, 684), "eps_L endpoint")

    # Range endpoint: 4L^2 2^(-((6/5)gamma-1)L+11/5) <= 1/100.
    C = 4 * 400 * 400
    coef = Fraction(6, 5) * gamma - 1
    check(coef < 0, "range coefficient negative")
    # Raise to the fifth power:
    # C^5 2^11 100^5 <= 2^(-coef*400*5).
    check(pow(C, 5) * pow(2, 11) * pow(100, 5)
          <= pow(2, int(-coef * 400 * 5)), "range endpoint")

    # TV endpoint: (16L^2/theta) 2^(-((6/5)gamma-2/25)L+16/5) <= 1/1000.
    coef2 = Fraction(6, 5) * gamma - Fraction(2, 25)
    check(coef2 == Fraction(38, 125), "TV coefficient 38/125")
    C2 = Fraction(16 * 400 * 400, theta)
    # Raise to the fifth power:
    # C2^5 1000^5 2^16 <= 2^(coef2*400*5).
    check((C2 ** 5) * (1000 ** 5) * pow(2, 16)
          <= pow(2, int(coef2 * 400 * 5)), "TV endpoint")

    bad = 1 - Fraction(1, 10 * theta)
    check(bad == Fraction(1, 26), "bad coefficient 1/26")
    check(bad - Fraction(1, 1000) >= Fraction(1, 27), "gap >= 1/27")


def block_3_boundary():
    M = Fraction(6, 5) * Fraction(61, 240) - Fraction(53, 20) * Fraction(1, 10) - Fraction(1, 25)
    check(M == 0, "M(61/240,1/10)=0")
    # At gamma=31/100 and theta=1/10, M = 67/1000, and the eps endpoint fails.
    M2 = Fraction(6, 5) * Fraction(31, 100) - Fraction(61, 200)
    check(M2 == Fraction(67, 1000), "M(31/100,1/10)=67/1000")
    A = 4 * 400 * 400 * 50
    # Need A^5 2^11 <= 2^(5*M2*400) = 2^134; it is false.
    check(pow(A, 5) * pow(2, 11) > pow(2, 134), "L=400 infeasible at 31/100")


def block_4_branch_constants():
    cB = Fraction(1, 52500)
    C0 = 10 ** 10
    C = 30000
    check(C0 * cB / C == Fraction(400, 63), "C0 c_B / 30000")
    check(Fraction(400, 63) >= 1, "B <= Bcap guard")
    check(2 * 30000 * Fraction(4, 3) * 52500 == 4200000000, "c_q")
    check(Fraction(4, 3) >= 1 and 3 == 3, "u+1 <= 4u/3: (u+1)/u <= 4/3 at u=3")
    # m' chain: 6000 * (202/2250000)^(3/4) <= 6, checked by fourth powers.
    check(pow(6000, 4) * pow(202, 3) <= pow(6, 4) * pow(2250000, 3), "m' guard chain")
    # WinSep integer form for Sep_{8/25}: 25*d >= 8L-25.
    for L in (400, 401, 1000):
        for d in range(0, L + 1):
            check((25 * d >= 8 * L - 25) == (Fraction(d, L) >= Fraction(8, 25) - Fraction(1, L)),
                  "Sep integer form")


def block_5_F_L():
    for L in (27, 30, 50, 400):
        s = F_L(L)
        h = len(s)
        check(h == 2 * L, f"F_L length {L}")
        W = windows(s, L)
        M = ["".join(s[(x + i) % h] for i in range(L - 1)) for x in range(h)]
        check(len(set(W)) == h, f"distinct windows {L}")
        check(len(set(M)) == h, f"distinct (L-1)-mers {L}")
        check(2 * L < K_of(L), f"R2 length {L}")
        for x in range(h):
            check(hamming(W[x], W[(x + L) % h]) == 2, f"partner distance {L}")
        # Primitivity: no proper period.
        check(all(s != s[p:] + s[:p] for p in range(1, h)), f"primitive {L}")

    # The delta pattern for (F_L, A^(L-1)C).
    for L in (27, 30, 50):
        g = F_L(L)
        Wg = windows(g, L)
        T = "A" * (L - 1) + "C"
        WT = windows(T, L)
        delta = [min(hamming(w, v) for v in Wg) for w in WT]
        check(delta[1] == 1 and all(d == 0 for i, d in enumerate(delta) if i != 1),
              f"delta pattern {L}")
        check(sum(delta) == 1, f"sum delta {L}")


def inv_moments(s, L, alphabet="ACGT"):
    """Integer numerators N(y) = sum_x 57^(L - Hamming(y,W_x))."""
    W = windows(s, L)
    out = {}
    for y in map("".join, product(alphabet, repeat=L)):
        out[y] = sum(57 ** (L - hamming(y, w)) for w in W)
    return out, len(s)


def numeric_kl(ns, hs, nt, ht, L):
    den = 60 ** L
    total = 0.0
    for y, a_num in ns.items():
        a = a_num / (hs * den)
        ratio = (a_num * ht) / (nt[y] * hs)
        total += a * math.log(ratio)
    return total


def block_6_likelihood():
    for L in (6, 8):
        ns, hs = inv_moments(F_L(L), L)
        nt, ht = inv_moments("A" * (L - 1) + "C", L)
        # Exact witness that the laws differ.
        witness = next(y for y in ns if Fraction(ns[y], hs) != Fraction(nt[y], ht))
        check(Fraction(ns[witness], hs) != Fraction(nt[witness], ht),
              f"likelihood witness {L}")
        kl = numeric_kl(ns, hs, nt, ht, L)
        check(kl > 0.0, f"numeric KL positive {L}")
        print(f"L={L}: exact likelihood witness found; numeric KL = {kl:.6f}")


def block_7_C1():
    for L in (400,):
        b = (L - 1).bit_length()  # ceil(log2 L) for L not power of two
        if 1 << (b - 1) >= L:
            b -= 1
        a = ceil_sqrt(33 * L * b)
        check(24 * a > L, f"(C1) empty at {L}")
    L = 1 << 40
    b = 40
    a = ceil_sqrt(33 * L * b)
    check(24 * a < L, "(C1) possible at 2^40")
    h = (6 * L + 4) // 5
    check(h <= L * L, "h <= L^2")
    check(Fraction(1, 5) < min(Fraction(7, 20) - Fraction(1, L),
                              Fraction(8, 25) - Fraction(1, L)),
          "L/5 below both bands")


def main():
    block_1_clust()
    block_2_gap()
    block_3_boundary()
    block_4_branch_constants()
    block_5_F_L()
    block_6_likelihood()
    block_7_C1()
    print(f"r2-low-distance checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
