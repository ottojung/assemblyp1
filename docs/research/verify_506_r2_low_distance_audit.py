#!/usr/bin/env python3
"""Independent finite checks for r2-low-distance-audit-506.md.

Standard library only.  Imports neither the audited verifier
(verify_506_r2_low_distance.py) nor any other shipped verifier.  Every
comparison is an integer/Fraction comparison; there is no Monte Carlo and
no floating-point decision (the only float use is an optional printed
diagnostic).

The checks are grouped by the packet items:
  A  the gap constants of Theorem 4.1 (gamma = 8/25, theta = 13/125);
  B  the 61/240 boundary (Proposition 4.3) and the L = 400 endpoint
     (Proposition 4.4);
  C  the B_gamma2 constants and the probability steps of Theorem 4.2;
  D  the Clust seed tails and the pruning-budget finding;
  E  the F_L family at L = 27, 30, 50, 400;
  F  the (C1) arithmetic;
  G  the integer separation forms.
"""

from fractions import Fraction
import math

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


# ---------------------------------------------------------------- helpers
def ceil_sqrt(n):
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def K_of(L):
    """Least k >= L with k^2 * 3136^L >= L^2 * 3307^L (K = ceil(L sqrt(V^L)))."""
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
    return "A" * (L - 1) + "C" + "G" + "T" + "A" * (L - 3) + "C"


_CODE = {"A": 0, "C": 1, "G": 2, "T": 3}


def encode(s):
    v = 0
    for ch in s:
        v = (v << 2) | _CODE[ch]
    return v


def window_ints(s, L):
    h = len(s)
    s2 = s + s
    return [encode(s2[x:x + L]) for x in range(h)]


def windows(s, L):
    h = len(s)
    return ["".join(s[(x + i) % h] for i in range(L)) for x in range(h)]


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


# ------------------------------------------------- A. gap constants
def block_A_gap():
    L = 400
    gamma = Fraction(8, 25)
    theta = Fraction(13, 125)

    # theta > 1/10 is exactly the bad-index positivity condition.
    check(theta > Fraction(1, 10), "theta > 1/10")
    check(1 - Fraction(1, 10 * theta) == Fraction(1, 26), "bad coefficient 1/26")
    check(2 * theta < gamma, "2 theta < gamma")

    # Uniqueness / increment at L = 400.  The note displays ">= 44"; the exact
    # value is 219/5 = 43.8, still positive.
    margin = (gamma - 2 * theta) * L - 1
    check(margin == Fraction(219, 5), "exact uniqueness margin 219/5")
    check(margin > 0, "uniqueness margin positive")
    check(not (margin >= 44), "the displayed '>= 44' is false")
    check(2 * theta * L + 1 < gamma * L - 1, "increment at 400")

    # P(P+1)/2 >= L at P = theta L.
    P = theta * L
    check(P * (P + 1) / 2 >= L, "P(P+1)/2 >= L")
    check(theta * theta * L + theta >= 2, "theta^2 L + theta >= 2")

    M = Fraction(6, 5) * gamma - Fraction(53, 20) * theta - Fraction(1, 25)
    check(M == Fraction(171, 2500), "M = 171/2500")

    # eps_L endpoint: 4L^2 2^(11/5) <= 2^(M L).  Exact integer form after
    # raising to the fifth power twice: (4L^2)^25 2^55 <= 2^(25 M L).
    A = 4 * L * L * 50                      # 4L^2 * 50 (the 1/50 target)
    check(25 * M * L == 684, "25 M L = 684")
    check(pow(A, 25) * pow(2, 55) <= pow(2, 684), "eps_L endpoint (correct form)")
    # The audited verifier checks A^5 2^11 <= 2^684 instead, which is much
    # weaker: it is the fifth root of the needed inequality.
    check(pow(A, 5) * pow(2, 11) <= pow(2, 684), "audited eps check is weaker")

    # Range endpoint: 4L^2 2^(-[(6/5)gamma - 1/25]L + 11/5) <= 1/100.
    C = 4 * L * L
    coef_range = Fraction(6, 5) * gamma - Fraction(1, 25)
    check(coef_range == Fraction(43, 125), "range coefficient 43/125")
    coef_note = Fraction(6, 5) * gamma - Fraction(2, 25)
    check(coef_note == Fraction(38, 125), "note range coefficient 38/125")
    # Fifth-power forms: C^5 2^11 100^5 <= 2^(5 coef L).
    check(pow(C, 5) * pow(2, 11) * pow(100, 5) <= pow(2, 688),
          "range endpoint at 43/125")
    check(pow(C, 5) * pow(2, 11) * pow(100, 5) <= pow(2, 608),
          "range endpoint at the note's 38/125")

    # TV endpoint: (16L^2/theta) 2^(-(38/125)L + 16/5) <= 1/1000.
    C2 = Fraction(16 * L * L, theta)
    check((C2 ** 5) * (1000 ** 5) * pow(2, 16) <= pow(2, 608), "TV endpoint")

    # The assembly's final coefficient.
    check(Fraction(1, 26) - Fraction(1, 1000) >= Fraction(1, 27), "gap >= 1/27")
    check(Fraction(14, 15) - Fraction(1, 50) >= Fraction(1, 26),
          "good coefficient dominates 1/26")


# ------------------------------------------- B. 61/240 boundary
def block_B_boundary():
    L = 400
    gamma0 = Fraction(61, 240)
    M = (Fraction(6, 5) * gamma0 - Fraction(53, 20) * Fraction(1, 10)
         - Fraction(1, 25))
    check(M == 0, "M(61/240,1/10) = 0")

    # theta > 1/10 and M > 0 force gamma > 61/240.
    check(Fraction(53, 200) + Fraction(1, 25) == Fraction(61, 200),
          "(53/20)(1/10) + 1/25 = 61/200")
    check(Fraction(6, 5) * gamma0 == Fraction(61, 200), "(6/5)(61/240) = 61/200")

    # Proposition 4.4: at gamma = 31/100 the eps endpoint fails for every
    # theta > 1/10, since M <= M(31/100,1/10).
    M2 = Fraction(6, 5) * Fraction(31, 100) - Fraction(61, 200)
    check(M2 == Fraction(67, 1000), "M(31/100,1/10) = 67/1000")
    A = 4 * L * L * 50
    check(pow(A, 5) * pow(2, 11) > pow(2, 134), "L=400 endpoint fails at 31/100")

    # gamma = 8/25 is above the failure interval: the endpoint holds there.
    check(Fraction(8, 25) > Fraction(31, 100), "8/25 > 31/100")


# ------------------------------------- C. B_gamma2 constants and errors
def block_C_branch():
    cB = Fraction(1, 52500)
    C0 = 10 ** 10
    C = 30000
    check(C0 * cB / C == Fraction(400, 63), "C0 c_B / 30000 = 400/63")
    check(Fraction(400, 63) >= 1, "B <= Bcap under the promise")

    # N_q <= 2*30000*B^4(u+1)/L <= 80000 B^4 u/L <= 4200000000 N*.
    check(2 * 30000 * Fraction(4, 3) * 52500 == 4200000000, "c_q = 4.2e9")
    for u in range(3, 65):
        check(Fraction(u + 1, u) <= Fraction(4, 3), "u+1 <= 4u/3")

    # m' guard chain: 6000 (202/2250000)^(3/4) <= 6.
    check(pow(6000, 4) * pow(202, 3) <= pow(6, 4) * pow(2250000, 3),
          "m' guard chain")

    # P-sound purity step.
    check(Fraction(1, 60) + Fraction(1, 256) < Fraction(1, 20),
          "1/60 + 1/256 < 1/20")
    # exp(-6000/1458) <= 1/60, from e^x >= (1+x/n)^n at x = 6000/1458,
    # n = 500: (245/243)^500 >= 60.
    check(pow(245, 500) >= 60 * pow(243, 500), "e^(6000/1458) >= 60")
    # 3 tau margin at |S| >= L: 656100 |S|^2 / L <= 6000 |S|^3 / L iff
    # |S| >= 656100/6000 = 109.35; the benchmark has |S| >= 400.
    check(Fraction(656100, 6000) < 400, "3 tau margin holds for |S| >= 400")

    # Majority amplification: D(1/2 || p) >= ln 2.
    check(100 >= 76, "D(1/2||1/20) >= ln2")
    check(144 >= 92, "D(1/2||1/24) >= ln2")
    for u in range(3, 65):
        check(pow(12, u + 1) >= pow(4, u), "(2 sqrt(1/48))^(u+1) <= 2^-u")
        check(pow(6, u + 1) >= pow(4, u), "(2 sqrt(1/24))^(u+1) <= 2^-u")


# ------------------------------- D. Clust seed tails and pruning budget
def block_D_clust():
    L = 400
    # q1 at gamma = 8/25, k = L/4 + 1 (the note's conservative k).
    q1 = (pow(5, 101) * Fraction(346, 375) ** 272
          * Fraction(254, 1125) ** 128)
    check(q1 <= Fraction(1, 2 ** 50), "q1 <= 2^-L/8")
    # q2 at k = L/4.
    q2 = Fraction(179, 150) ** 400 / pow(3, 100)
    check(q2 <= Fraction(1, 2 ** 50), "q2 <= 2^-L/8")

    # Per-L bases for the monotonicity claims.
    check(pow(5, 50) * Fraction(346, 375) ** 136
          * Fraction(254, 1125) ** 64 < Fraction(1, 2 ** 25),
          "q1 base rate < 2^(-1/8)")
    check(Fraction(179, 150) ** 40 < pow(3, 10) / pow(2, 5),
          "q2 base rate < 2^(-1/8)")

    # Pruning-budget finding.  With h < Kguard, m <= Kguard*60L and the
    # note's *proved* q1 <= 2^-L/8, the repaired Markov bound on the
    # first-pass misassignment count E M <= m h q1 does NOT reach
    # 15L/1000 = 6 at L = 400.
    Kg = Kguard(L)
    m = Kg * 60 * L
    check(Fraction(m * Kg, 2 ** 50) > 6,
          "m h 2^-50 > 15L/1000 (note's q1 is insufficient)")
    # The Markov bound computed above is q1 <= 2^-71 (about 2^-71.89).
    check(q1 <= Fraction(1, 2 ** 71), "q1 <= 2^-71")
    check(m * Kg * q1 < Fraction(1, 100), "m h q1 < 1/100 (sharp tail)")
    check(m * q2 < Fraction(1, 1000), "m q2 < 1/1000")

    # R2 membership of F_L at L = 400.
    check(2 * L < K_of(L), "2L < K(400)")


# ------------------------------------------------- E. the F_L family
def block_E_F_L():
    for L in (27, 30, 50, 400):
        s = F_L(L)
        h = len(s)
        check(h == 2 * L, "F_L length 2L")
        W = windows(s, L)
        M = ["".join(s[(x + i) % h] for i in range(L - 1)) for x in range(h)]
        check(len(set(W)) == h, "F_L windows distinct")
        check(len(set(M)) == h, "F_L (L-1)-mers distinct")
        check(2 * L < K_of(L), "F_L in R2")
        for x in range(h):
            check(hamming(W[x], W[(x + L) % h]) == 2, "partner distance 2")
        check(all(s != s[p:] + s[:p] for p in range(1, h)), "F_L primitive")

    # delta sequence against T = A^(L-1)C, including L = 400.
    for L in (27, 30, 50, 400):
        g = F_L(L)
        Wg = window_ints(g, L)
        WT = window_ints("A" * (L - 1) + "C", L)
        delta = [min((w ^ v).bit_count() for v in Wg) for w in WT]
        check(delta[1] == 1, "delta_1 = 1")
        check(all(d == 0 for i, d in enumerate(delta) if i != 1), "delta_z = 0, z != 1")
        check(sum(delta) == 1, "sum delta = 1")

    # Every final separation check rejects F_L (dmin <= 2) at L = 400.
    L = 400
    d = 2
    check(not (25 * d >= 8 * L - 25), "Sep_{8/25} rejects F_L")
    check(not (20 * d >= 7 * L - 20), "Sep_{7/20} rejects F_L")
    check(not (5 * d >= 2 * L - 5), "WinSep rejects F_L")


# ------------------------------------------------- F. (C1) arithmetic
def block_F_C1():
    L = 400
    b = (L - 1).bit_length()
    if 1 << (b - 1) >= L:
        b -= 1
    a = ceil_sqrt(33 * L * b)
    check(b == 9, "ceil(log2 400) = 9")
    check(a == 345, "a(400) = 345")
    check(24 * a > L, "(C1) empty at L = 400")

    L = 1 << 40
    b = 40
    a = ceil_sqrt(33 * L * b)
    check(24 * a < L, "(C1) possible at 2^40")
    h = (6 * L + 4) // 5
    check(h <= L * L, "ceil(6L/5) <= L^2")
    check(Fraction(1, 5) < min(Fraction(7, 20) - Fraction(1, L),
                              Fraction(8, 25) - Fraction(1, L)),
          "L/5 below both bands")


# --------------------------------------- G. integer separation forms
def block_G_separation():
    for L in (400, 401, 1000):
        for d in range(0, L + 1):
            check((25 * d >= 8 * L - 25)
                  == (Fraction(d, L) >= Fraction(8, 25) - Fraction(1, L)),
                  "Sep_{8/25} integer form")
            check((20 * d >= 7 * L - 20)
                  == (Fraction(d, L) >= Fraction(7, 20) - Fraction(1, L)),
                  "Sep_{7/20} integer form")


def main():
    block_A_gap()
    block_B_boundary()
    block_C_branch()
    block_D_clust()
    block_E_F_L()
    block_F_C1()
    block_G_separation()
    print(f"r2-low-distance audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
