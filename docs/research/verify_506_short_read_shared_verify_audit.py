#!/usr/bin/env python3
"""Finite exact checks for the independent audit of short-read-shared-verify-506.md (#506).

Standard library only. Exact integers and Fractions; a rigorous rational
bracket for ln 2. No floating point, no Monte Carlo, and no import of the
audited verifier or any other shipped verifier: every quantity is
recomputed here from its definition.

The script checks finite arithmetic and small instances only; the
analytical statements are re-derived in short-read-shared-verify-audit-506.md.
"""
import sys
from fractions import Fraction
from itertools import product
from collections import Counter

CHECKS = 0
ALPHABET = "ACGT"
V = Fraction(3307, 3136)
CU = 2 ** 13
C0 = 2 ** 4096
CB = Fraction(1, 52500)
CE = Fraction(1, 10 ** 8)


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- ln 2
def ln2_bracket(terms=80):
    """Rigorous rational bracket for ln 2 = 2 atanh(1/3).

    atanh(x) = sum_{k>=0} x^{2k+1}/(2k+1); for 0 < x < 1 the tail after m
    terms is at most x^{2m+3}/(2m+3)/(1-x^2)."""
    x = Fraction(1, 3)
    lo = Fraction(0)
    for k in range(terms):
        lo += x ** (2 * k + 1) / (2 * k + 1)
    tail = x ** (2 * terms + 1) / (2 * terms + 1) / (1 - x * x)
    return 2 * lo, 2 * (lo + tail)


LN2_LO, LN2_HI = ln2_bracket()


# ---------------------------------------------------------------- K, K4
def Kexact(L):
    """ceil(L sqrt(V^L)) = least k with k^2 3136^L >= L^2 3307^L."""
    target = L * L * 3307 ** L
    lo, hi = L, 2 * L + 10
    while hi * hi * 3136 ** L < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * 3136 ** L >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def floor4(x):
    """Exact floor of the fourth root of a nonnegative integer."""
    if x <= 0:
        return 0
    from math import isqrt
    r = isqrt(isqrt(x))
    while (r + 1) ** 4 <= x:
        r += 1
    while r ** 4 > x:
        r -= 1
    return r


def ceil4(x):
    r = floor4(x)
    return r if r ** 4 == x else r + 1


def K4(L):
    k = Kexact(L)
    return max(64 * k, ceil4(4 ** L * k * L))


def A2(L, u):
    return 2 ** 13 * (u + K4(L) + L + 1)


# ---------------------------------------------------------------- block A
def blockA():
    check(Fraction(693147, 1000000) < LN2_LO < LN2_HI
          < Fraction(693148, 1000000), "ln2 bracket location")
    check(LN2_HI - LN2_LO < Fraction(1, 10 ** 12), "ln2 bracket width")
    print("block A passed (ln2 bracket)")


# ---------------------------------------------------------------- block B
def blockB():
    for L in range(2, 400):
        k = Kexact(L)
        D = 4 ** L
        k4 = K4(L)
        check(5 * k >= 6 * L, f"K >= 6L/5 L={L}")
        check(k4 >= 64 * k, f"K4 >= 64K L={L}")
        check(k4 > k, f"K4 > K L={L}")
        check(k4 ** 4 >= D * k * L, f"K4^4 >= DKL L={L}")
        check((k4 - 1) ** 4 < D * k * L or k4 == 64 * k,
              f"K4 minimal fourth root or 64K L={L}")
        # sharper than the note's K4 <= 2^209; used in block D
        check(k4 < 2 ** 208, f"K4 < 2^208 L={L}")
        check(D <= 2 ** 798, f"D <= 2^798 L={L}")
        # c_L = 2 lambda^2 (28/31)^{2L} >= 2^-130 exactly
        check(2 * 196 * 28 ** (2 * L) * 2 ** 130 >= 225 * 31 ** (2 * L),
              f"c_L >= 2^-130 L={L}")
    check(K4(2) == 192, "K4(2) = 192")
    check(Kexact(400) == 16356417, "K(400) = 16356417")
    print("block B passed (regimes and constants)")


# ---------------------------------------------------------------- block C
def blockC():
    for L in range(2, 400):
        k4 = K4(L)
        D = 4 ** L
        # the SHORT tag's all-window loop: D (K4 L + 1) < 2^1016
        check(D * (k4 * L + 1) < 2 ** 1016, f"tag work L={L}")
        # histogram + tag is at most 2^1016 nL for nL >= 4
        check(2 ** 1016 + 4 <= 2 ** 1016 * 4, "nL + C <= C nL at nL = 4")
    print("block C passed (tag work)")


# ---------------------------------------------------------------- block D
def blockD():
    for L in range(2, 400):
        k4 = K4(L)
        # 4^{K4} 4^L K4 L = 2^{2(K4+L)} K4 L < 2^{2^211}
        check(2 * (k4 + L) + (k4 * L).bit_length() < 2 ** 211,
              f"scan constant L={L}")
    print("block D passed (scan constant)")


# ---------------------------------------------------------------- block E
def blockE():
    for L in range(2, 400):
        for u in (3, 4, 10, 100):
            a2 = A2(L, u)
            k4 = K4(L)
            D = 4 ** L
            # completeness Bernstein envelope (needed by Theorem 2.5)
            check(Fraction(a2, 2) >= (u + 2) * LN2_HI + L * 2 * LN2_HI,
                  f"A2/2 >= log envelope L={L} u={u}")
            # soundness envelope (needed by Theorem 2.4)
            check(6 * a2 >= (u + 2) * LN2_HI + k4 * 2 * LN2_HI,
                  f"6A2 >= log envelope L={L} u={u}")
            check(a2 * D <= 2 ** 1022 * u, f"A2 D <= 2^1022 u L={L} u={u}")
        # u = 3 is the worst case for A2/u
        check(Fraction(A2(L, 4), 4) <= Fraction(A2(L, 3), 3),
              f"A2/u worst at u=3 L={L}")
    print("block E passed (Bernstein envelopes)")


# ---------------------------------------------------------------- block F
def blockF():
    for L in range(2, 400):
        u = 3
        a2 = A2(L, u)
        k4 = K4(L)
        D = 4 ** L
        # (P-sound), B > L
        check(C0 * Fraction(1, 2 ** 16) * Fraction(1, 2 ** 130) * L * u
              >= 2 ** 14 * a2 * D * k4 ** 2, f"soundness B>L L={L}")
        # (P-sound), B = L
        check(C0 * CE * Fraction(1, 2 ** 130) * u / (L * k4 ** 2)
              >= 2 ** 14 * a2 * D, f"soundness B=L L={L}")
        # s >= A, B > L
        check(C0 * CB * L ** 3 * u * Fraction(1, 60 ** L) >= a2,
              f"s >= A B>L L={L}")
        # s >= A, B = L (the form the note's 'both cases' line needs)
        check(C0 * CE * L * u * Fraction(1, 60 ** L) >= a2,
              f"s >= A B=L L={L}")
        check(60 ** L <= 2 ** (6 * L), f"60^L <= 2^(6L) L={L}")
        check(k4 ** 2 <= 2 ** 418, f"K4^2 <= 2^418 L={L}")
    check(CB >= Fraction(1, 2 ** 16), "c_B >= 2^-16")
    check(CE >= Fraction(1, 2 ** 27), "c_= >= 2^-27")
    print("block F passed (soundness chains)")


# ---------------------------------------------------------------- block G
def blockG():
    u = 3
    for L in range(2, 400):
        k = Kexact(L)
        D = 4 ** L
        k4 = K4(L)
        n = 4 * D
        # Proposition 3.1: K4 > U at n = 4D
        check(k4 ** 4 * CU * u > n * L, f"K4 > U at n=4D L={L}")
        # Proposition 3.2: repaired n0
        n0 = (2 * CU * k4 ** 4 * u + L - 1) // L
        check(n0 >= 4, f"n0 >= 4 L={L}")
        check(u <= n0, f"u <= n0 L={L}")
        U0 = floor4(n0 * L // (CU * u))
        check(U0 >= k4, f"U >= K4 at n0 L={L}")
        check(U0 >= L and U0 >= 64 * k, f"U guards L={L}")
        check(4 * D <= n0, f"D <= n0/4 L={L}")
        t1 = Fraction(D * D * L, 48 * CU * 65 ** 4 * k ** 4 * u)
        t2 = Fraction(D, 48 * CU * k * u)
        if L >= 50:
            check(t1 > 1, f"term1 > 1 L={L}")
            check(t2 > 1, f"term2 > 1 L={L}")
        if L in (100, 200, 399):
            check(t1 > 2 ** (L // 8), f"term1 grows L={L}")
            check(t2 > 2 ** (L // 8), f"term2 grows L={L}")
    print("block G passed (dense witness)")


# ---------------------------------------------------------------- block H
def blockH():
    for Nstar in (Fraction(1), Fraction(3, 2), Fraction(10 ** 9 + 1, 3),
                  Fraction(123456789)):
        for C in (2 ** 4148, 7):
            x = C * Nstar
            ceilCN = -(-x.numerator // x.denominator)
            check(Fraction(ceilCN) <= x + 1, "ceil(C N*) <= C N* + 1")
            check(Fraction(ceilCN) <= (C + 1) * Nstar, "ceil <= (C+1) N*")
            check((C + 1) * Nstar <= 2 * C * Nstar, "(C+1) <= 2C")
    check(2 ** 4148 + 1 <= 2 ** 4149, "C+1 <= 2C")
    check(2 ** 4149 == 2 * 2 ** 4148, "final constant")
    print("block H passed (+1 ceiling)")


# ---------------------------------------------------------------- block I
def blockI():
    u, L = 3, 2
    # the source's 5/4 step fails at u = 3, L = 2
    check(Fraction(5, 4) * (u + LN2_LO) < u + 1 + LN2_HI, "5/4 fails")
    # the 4/3 step: equivalent to 3 <= u + ln L
    check(Fraction(u) + LN2_LO >= 3, "u + ln L >= 3")
    check(Fraction(4, 3) * (u + LN2_LO) >= u + 1 + LN2_HI, "4/3 holds")
    check(14000 * Fraction(4, 3) * 10 ** 8 <= 2 * 10 ** 12,
          "14000*(4/3)*10^8 <= 2e12")
    print("block I passed (4/3 step)")


# ---------------------------------------------------------------- block J
def blockJ():
    check(2 ** 4096 * max(52500, 10 ** 8 * 400 ** 2) <= 2 ** 4140,
          "c_q' <= 2^4140")
    check(52500 < 2 ** 16, "52500 < 2^16")
    check(10 ** 8 * 400 ** 2 < 2 ** 44, "10^8*400^2 < 2^44")
    check(2 ** 4096 * 52500 < 2 ** 4112, "B > L comparison")
    print("block J passed (c_q arithmetic)")


# ---------------------------------------------------------------- block K
def blockK():
    C = 2 ** 4148
    branches = [
        ("G*", 2 ** 42, 2 ** 42),
        ("B_R1*", 10 ** 8, 215040000),
        ("B_gamma3", 10 ** 13, 14 * 10 ** 12),
        ("SHORT", 2 ** 4096, 2 ** 4140),
        ("NP", 331 * 10 ** 8, 315 * 10 ** 9),
        ("V", 2 * 10 ** 12, 2 * 10 ** 12),
        ("ACAG", 24 * 10 ** 11, 24 * 10 ** 11),
        ("Euler", 14 * 10 ** 11, 24 * 10 ** 11),
    ]
    for name, c0, cq in branches:
        check(125 * c0 <= C, f"125 C0 <= C for {name}")
        check(125 * cq <= C, f"125 c_q <= C for {name}")
    check(Fraction(4, 3) * 10 ** 9 * 52500 == 7 * 10 ** 13, "dispatch term")
    check(4 * 10 ** 5 * 10 ** 8 == 4 * 10 ** 13, "B=L term")
    check(125 * 2 ** 4140 < 2 ** 4148, "125 * 2^4140 < 2^4148")
    print("block K passed (Lemma 5.1 bookkeeping)")


# ---------------------------------------------------------------- block L
def coord_ok(N, n, q, a2):
    """Exact |N - n q| <= sqrt(a2 n q) + a2 for one coordinate."""
    d = abs(Fraction(N) - n * q)
    if d <= a2:
        return True
    return (d - a2) ** 2 <= a2 * n * q


def spectrum(word, L):
    h = len(word)
    dbl = word + word
    return Counter(dbl[r:r + L] for r in range(h))


def is_primitive(word):
    h = len(word)
    for d in range(1, h):
        if h % d == 0 and all(word[i] == word[i % d] for i in range(h)):
            return False
    return True


def q_law(g, L):
    """q_g(y) exactly, for small L."""
    c = spectrum(g, L)
    h = len(g)
    out = {}
    for yt in product(ALPHABET, repeat=L):
        y = "".join(yt)
        num = 0
        for w, mcount in c.items():
            m = sum(1 for i in range(L) if w[i] == y[i])
            num += mcount * 57 ** m
        out[y] = Fraction(num, h * 60 ** L)
    return out


def tag_accepts(g, N, n, L, u):
    if L >= 400:
        return False
    h = len(g)
    if h < L or h >= K4(L):
        return False
    if not is_primitive(g):
        return False
    a2 = A2(L, u)
    q = q_law(g, L)
    return all(coord_ok(N.get(y, 0), n, q[y], a2) for y in q)


def blockL():
    # the exact unobserved-window counterexample of Sec. 2.6
    L, u = 2, 3
    a2 = A2(L, u)
    q = q_law("AA", L)
    check(q["AA"] == Fraction(361, 400), "q_AA(AA) = 361/400")
    n = 10 ** 7
    check(not coord_ok(0, n, q["AA"], a2), "unobserved AA fails")
    check(coord_ok(n, n, q["AA"], a2), "fully observed AA passes")
    check(n * q["AA"] > a2, "n q_AA > A^2 at the counterexample")
    # small exhaustive tag behaviour, independently coded
    for L, hmax in ((2, 5),):
        for h in range(L, hmax + 1):
            for gt in product(ALPHABET, repeat=h):
                g = "".join(gt)
                N = dict(spectrum(g, L))
                check(tag_accepts(g, N, h, L, u)
                      == (is_primitive(g) and h < K4(L)),
                      f"tag small L={L} h={h} g={g}")
    # h cap and L cap
    check(not tag_accepts("A" * 192, dict(spectrum("A" * 192, 2)), 192, 2, u),
          "h = K4(2) rejected")
    check(not tag_accepts("A" * 10 + "C", dict(spectrum("A" * 10 + "C", 400)),
                          10, 400, u), "L = 400 rejected")
    print("block L passed (observed-window counterexample and small tag)")


# ---------------------------------------------------------------- block M
def blockM():
    for L in range(2, 400):
        k = Kexact(L)
        k4 = K4(L)
        # the length interval [L, K4) is exactly R0 u R1 u R2 u R3
        for h in (L, L + 1, (6 * L) // 5, k - 1, k, k4 - 1):
            if h < L or h >= k4:
                continue
            inR0 = h == L
            inR1 = L < h < Fraction(6 * L, 5)
            inR2 = Fraction(6 * L, 5) <= h < k
            inR3 = k <= h < k4
            check(inR0 or inR1 or inR2 or inR3, f"regime partition L={L} h={h}")
    print("block M passed (regime partition)")


# ---------------------------------------------------------------- main
def main():
    blockA()
    blockB()
    blockC()
    blockD()
    blockE()
    blockF()
    blockG()
    blockH()
    blockI()
    blockJ()
    blockK()
    blockL()
    blockM()
    print(f"OK: {CHECKS} short-read-shared-verify audit checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
