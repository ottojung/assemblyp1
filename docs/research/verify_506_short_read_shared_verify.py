#!/usr/bin/env python3
"""Finite exact checks for short-read-shared-verify-506.md (#506).

Standard library only. Exact integers and Fractions; a rigorous rational
bracket for ln 2. No floating point, no Monte Carlo, no imported verifier.
The script checks finite arithmetic and small instances only; the analytical
statements are the proofs in the note.
"""
import sys
from fractions import Fraction
from itertools import product
from collections import Counter

CHECKS = 0
ALPHABET = "ACGT"
V = Fraction(3307, 3136)
CU = 2 ** 13


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- ln 2
def ln2_bracket(terms=60):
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
_K_CACHE = {}
_K4_CACHE = {}


def Kexact(L):
    """ceil(L sqrt(V^L)) = least k with k^2 3136^L >= L^2 3307^L."""
    if L in _K_CACHE:
        return _K_CACHE[L]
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
    _K_CACHE[L] = lo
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
    if L in _K4_CACHE:
        return _K4_CACHE[L]
    k = Kexact(L)
    val = max(64 * k, ceil4(4 ** L * k * L))
    _K4_CACHE[L] = val
    return val


def A2(L, u):
    return 2 ** 13 * (u + K4(L) + L + 1)


# ---------------------------------------------------------------- block A
def blockA():
    C0 = 2 ** 4148
    # branch constants (C_0, c_q)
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
        check(125 * c0 <= C0, f"125 C0 <= C for {name}")
        check(125 * cq <= C0, f"125 c_q <= C for {name}")
    check(Fraction(4, 3) * 10 ** 9 * 52500 == 7 * 10 ** 13, "dispatch term exact")
    check(Fraction(4, 3) * 10 ** 9 * 52500 <= C0, "(4/3)G/c_B <= C")
    check(4 * 10 ** 5 * 10 ** 8 == 4 * 10 ** 13, "B=L term exact")
    check(4 * 10 ** 5 * 10 ** 8 <= C0, "4G_=/c_= <= C")
    check(2 ** 4148 + 1 <= 2 ** 4149, "ceiling: C+1 <= 2C")
    check(125 * 2 ** 4140 < 2 ** 4148, "125 * 2^4140 < 2^4148")
    check(2 ** 4149 == 2 * 2 ** 4148, "final constant")
    print("block A passed")


# ---------------------------------------------------------------- block B
def blockB():
    for L in range(2, 400):
        k = Kexact(L)
        D = 4 ** L
        k4 = K4(L)
        check(L < 6 * L // 5 + 1, f"L <= 6L/5 L={L}")
        check(5 * k >= 6 * L, f"K >= 6L/5 L={L}")
        check(k4 >= 64 * k, f"K4 >= 64K L={L}")
        check(k4 > k, f"K4 > K L={L}")
        check(k4 ** 4 >= D * k * L, f"K4^4 >= DKL L={L}")
        check((k4 - 1) ** 4 < D * k * L or k4 == 64 * k,
              f"K4 minimal fourth root or 64K L={L}")
        check(k4 <= 2 ** 209, f"K4 <= 2^209 L={L}")
        check(D <= 2 ** 798, f"D <= 2^798 L={L}")
        # c_L = 2 (14/15)^2 (28/31)^{2L} >= 2^-130 exactly
        check(2 * 196 * 28 ** (2 * L) * 2 ** 130 >= 225 * 31 ** (2 * L),
              f"c_L >= 2^-130 L={L}")
    check(K4(2) == 192, "K4(2) = 192")
    check(Kexact(400) == 16356417, "K(400) = 16356417")
    check(K4(399).bit_length() == 208, "K4(399) has 208 bits")
    print("block B passed")


# ---------------------------------------------------------------- block C
def blockC():
    for L in range(2, 400):
        u = 3
        k4 = K4(L)
        D = 4 ** L
        a2 = A2(L, u)
        # (P-sound), B > L: 2^4096 * 2^-16 * 2^-130 * L * u / K4^2 >= 2^14 A2 D
        check(2 ** 4096 * L * u >= 2 ** 14 * a2 * D * 2 ** 16 * 2 ** 130 * k4 ** 2,
              f"soundness B>L L={L}")
        # (P-sound), B = L: 2^4096 * 10^-8 * u / (L K4^2) >= 2^14 A2 D
        check(2 ** 4096 * u >= 2 ** 14 * a2 * D * 10 ** 8 * 2 ** 130 * k4 ** 2 * L,
              f"soundness B=L L={L}")
        # s >= A, B > L: 2^4096 * 2^-16 * L^3 * u * 60^-L >= A2
        check(2 ** 4096 * L ** 3 * u >= a2 * 2 ** 16 * 60 ** L,
              f"s >= A B>L L={L}")
        # s >= A, B = L: 2^4096 * 10^-8 * L * u * 60^-L >= A2
        check(2 ** 4096 * L * u >= a2 * 10 ** 8 * 60 ** L,
              f"s >= A B=L L={L}")
        # A^2 D <= 2^1022 u
        check(a2 * D <= 2 ** 1022 * u, f"A2 D <= 2^1022 u L={L}")
        # 6 A2 >= (u+2) + 2 K4  (implies the logarithmic form)
        check(6 * a2 >= (u + 2) + 2 * k4, f"6A2 >= log envelope L={L}")
        # (P-complete): 2^4096 * 2^-130 * L / K4^2 >= 2^14 A2 D
        check(2 ** 4096 * L >= 2 ** 14 * a2 * D * 2 ** 130 * k4 ** 2,
              f"completeness L={L}")
    print("block C passed")


# ---------------------------------------------------------------- block D
def blockD():
    cq = 2 ** 4096 * max(52500, 10 ** 8 * 400 ** 2)
    check(cq <= 2 ** 4140, "c_q' <= 2^4140")
    check(10 ** 8 * 400 ** 2 < 2 ** 44, "10^8 * 400^2 < 2^44")
    check(52500 < 2 ** 16, "52500 < 2^16")
    # N_A <= ceil(C N*) <= (C+1) N* <= 2C N* for real N* >= 1, checked
    # exactly on rational instances via Fractions.
    for Nstar in (Fraction(1), Fraction(3, 2), Fraction(10 ** 9 + 1, 3),
                  Fraction(123456789)):
        for C in (2 ** 4148, 7):
            x = C * Nstar
            ceilCN = -(-x.numerator // x.denominator)
            check(Fraction(ceilCN) <= x + 1, "ceil(C N*) <= C N* + 1")
            check(Fraction(ceilCN) <= (C + 1) * Nstar, "ceil <= (C+1) N*")
            check((C + 1) * Nstar <= 2 * C * Nstar, "(C+1) <= 2C")
    print("block D passed")


# ---------------------------------------------------------------- block E
def blockE():
    u = 3
    for L in range(2, 400):
        k = Kexact(L)
        D = 4 ** L
        k4 = K4(L)
        n = 4 * D
        # at n = 4D: K4 > U, i.e. K4^4 * C_U * u > n L
        check(k4 ** 4 * CU * u > n * L, f"K4 > U at n=4D L={L}")
        # repaired witness
        n0 = (2 * CU * k4 ** 4 * u + L - 1) // L
        x = n0 * L // (CU * u)
        U0 = floor4(x)
        check(U0 >= k4, f"U >= K4 at n0 L={L}")
        check(4 * D <= n0, f"D <= n0/4 L={L}")
        # divergence terms (asymptotic: > 1 only past a threshold, checked
        # here for L >= 50; growth spot checks at large L)
        t1 = Fraction(D * D * L, 48 * CU * 65 ** 4 * k ** 4 * u)
        t2 = Fraction(D, 48 * CU * k * u)
        if L >= 50:
            check(t1 > 1, f"term1 > 1 L={L}")
            check(t2 > 1, f"term2 > 1 L={L}")
        if L in (100, 200, 399):
            check(t1 > 2 ** (L // 8), f"term1 grows L={L}")
            check(t2 > 2 ** (L // 8), f"term2 grows L={L}")
    print("block E passed")


# ---------------------------------------------------------------- block F
def spectrum(word, L):
    """L-window multiset as a Counter over strings (exact)."""
    h = len(word)
    if h == 0:
        return Counter()
    dbl = word + word
    return Counter(dbl[r:r + L] for r in range(h))


def rotations(word):
    h = len(word)
    return [word[i:] + word[:i] for i in range(h)]


def is_primitive(word):
    h = len(word)
    for d in range(1, h):
        if h % d == 0 and all(word[i] == word[i % d] for i in range(h)):
            return False
    return True


_Q_CACHE = {}


def q_law(g, L):
    """q_g(y) as an exact Fraction for every y in ALPHABET^L (string keys).

    K(a,a) = 57/60 and K(a,b) = 1/60, so with m = #{i: w_i = y_i},
    prod_i K(w_i,y_i) = 57^m / 60^L and
    q_g(y) = (sum_w c_w 57^{m(w,y)}) / (h 60^L), computed in integers."""
    h = len(g)
    c = spectrum(g, L)
    key = (tuple(sorted(c.items())), L)
    if key in _Q_CACHE:
        return _Q_CACHE[key]
    pow57 = [57 ** i for i in range(L + 1)]
    den = h * 60 ** L
    out = {}
    for yt in product(ALPHABET, repeat=L):
        y = "".join(yt)
        num = 0
        for w, mcount in c.items():
            m = sum(1 for i in range(L) if w[i] == y[i])
            num += mcount * pow57[m]
        out[y] = Fraction(num, den)
    _Q_CACHE[key] = out
    return out


def coord_ok(N, n, q, a2):
    """Exact |N - n q| <= sqrt(a2 n q) + a2 for one coordinate."""
    d = abs(Fraction(N) - n * q)
    B = Fraction(a2)
    if d <= B:
        return True
    return (d - B) ** 2 <= a2 * n * q


def tag_accepts(g, N, n, L, u):
    """The SHORT tag predicate (spectrum is c = spectrum(g))."""
    if L >= 400:
        return False
    h = len(g)
    if h < L or h >= K4(L):
        return False
    if not is_primitive(g):
        return False
    q = q_law(g, L)
    a2 = A2(L, u)
    for y in q:
        if not coord_ok(N.get(y, 0), n, q[y], a2):
            return False
    return True


def fibre_size(word, L):
    """Brute-force number of rotation classes with the same L-spectrum."""
    h = len(word)
    c = spectrum(word, L)
    classes = set()
    for wt in product(ALPHABET, repeat=h):
        w = "".join(wt)
        if spectrum(w, L) == c:
            classes.add(min(rotations(w)))
    return len(classes)


def blockF():
    L = 2
    u = 3
    a2 = A2(L, u)
    # (i) unobserved-window counterexample: N_AA = 0 but the inequality fails
    g = "AA"
    q = q_law(g, L)
    n = 10 ** 7
    check(not coord_ok(0, n, q["AA"], a2), "unobserved AA fails")
    check(coord_ok(n, n, q["AA"], a2), "fully observed AA passes")
    # the audit's shortcut would have accepted at the unobserved coordinate
    check(n * q["AA"] > a2, "n q_AA > A^2 at the counterexample")

    # (ii) small-instance behaviour of the tag
    for L, hmax in ((2, 6), (3, 5)):
        for h in range(L, hmax + 1):
            for g in product(ALPHABET, repeat=h):
                gs = "".join(g)
                # exact histogram n = h: N_y = c_y
                N = dict(spectrum(gs, L))
                acc = tag_accepts(gs, N, h, L, u)
                expect = is_primitive(gs) and h < K4(L)
                # with N = c, |N - h q| is small; A^2 dominates
                check(acc == expect, f"tag small L={L} h={h} g={gs}")
    # (iii) non-primitive words are rejected at L = 2
    for g in ("AA", "ACAC", "AAAA"):
        N = dict(spectrum(g, 2))
        check(not tag_accepts(g, N, len(g), 2, u), f"non-primitive rejected {g}")
    # (iv) h cap: L = 2, K4 = 192
    check(K4(2) == 192, "K4(2) = 192")
    g = "A" * 190 + "C"  # length 191
    N = dict(spectrum(g, 2))
    check(tag_accepts(g, N, 191, 2, u), "h = 191 passes the h check")
    g = "A" * 192
    check(not tag_accepts(g, dict(spectrum(g, 2)), 192, 2, u), "h = 192 rejected")
    # (v) L cap
    g = "A" * 10 + "C"
    check(not tag_accepts(g, dict(spectrum(g, 400)), 10, 400, u), "L = 400 rejected")
    # (vi) coordinate test is exact: a large injected deviation flips it
    g = "AC"
    q = q_law(g, 2)
    N = {"AC": 50, "CA": 50}
    check(all(coord_ok(N.get(y, 0), 100, q[y], a2) for y in q),
          "small histogram passes")
    N2 = dict(N)
    N2["AC"] += 10 ** 7
    check(not coord_ok(N2["AC"], 100, q["AC"], a2),
          "injected deviation fails")
    print("block F passed")


# ---------------------------------------------------------------- block G
def blockG():
    # the source's 5/4 step fails at u = 3, L = 2
    u, L = 3, 2
    check(Fraction(5, 4) * (u + LN2_LO) < u + 1 + LN2_HI, "5/4 fails at u=3,L=2")
    # the tightened 4/3 step: 3 <= u + ln L
    check(Fraction(u) + LN2_LO >= 3, "u + ln L >= 3")
    check(Fraction(4, 3) * (u + LN2_LO) >= u + 1 + LN2_HI, "4/3 holds")
    check(14000 * Fraction(4, 3) <= 2 * 10 ** 12, "14000*(4/3) <= 2e12")
    check(Fraction(693147, 1000000) < LN2_LO < LN2_HI
          < Fraction(693148, 1000000), "ln2 bracket location")
    check(LN2_HI - LN2_LO < Fraction(1, 10 ** 12), "ln2 bracket width")
    print("block G passed")


# ---------------------------------------------------------------- block H
def blockH():
    for L in range(2, 5):
        for h in range(L, 9):
            g = "A" * (h - 1) + "C"
            check(is_primitive(g), f"A^(h-1)C primitive L={L} h={h}")
            check(fibre_size(g, L) == 1, f"A^(h-1)C singleton fibre L={L} h={h}")
    print("block H passed")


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
    print(f"OK: {CHECKS} short-read-shared-verify checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
