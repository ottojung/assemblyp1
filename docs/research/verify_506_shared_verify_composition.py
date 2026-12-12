#!/usr/bin/env python3
"""Finite exact checks for shared-verify-composition-506.md (#506).

Standard library only. Exact integers and Fractions except block H, which is
seeded Monte Carlo labelled corroboration only (load-bearing for nothing).
"""
import itertools
import math
import random
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- block A
def blockA():
    C = 2 * 10 ** 15
    cB = Fraction(1, 52500)
    cE = Fraction(1, 10 ** 8)
    G = 10 ** 9
    Geq = 10 ** 5
    # (name, C0, c_q, G' or None, G_= or None)
    branches = [
        ("G*", 2 ** 42, 2 ** 42, None, None),
        ("B_R1*", 10 ** 8, 215040000, 1536, None),
        ("B*", 10 ** 8, 215040000, 1536, None),
        ("B_gamma", 10 ** 9, 860160000, 6144, None),
        ("B_gamma2", 10 ** 10, 4200000000, 30000, None),
        ("B_gamma3", 10 ** 13, 14 * 10 ** 12, 10 ** 8, None),
        ("V", 2 * 10 ** 12, 2 * 10 ** 12, None, 14000),
        ("ACAG", 24 * 10 ** 11, 24 * 10 ** 11, None, 24000),
        ("Euler", 14 * 10 ** 11, 24 * 10 ** 11, None, 14000),
        ("NP", 331 * 10 ** 8, 315 * 10 ** 9, None, 3150),
    ]
    for name, C0, cq, Gp, Ge in branches:
        check(C0 <= 14 * 10 ** 12, f"C0 envelope {name}")
        check(cq <= 14 * 10 ** 12, f"c_q envelope {name}")
        check(125 * C0 <= C, f"125 C0 <= C {name}")
        check(125 * cq <= C, f"125 c_q <= C {name}")
        if Gp is not None:
            check(Fraction(Gp) * Fraction(8, 3) <= G, f"G' fits G {name}")
        if Ge is not None:
            check(Ge * 4 <= Geq, f"G_= fits {name}")
    check(Fraction(4, 3) * G * 52500 == Fraction(7 * 10 ** 13), "dispatch term exact")
    check(Fraction(4, 3) * G * 52500 <= C, "(4/3)G/c_B <= C")
    check(4 * Geq / cE == 4 * 10 ** 13, "B=L term exact")
    check(4 * Geq / cE <= C, "4G_=/c_= <= C")
    check(10 ** 8 <= C and 1 <= C, "trivial terms")
    # B = L corollary: C_BL = 3e14 covers 125 * 2.4e12 and 4 G_= / c_=
    CBL = 3 * 10 ** 14
    check(125 * 24 * 10 ** 11 == CBL, "125 * 2.4e12 = 3e14")
    check(125 * 2 * 10 ** 12 <= CBL, "125 * 2e12 <= 3e14")
    check(4 * 10 ** 5 * 10 ** 8 <= CBL, "4 G_= / c_= <= 3e14")
    print("block A passed")


# ---------------------------------------------------------------- block B
def blockB():
    for k in range(1, 17):
        s = (k + 1 - 1).bit_length()  # ceil(log2(k+1))
        while 2 ** s < k + 1:
            s += 1
        while s > 0 and 2 ** (s - 1) >= k + 1:
            s -= 1
        check(2 ** s >= k + 1, f"2^s >= k+1 k={k}")
        for t in range(3, 65):
            u = t + s  # ti = t for integer t
            check(Fraction(k + 1, 2 ** u) <= Fraction(1, 2 ** t), f"union bound k={k} t={t}")
            check(5 ** math.ceil((u - t) / 2) <= 125, f"5^ceil factor k={k} t={t}")
    print("block B passed")


# ---------------------------------------------------------------- block C
def blockC():
    for L in range(2, 201):
        for n in list(range(L, min(L + 50, L + 200))) + [10 ** 6]:
            gmax = n + L + 1
            check(gmax * L <= 3 * n * L, f"envelope L={L} n={n}")
    # X5(4): b = ceil(log2 L) <= 3 ln L for L >= 2 (check b <= 3 ln L)
    for L in range(2, 10 ** 5):
        b = (L - 1).bit_length()
        check(b <= 3 * math.log(L) + 1e-12, f"b <= 3 ln L L={L}")
    print("block C passed")


# ---------------------------------------------------------------- block D
def spectrum(w, L):
    h = len(w)
    return Counter(tuple(w[(r + i) % h] for i in range(L)) for r in range(h))


def struct_verify(g, c, L, n):
    """The STRUCT tag: envelope plus sparse window-multiset equality."""
    if not (L >= 2 and n >= L):
        return False
    if not (L <= len(g) <= n + L + 1):
        return False
    items = list(c.items())
    if any(m < 1 for _, m in items):
        return False
    if len({w for w, _ in items}) != len(items):
        return False
    if sum(m for _, m in items) != len(g):
        return False
    if len(items) > len(g):
        return False
    return spectrum(g, L) == Counter(dict(items))


def blockD():
    for L in (2, 3):
        for h in range(L, 7):
            for g in itertools.product(range(4), repeat=h):
                g = list(g)
                n = h  # a legal input
                c = dict(spectrum(g, L))
                check(struct_verify(g, c, L, n), f"STRUCT accepts L={L} g={g}")
                check(len(c) <= h, f"sparse support <= |g| L={L} g={g}")
                for w, m in list(c.items()):
                    cp = dict(c)
                    if m > 1:
                        cp[w] = m - 1
                    else:
                        del cp[w]
                    check(not struct_verify(g, cp, L, n), f"STRUCT rejects perturbed L={L} g={g} w={w}")
                # a count moved to another word is rejected
                cp = dict(c)
                w0 = next(iter(c))
                other = tuple([0] * L)
                if other != w0:
                    cp[other] = cp.get(other, 0) + 1
                    cp[w0] -= 1
                    if cp[w0] == 0:
                        del cp[w0]
                    check(not struct_verify(g, cp, L, n), f"STRUCT rejects moved L={L} g={g}")
    print("block D passed")


# ---------------------------------------------------------------- block E
def blockE():
    for L in range(2, 201):
        D = 4 ** L
        check(D > L * L, f"4^L > L^2 L={L}")
        check(D > L * (2 * L + 1), f"4^L > L(2L+1) L={L}")
    print("block E passed")


# ---------------------------------------------------------------- block F
def rotations(w):
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(h)) for i in range(h)]


def canon(w):
    return min(rotations(list(w)))


def is_primitive(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return False
    return True


def blockF():
    for L in range(2, 7):
        groups = {}
        for w in itertools.product(range(4), repeat=L):
            groups.setdefault(tuple(sorted(spectrum(list(w), L).items())), set()).add(canon(w))
        s1 = [0] * (L - 1) + [1]
        s2 = [0] * (L - 1) + [2]
        check(is_primitive(s1) and is_primitive(s2), f"F: primitive L={L}")
        check(canon(s1) != canon(s2), f"F: distinct classes L={L}")
        check(len(groups[tuple(sorted(spectrum(s1, L).items()))]) == 1, f"F: singleton s1 L={L}")
        check(len(groups[tuple(sorted(spectrum(s2, L).items()))]) == 1, f"F: singleton s2 L={L}")
        for w in itertools.product(range(4), repeat=L):
            if is_primitive(list(w)):
                check(len(groups[tuple(sorted(spectrum(list(w), L).items()))]) == 1,
                      f"F: primitive h=L singleton L={L}")
    print("block F passed")


# ---------------------------------------------------------------- block G
def kval(L):
    rhs = L * L * pow(3307, L)
    lo, hi = 1, 1
    while hi * hi * pow(3136, L) < rhs:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * pow(3136, L) >= rhs:
            hi = mid
        else:
            lo = mid + 1
    return lo


def quart_root_ceil(x):
    k = 1
    while pow(k, 4) < x:
        k *= 2
    lo, hi = k // 2 + 1, k
    while lo < hi:
        mid = (lo + hi) // 2
        if pow(mid, 4) >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


def blockG():
    V = Fraction(3307, 3136)
    for L in range(2, 101):
        K = kval(L)
        K4 = max(64 * K, quart_root_ceil((4 ** L) * K * L))
        check(5 * K >= 6 * L, f"K >= 6L/5 L={L}")
        check(K4 >= 64 * K, f"K4 >= 64K L={L}")
        check(K4 >= K, f"K4 >= K L={L}")
        # K >= 6L/5 direct L<=6, monotone V^7 >= (6/5)^2 afterwards
        if L >= 7:
            check(V ** 7 >= Fraction(6, 5) ** 2, "V^7 >= (6/5)^2")
    # X1' counterexample: L=2, B=3, G=1, t=31/10, ti=4, n=126
    L, B, t, ti, n = 2, 3, Fraction(31, 10), 4, 126
    check(n >= Fraction(B ** 4) * t / L, "X1' counterexample premise")
    check(B ** 4 * ti > n * L, "X1' integer-exponent counterexample")
    # partition for small L over a window
    for L in range(2, 60):
        K = kval(L)
        K4 = max(64 * K, quart_root_ceil((4 ** L) * K * L))
        for h in range(L, L + 40):
            if h == L:
                r = "R0"
            elif h < Fraction(6 * L, 5):
                r = "R1"
            elif h < K:
                r = "R2"
            elif h < K4:
                r = "R3"
            else:
                r = "R4"
            if 6 * L % 5 == 0 and h == 6 * L // 5:
                check(r in ("R2", "R3"), "boundary convention")
    print("block G passed")


# ---------------------------------------------------------------- block H
def blockH():
    """Labelled Monte Carlo corroboration ONLY (seeded; no analytic weight)."""
    rng = random.Random(20261212)
    for _ in range(300):
        L = rng.randrange(2, 6)
        h = rng.randrange(L, 25)
        g = [rng.randrange(4) for _ in range(h)]
        n = max(L, h)
        c = dict(spectrum(g, L))
        check(struct_verify(g, c, L, n), "MC: true spectrum accepted")
        if c:
            w = rng.choice(list(c))
            cp = dict(c)
            if cp[w] > 1:
                cp[w] -= 1
            else:
                del cp[w]
            check(not struct_verify(g, cp, L, n), "MC: perturbed spectrum rejected")
    print("block H (Monte Carlo corroboration only) passed")


def main():
    blockA(); blockB(); blockC(); blockD(); blockE(); blockF(); blockG(); blockH()
    print(f"shared-verify composition checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
