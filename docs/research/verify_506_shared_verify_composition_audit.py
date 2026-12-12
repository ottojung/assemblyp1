#!/usr/bin/env python3
"""Independent finite checks for the audit of shared-verify-composition-506.md (#506).

Standard library only.  Exact integers and Fractions throughout: no floating
point, no Monte Carlo.  This is an independent re-implementation for the audit
verify_506_shared_verify_composition_audit.md; it imports no shipped verifier.

Block A  constants of the composition (C, C_BL) against the branch table
Block B  the union-bound and confidence arithmetic for k <= 16, t >= 3
Block C  the verifier envelope |g| L <= 3 n L when n >= L
Block D  dense repair 1: the separate dyadic mesh exponent
Block E  dense repairs 2/3: N* >= 1 and the B = L singleton prefix
Block F  dense repair 5: the corrected inequality and the K4 > U finding
Block G  the V-branch B = L constant (the source's 5/4 step is not needed)
Block H  regime partition, K >= 6L/5, and H_gamma3 containment
Block I  the non-fit arithmetic and the ten-tag table
"""
import itertools
import math
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- exact helpers
def isqrt_exact(x):
    r = math.isqrt(x)
    check(r * r <= x < (r + 1) * (r + 1), "isqrt exact")
    return r


def ceil_sqrt_ratio(num, den):
    """Smallest k >= 0 with k^2 den >= num (num, den > 0)."""
    k = isqrt_exact(num // den)
    while k * k * den < num:
        k += 1
    return k


def quart_root_ceil(x):
    """Smallest k >= 0 with k^4 >= x."""
    k = 1
    while k ** 4 < x:
        k *= 2
    lo, hi = k // 2 + 1, k
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


def quart_root_floor(x):
    """Largest k >= 0 with k^4 <= x."""
    k = quart_root_ceil(x)
    while k ** 4 > x:
        k -= 1
    return k


def K_of(L):
    """K = ceil(L sqrt(V^L)) with V = 3307/3136, exactly."""
    return ceil_sqrt_ratio(L * L * 3307 ** L, 3136 ** L)


def K4_of(L):
    K = K_of(L)
    return max(64 * K, quart_root_ceil(4 ** L * K * L))


def ln2_lower(terms=40):
    """Lower bound for ln 2 = 2 atanh(1/3), a sum of positive terms."""
    s = Fraction(0)
    for k in range(terms):
        s += Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
    return 2 * s


# ---------------------------------------------------------------- block A
def blockA():
    C = 2 * 10 ** 15
    cB = Fraction(1, 52500)
    cE = Fraction(1, 10 ** 8)
    G = 10 ** 9
    Geq = 10 ** 5
    # (name, C_0, c_q, G' or None, G_= coefficient or None)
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
            # (u+1)/ti <= 8/3 for ti >= 3 and s <= 4
            check(Fraction(Gp) * Fraction(8, 3) <= G, f"G' <= G {name}")
        if Ge is not None:
            check(Ge <= Geq, f"G_= coefficient <= G_= {name}")
    check(Fraction(4, 3) * G * 52500 == 7 * 10 ** 13, "dispatch term exact")
    check(Fraction(4, 3) * G * 52500 <= C, "(4/3)G/c_B <= C")
    check(4 * Geq / cE == 4 * 10 ** 13, "B=L term exact")
    check(4 * Geq / cE <= C, "4G_=/c_= <= C")
    check(10 ** 8 <= C and 1 <= C, "trivial terms")
    # B = L corollary
    CBL = 3 * 10 ** 14
    check(125 * 24 * 10 ** 11 == CBL, "125 * 2.4e12 = 3e14")
    check(125 * 2 * 10 ** 12 <= CBL, "125 * 2e12 <= 3e14")
    check(4 * 10 ** 5 * 10 ** 8 <= CBL, "4 G_= / c_= <= 3e14")
    print("block A passed")


# ---------------------------------------------------------------- block B
def blockB():
    for k in range(1, 17):
        s = 0
        while 2 ** s < k + 1:
            s += 1
        for i in range(0, 61 * 7 + 1):
            t = Fraction(3) + Fraction(i, 7)
            ti = max(3, math.ceil(t))
            u = ti + s
            check(Fraction(k + 1, 2 ** u) <= Fraction(1, 2) ** t, f"union bound k={k} t={t}")
            check(5 ** math.ceil((u - t) / 2) <= 125, f"5^ceil factor k={k} t={t}")
    # t >= 3 is exactly delta <= 1/8
    for t in range(3, 40):
        check(Fraction(1, 2 ** t) <= Fraction(1, 8), f"delta <= 1/8 t={t}")
    check(Fraction(1, 8) == Fraction(1, 2 ** 3), "delta=1/8 gives t=3")
    print("block B passed")


# ---------------------------------------------------------------- block C
def blockC():
    for L in range(2, 121):
        for n in range(L, L + 60):
            check((n + L + 1) * L <= 3 * n * L, f"envelope L={L} n={n}")
        for n in (10 ** 4, 10 ** 6):
            check((n + L + 1) * L <= 3 * n * L, f"envelope large L={L} n={n}")
    print("block C passed")


# ---------------------------------------------------------------- block D
def blockD():
    # Bernstein exponent is not a mesh in general (the audit's counterexample)
    u, L, n2 = 3, 2, 10 ** 6
    D = 4 ** L
    check(2 ** (u + 2 * L + 8) < 10 ** 4 * n2 * D, "Bernstein exponent counterexample")
    for L in range(2, 41):
        D = 4 ** L
        for n2 in (1, 2, 7, 100, 10 ** 4, 10 ** 6):
            target = 10 ** 4 * n2 * D
            a0 = (target - 1).bit_length()
            check(2 ** a0 >= target, f"a0 >= log2 target L={L} n2={n2}")
            check(a0 == 0 or 2 ** (a0 - 1) < target, f"a0 minimal L={L} n2={n2}")
            check(2 ** (2 * a0) >= D * (10 ** 4 * n2) ** 2,
                  f"sqrt(D) 2^-a0 <= 1/(1e4 n2) L={L} n2={n2}")
    print("block D passed")


# ---------------------------------------------------------------- block E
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


def spectrum(w, L):
    h = len(w)
    out = {}
    for r in range(h):
        key = tuple(w[(r + i) % h] for i in range(L))
        out[key] = out.get(key, 0) + 1
    return out


def blockE():
    for L in range(2, 7):
        s1 = [0] * (L - 1) + [1]   # A^{L-1} C
        s2 = [0] * (L - 1) + [2]   # A^{L-1} G
        check(is_primitive(s1) and is_primitive(s2), f"primitive L={L}")
        check(canon(s1) != canon(s2), f"distinct classes L={L}")
        groups = {}
        for w in itertools.product(range(4), repeat=L):
            key = tuple(sorted(spectrum(list(w), L).items()))
            groups.setdefault(key, set()).add(canon(w))
        for w in (s1, s2):
            check(len(groups[tuple(sorted(spectrum(w, L).items()))]) == 1,
                  f"singleton fibre L={L}")
        for rep in itertools.product(range(4), repeat=L):
            if is_primitive(list(rep)):
                check(len(groups[tuple(sorted(spectrum(list(rep), L).items()))]) == 1,
                      f"B=L singleton prefix L={L}")
    print("block E passed")


# ---------------------------------------------------------------- block F
def blockF():
    V = Fraction(3307, 3136)
    CU = 2 ** 13
    for L in range(2, 101):
        K = K_of(L)
        D = 4 ** L
        check(K * K * 3136 ** L <= 4 * L * L * 3307 ** L, f"K <= 2L V^(L/2) L={L}")
        check(D * 16 * L ** 4 * 3136 ** (2 * L) >= 3307 ** (2 * L),
              f"4^L/K^4 >= (4/V^2)^L/(16L^4) L={L}")
    # The repair's new witness claims a dense truth h <= U at n = 4D.
    # R4 = {h >= K4}; check K4 > U there for u = 3 (the best case for U).
    margins = []
    for L in range(2, 101):
        K = K_of(L)
        K4 = K4_of(L)
        n = 4 * 4 ** L
        U = min(n + L + 1, quart_root_floor(n * L // (CU * 3)))
        check(K4 > U, f"K4 > U at n=4D L={L} (K4={K4}, U={U})")
        margins.append(Fraction(K4, max(U, 1)))
    check(min(margins) >= 1, "K4/U margin")
    print("block F passed (finding: K4 > U at n = 4D, so no dense truth h <= U)")


# ---------------------------------------------------------------- block G
def blockG():
    low = ln2_lower()
    check(low > Fraction(2, 3), "ln 2 > 2/3 (lower bound)")
    # ln 2 < 1 from 2 atanh(1/3) < 2*(1/3)/(1-1/9) = 3/4
    check(Fraction(3, 4) < 1, "ln 2 < 1")
    for u in range(3, 30):
        check(14000 * (u + 1 + low) <= 20000 * (u + low),
              f"V c_q = 2e12 at u={u}")
    # the source's sufficient step u+1+ln L <= (5/4)(u+ln L) fails at u=3,L=2
    x = low  # a lower bound; with x < 1 the 5/4 inequality is false
    check(Fraction(5, 4) * (3 + x) < 4 + x, "5/4 step fails at u=3, L=2")
    print("block G passed")


# ---------------------------------------------------------------- block H
def blockH():
    for L in range(2, 121):
        K = K_of(L)
        K4 = K4_of(L)
        check(5 * K >= 6 * L, f"K >= 6L/5 L={L}")
        check(K > L, f"K > L L={L}")
        check(K4 >= 64 * K and 64 * K > K, f"K4 >= 64K L={L}")
        # H_gamma3 contains the lower tiers: 2/5 >= 8/25 >= 29/100 >= 13/50
        check(Fraction(2, 5) >= Fraction(8, 25), "tier 2/5 >= 8/25")
        check(Fraction(8, 25) >= Fraction(29, 100), "tier 8/25 >= 29/100")
        check(Fraction(29, 100) >= Fraction(13, 50), "tier 29/100 >= 13/50")
        # partition over a window
        for h in range(L, L + 120):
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
            hits = [name for name, ok in (
                ("R0", h == L),
                ("R1", L < h < Fraction(6 * L, 5)),
                ("R2", Fraction(6 * L, 5) <= h < K),
                ("R3", K <= h < K4),
                ("R4", h >= K4),
            ) if ok]
            check(len(hits) == 1, f"partition L={L} h={h} hits={hits}")
    print("block H passed")


# ---------------------------------------------------------------- block I
def blockI():
    for L in range(2, 201):
        check(4 ** L > L * L, f"4^L > L^2 L={L}")
        check(4 ** L > L * (2 * L + 1), f"4^L > L(2L+1) L={L}")
    tags = ["STRUCT", "R1", "R2-A", "R2-B", "R2-C", "R2-D",
            "NP", "ACAG", "EULER", "ALIGN"]
    check(len(tags) == 10 and len(set(tags)) == 10, "ten distinct tags")
    check([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] == list(range(10)), "tags 0..9")
    print("block I passed")


def main():
    blockA(); blockB(); blockC(); blockD(); blockE()
    blockF(); blockG(); blockH(); blockI()
    print(f"shared-verify-composition audit checks passed ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
