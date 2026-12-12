#!/usr/bin/env python3
"""Finite exact checks for dense-long-read-sound-506.md (#506, X6' at L>=2).

Standard library only. Exact integers and Fractions except block G, which is
seeded Monte Carlo labelled corroboration only (load-bearing for nothing).
Blocks A-F and H-K are exact finite arithmetic / exhaustive small cases.
"""
import itertools
import random
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------- exact thresholds ----------
def kval(L):
    # smallest k>=1 with k^2 * 3136^L >= L^2 * 3307^L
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


def k4val(L):
    K = kval(L)
    D = 4 ** L
    return max(64 * K, quart_root_ceil(D * K * L)), K


def blockA():
    for L in list(range(2, 61)) + [400, 401, 402, 403, 404, 405, 500, 1000]:
        K4, K = k4val(L)
        D = 4 ** L
        check(K * K * pow(3136, L) >= L * L * pow(3307, L), f"K def upper L={L}")
        check((K - 1) * (K - 1) * pow(3136, L) < L * L * pow(3307, L), f"K def lower L={L}")
        check(Fraction(5 * K, 5) * 5 >= 6 * L, f"K>=6L/5 L={L}")  # 5K>=6L
        check(5 * K >= 6 * L, f"K>=6L/5 exact L={L}")
        check(K4 >= 64 * K, f"K4>=64K L={L}")
        check(pow(K4, 4) >= D * K * L, f"K4^4>=DKL L={L}")
        if L >= 2:
            check(K >= 3 or L == 2, f"K>=3 L={L}")
    check(kval(2) == 3, "K(2)=3")
    # K >= 6L/5: direct for L <= 6, monotonicity V^7 >= (6/5)^2 for L >= 7
    V = Fraction(3307, 3136)
    for L in range(2, 7):
        check(5 * kval(L) >= 6 * L, f"K>=6L/5 direct L={L}")
    check(V ** 7 >= Fraction(6, 5) ** 2, "V^7 >= (6/5)^2")
    # K <= 2L V^{L/2} (upper bound used in the F* work witness), exactly:
    # K^2 * 3136^L <= 4 L^2 * 3307^L
    for L in range(2, 201):
        K = kval(L)
        check(K * K * pow(3136, L) <= 4 * L * L * pow(3307, L),
              f"K<=2L V^(L/2) L={L}")
    print("block A passed")


def blockB():
    C0 = 2 ** 42
    CU = 2 ** 13
    cB = Fraction(1, 52500)
    check(Fraction(C0) * cB >= CU, "C0*c_B >= C_U")
    check(C0 >= 2 ** 22, "C0 >= 2^22")
    check(CU * 52500 == 430080000, "C_U/c_B numeral")
    check(2 ** 42 >= CU * 52500, "C0 dominates C_U/c_B")
    check(Fraction(C0) * Fraction(1, 10 ** 8) * 2 >= 1, "B=L u<=n factor")
    for L in range(2, 501):
        K = kval(L) if L <= 60 else None
        for u in (3, 4, 5, 20):
            # (iii)/(iv) with K>=3 for L>=3, K=3 at L=2:
            Kmin = 3
            check(Fraction(C0) * cB * Kmin * u >= 4, f"C0 c_B K u>=4 L={L} u={u}")
            check(Fraction(C0) * cB * 8 * u >= u, f"B>L u<=n L={L} u={u}")  # L^3>=8
            if K is not None:
                check(Fraction(C0) * cB * K * u >= 4, f"C0 c_B K(L) u>=4 L={L}")
    print("block B passed")


def blockC():
    # Bernstein guard: 2^11 u L >= 3(u+2L+8); endpoint + monotonicity values
    val = lambda u, L: 2048 * u * L - 3 * u - 6 * L - 24
    check(val(3, 2) == 12243, "Bernstein guard endpoint value 12243")
    check(2048 * 2 - 3 > 0 and 2048 * 3 - 6 > 0, "guard partial differences positive")
    for u in range(3, 60):
        for L in range(2, 600):
            check(val(u, L) > 0, f"Bernstein guard u={u} L={L}")
    # e > 65/24 by exact partial sum sum_{k=0}^4 1/k!
    e_lb = sum(Fraction(1, 1) / __import__('math').factorial(k) for k in range(5))
    check(e_lb == Fraction(65, 24), "partial sum for e is 65/24")
    check(Fraction(65, 24) > 2, "e>2")
    # 256 * (4/e^2)^2 * e^{-8} < 1 using e>=65/24: (4/e^2)<=4/(65/24)^2=2304/4225; e^{-8}<=(24/65)^8
    lhs = 256 * Fraction(2304, 4225) ** 2 * Fraction(24, 65) ** 8
    check(lhs < 1, "union-bound absorption 2D e describes <=2^{-u-7}")
    check(Fraction(4, 1) / Fraction(65, 24) ** 2 < 1, "4/e^2<1")
    check(Fraction(1, 128) + Fraction(1, 16) + Fraction(1, 4) < 1, "error budget 41/128<1")
    check(Fraction(11, 3) <= 4, "ratio 11/3<=4")
    check(Fraction(63, 64) >= Fraction(7, 8), "63/64>=7/8")
    check(Fraction(1, 64) + Fraction(1, 128) + Fraction(1, 4) < 1, "alt error budget")
    print("block C passed")


def blockD():
    # sum_{r>=1} (r+1)^-2 <= 1 via partial sum + telescoping tail 1/(R+1)
    R = 2000
    s = sum(Fraction(1, (r + 1) * (r + 1)) for r in range(1, R + 1))
    check(s + Fraction(1, R + 1) <= 1, "sum (r+1)^-2 <= 1")
    check(Fraction(1, 16) + Fraction(1, 128) < Fraction(1, 4), "row-sum budget 9/128<1/4")
    for M in list(range(1, 2000)) + [10 ** 4, 10 ** 6]:
        # b = ceil(log2(16(M+1)))
        b = (16 * (M + 1) - 1).bit_length()
        check(2 ** b >= 16 * (M + 1), f"b def M={M}")
        check(M * 16 < 2 ** b, f"M < 2^b/16 M={M}")
    print("block D passed")


def blockE():
    for L in range(2, 201):
        K = kval(L)
        check((4 ** L) * K <= 2 ** (4 * L), f"DK<=2^(4L) L={L}")
    V = Fraction(3307, 3136)
    check(4 / (V * V) > 3, "4/V^2>3")
    check(4 / (V * V) == Fraction(39337984, 10936249), "4/V^2 exact value")
    check(Fraction(961, 196) > 1, "961/196>1")
    print("block E passed")


def blockH():
    # Separate dyadic mesh exponent a0 = ceil(log2(10^4 n2 D)).
    # Counterexample to reusing the Bernstein exponent a = u+2L+8:
    u, L, n2 = 3, 2, 10 ** 6
    D = 4 ** L
    a = u + 2 * L + 8
    check(2 ** a < 10 ** 4 * n2 * D, "Bernstein exponent is not a mesh (counterexample)")
    for L in range(2, 25):
        D = 4 ** L
        for n2 in (1, 2, 7, 100, 10 ** 4, 10 ** 6):
            # a0 = ceil(log2(10^4 n2 D))
            target = 10 ** 4 * n2 * D
            a0 = (target - 1).bit_length()
            check(2 ** a0 >= target, f"a0 definition L={L} n2={n2}")
            check(a0 == 0 or 2 ** (a0 - 1) < target, f"a0 minimal L={L} n2={n2}")
            # sqrt(D) 2^{-a0} <= 1/(10^4 n2) <= 1/(100 n2) = eps, i.e.
            # 2^{2 a0} >= D (10^4 n2)^2
            check(2 ** (2 * a0) >= D * (10 ** 4 * n2) ** 2, f"mesh rounding L={L} n2={n2}")
            check(Fraction(1, 10 ** 4 * n2) <= Fraction(1, 100 * n2), f"mesh <= eps L={L} n2={n2}")
    print("block H passed")


def blockI():
    # N* >= 1 evidence: A^{L-1}C and A^{L-1}G are primitive singleton-fibre
    # truths with distinct rotation classes; for h = L the L-spectrum
    # determines the rotation class for every primitive word (finite check).
    for L in range(2, 7):
        s1 = [0] * (L - 1) + [1]   # A...AC
        s2 = [0] * (L - 1) + [2]   # A...AG
        check(is_primitive(s1) and is_primitive(s2), f"N*: primitive L={L}")
        check(canon(s1) != canon(s2), f"N*: distinct classes L={L}")
        groups = {}
        for w in itertools.product(range(4), repeat=L):
            groups.setdefault(tuple(sorted(spectrum(list(w), L).items())), set()).add(canon(w))
        check(len(groups[tuple(sorted(spectrum(s1, L).items()))]) == 1, f"N*: singleton s1 L={L}")
        check(len(groups[tuple(sorted(spectrum(s2, L).items()))]) == 1, f"N*: singleton s2 L={L}")
        # B = L singleton prefix: every primitive h=L truth has a unique class
        for rep in itertools.product(range(4), repeat=L):
            if is_primitive(list(rep)):
                check(len(groups[tuple(sorted(spectrum(list(rep), L).items()))]) == 1,
                      f"B=L singleton prefix L={L}")
    print("block I passed")


def blockJ():
    # F* work witness: K <= 2L V^{L/2} gives 4^L/K^4 >= (4/V^2)^L/(16 L^4);
    # the direction of D/(nL) at n = 4D is 1/(4L), not the displayed ratio.
    V = Fraction(3307, 3136)
    CU = 2 ** 13
    for L in range(2, 80):
        K = kval(L)
        D = 4 ** L
        check(Fraction(D, K ** 4) >= Fraction(4, V * V) ** L / (16 * L ** 4),
              f"4^L/K^4 >= (4/V^2)^L/(16L^4) L={L}")
        # n = 4D is guard-admissible in the D guard (D <= n/4 tight)
        n = 4 * D
        check(D <= n // 4, f"D<=n/4 at n=4D L={L}")
        # direction: nL >= C_U 64^4 K^4 u  =>  D/(nL) <= D/(C_U 64^4 K^4 u)
        for u in (3, 5):
            if n * L >= CU * 64 ** 4 * K ** 4 * u:
                check(Fraction(D, n * L) <= Fraction(D, CU * 64 ** 4 * K ** 4 * u),
                      f"direction D/(nL) L={L}")
                check(Fraction(D, n * L) == Fraction(1, 4 * L), f"D/(nL)=1/(4L) L={L}")
    print("block J passed")


# ---------- block F: exhaustive small cases ----------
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
    return Counter(tuple(w[(r + i) % h] for i in range(L)) for r in range(h))


def euler_spell(counts, L):
    # Hierholzer on de Bruijn multigraph; counts: dict L-mer -> multiplicity
    adj = {}
    total = 0
    for w, m in counts.items():
        if m <= 0:
            continue
        adj.setdefault(w[:-1], []).extend([w] * m)
        total += m
    if total == 0:
        return None
    start = next(iter(adj))
    stack_v = [start]
    stack_e = []
    circuit = []
    while stack_v:
        v = stack_v[-1]
        if adj.get(v):
            e = adj[v].pop()
            stack_e.append(e)
            stack_v.append(e[1:])
        else:
            stack_v.pop()
            if stack_e:
                circuit.append(stack_e.pop())
    circuit.reverse()
    if len(circuit) != total:
        return None
    word = [circuit[i][0] for i in range(total)]
    if spectrum(word, L) != Counter({w: m for w, m in counts.items() if m > 0}):
        return None
    return word


def blockF():
    for L, hmax in ((2, 7), (3, 6)):
        K = kval(L)
        U = 64 * K
        # group all words by spectrum
        groups = {}
        for h in range(L, hmax + 1):
            for w in itertools.product(range(4), repeat=h):
                groups.setdefault((h, tuple(sorted(spectrum(list(w), L).items()))), set()).add(canon(w))
        truths = []  # (h, canon rep) in C_506
        for (h, spec), classes in groups.items():
            if len(classes) == 1:
                rep = list(next(iter(classes)))
                if is_primitive(rep):
                    truths.append((h, rep))
        truth_set = {(h, canon(w)) for h, w in truths}
        for h, S in truths:
            c = spectrum(S, L)
            zmin = Fraction(min(c.values()), h)
            A = list(c.keys())
            for H in range(L, U + 1):
                cH = {}
                for w in A:
                    val_H = Fraction(H * c[w], h) + Fraction(1, 2)
                    fl = val_H.numerator // val_H.denominator
                    if fl > 0:
                        cH[w] = fl
                if sum(cH.values()) != H:
                    continue
                # balanced?
                out = Counter(); inn = Counter()
                for w, m in cH.items():
                    out[w[:-1]] += m; inn[w[1:]] += m
                if out != inn:
                    continue
                if abs(H * zmin - 1) > Fraction(K, U):
                    continue
                check(abs(H - h) <= 2 * K, f"|H-h|<=2K L={L} h={h} H={H}")
                g = euler_spell(cH, L)
                check(g is not None, f"eligible spells L={L} h={h} H={H}")
                check(is_primitive(g), f"spelling primitive L={L} h={h} H={H}")
                check((H, canon(g)) in truth_set or H > hmax,
                      f"spelling in C_506 (small-scope) L={L} h={h} H={H}")
        print(f"block F L={L} passed ({len(truths)} truths)")


def blockG():
    """Labelled Monte Carlo corroboration ONLY (seeded; no analytic weight)."""
    rng = random.Random(20261211)
    L = 2
    h = 30
    S = [rng.randrange(4) for _ in range(h)]
    c = spectrum(S, L)
    p = {w: Fraction(c.get(w, 0), h) for w in itertools.product(range(4), repeat=L)}
    n1 = 4000
    trials = 60
    # observe empirical variance of one z_w vs V^L/n1 scale (loose factor 3)
    target_w = next(iter(c.keys()))
    vals = []
    alpha = Fraction(59, 56); beta = Fraction(-1, 56)
    for _ in range(trials):
        cnt = Counter()
        for _ in range(n1):
            r = rng.randrange(h)
            y = tuple((S[(r + i) % h] if rng.random() >= 0.05 else rng.choice([a for a in range(4) if a != S[(r + i) % h]])) for i in range(L))
            cnt[y] += 1
        z = Fraction(0)
        for y, m in cnt.items():
            f = Fraction(1)
            for i in range(L):
                f *= alpha if target_w[i] == y[i] else beta
            z += m * f
        vals.append(float(z / n1))
    mean = sum(vals) / len(vals)
    var = sum((v - mean) ** 2 for v in vals) / len(vals)
    bound = float(Fraction(3307, 3136) ** L) / n1
    check(var <= 3 * bound, f"MC variance scale (corroboration): var={var:.3e} bound={bound:.3e}")
    check(abs(mean - float(p[target_w])) <= 5 * (bound ** 0.5), "MC mean near p (corroboration)")
    print(f"block G (Monte Carlo corroboration only) passed: var={var:.3e} bound={bound:.3e}")


def main():
    blockA(); blockB(); blockC(); blockD(); blockE(); blockF(); blockG()
    blockH(); blockI(); blockJ()
    print(f"dense-long-read soundness checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
