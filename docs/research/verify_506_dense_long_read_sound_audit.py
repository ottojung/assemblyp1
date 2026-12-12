#!/usr/bin/env python3
"""Independent exact checks for dense-long-read-sound-audit-506.md (#506).

Standard library only. Every check is exact integer or Fraction arithmetic:
there is no floating point and no Monte Carlo block. The audited branch's
verifier has one seeded Monte Carlo block; this audit does not rely on it
and does not reproduce it.

The blocks check the audit's own claims, not the audited verifier:
  A  thresholds K, K4; K >= 6L/5 for every L; D K <= 2^(4L)
  B  the sample constants C0 = 2^42, C_U = 2^13, c_B = 1/52500 and X5(2)
  C  the Bernstein guard and the D = 4^L union absorption
  D  projected-distance algebra, Fano conversion, e_ij exponent
  E  the row-sum certificate arithmetic
  F  the dyadic-mesh exponent collision (counterexample and repair)
  G  the F* comparison: C0(L) divergence, factor 16 in the work display
  H  exhaustive small cases at L = 2, h <= 6
"""

from collections import Counter
from fractions import Fraction
import itertools

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


V = Fraction(3307, 3136)
CB = Fraction(1, 52500)
CU = 2 ** 13
C0 = 2 ** 42


def kval(L):
    """Smallest k >= 1 with k^2 3136^L >= L^2 3307^L, i.e. ceil(L sqrt(V^L))."""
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
    return max(64 * K, quart_root_ceil((4 ** L) * K * L)), K


# ---------------------------------------------------------------- A
def blockA():
    for L in list(range(2, 81)) + [128, 256, 400, 401, 500, 1000, 2000]:
        K = kval(L)
        K4 = k4val(L)[0]
        D = 4 ** L
        check(K * K * 3136 ** L >= L * L * 3307 ** L, f"K upper L={L}")
        check((K - 1) ** 2 * 3136 ** L < L * L * 3307 ** L, f"K lower L={L}")
        check(K >= 3, f"K>=3 L={L}")
        check(K >= L, f"K>=L L={L}")
        check(K4 >= 64 * K, f"K4>=64K L={L}")
        check(K4 ** 4 >= D * K * L, f"K4^4>=DKL L={L}")
        check(K4 > L, f"K4>L L={L}")
    # K >= 6L/5 for every L: direct for L = 2..6, monotone from L >= 7
    check(V > 1, "V>1")
    check(V ** 7 >= Fraction(36, 25), "V^7 >= (6/5)^2")
    for L in range(2, 7):
        check(5 * kval(L) >= 6 * L, f"5K>=6L L={L}")
    # D K <= 2^(4L): finite instances plus the all-L witness K <= 2L V^(L/2)
    for L in range(2, 101):
        check((4 ** L) * kval(L) <= 2 ** (4 * L), f"DK<=2^(4L) L={L}")
        K = kval(L)
        check(K ** 4 * 3136 ** (2 * L) <= 16 * L ** 4 * 3307 ** (2 * L),
              f"K<=2L V^(L/2) L={L}")
        check(4 * L * L * 3307 ** L <= 50176 ** L, f"2L<=(4/sqrtV)^L L={L}")
    print("block A passed")


# ---------------------------------------------------------------- B
def blockB():
    check(C0 * CB >= CU, "C0 c_B >= C_U")
    check(C0 >= 2 ** 22, "C0 >= 2^22")
    check(C0 * Fraction(1, 10 ** 8) * 2 >= 1, "B=L: C0 1e-8 2 >= 1")
    check(C0 * CB * 3 * 3 >= 4, "C0 c_B K u >= 4 at K=u=3")
    check(C0 * CB * 3 >= 1, "C0 c_B u >= 1")
    check(CU * 52500 == 430080000, "C_U/c_B numeral")
    # X5(2): exact constant (ln2)/(684 v5), v5 = 45472/855, dominates 1/52500
    v5 = Fraction(45472, 855)
    ln2_lb = sum(Fraction(1, k * 2 ** k) for k in range(1, 11))
    check(52500 * ln2_lb >= 684 * v5, "1/52500 <= ln2_lb/(684 v5)")
    # u <= n: n >= C0 c_B L^3 u >= u and n >= C0 1e-8 L u >= u
    for L in (2, 3, 10, 1000):
        check(C0 * CB * L ** 3 >= 1, f"C0 c_B L^3 >= 1 L={L}")
        check(C0 * Fraction(1, 10 ** 8) * L >= 1, f"C0 1e-8 L >= 1 L={L}")
    # n2 >= 2^20 s from C0 >= 2^22 and s <= 2 N*
    check(Fraction(C0, 2) >= 2 ** 20 * 2, "C0/2 >= 2^20 * 2")
    # B <= (nL)^(1/4) <= n+L+1 for the second step: nL <= ((n+L)/2)^2 <= (n+L+1)^4
    for n in (1, 2, 7, 100):
        for L in (2, 3, 9):
            check(n * L <= (n + L + 1) ** 4, f"nL<=(n+L+1)^4 n={n} L={L}")
    print("block B passed")


# ---------------------------------------------------------------- C
def blockC():
    val = lambda u, L: 2048 * u * L - 3 * u - 6 * L - 24
    check(val(3, 2) == 12243, "Bernstein endpoint value")
    check(2048 * 2 - 3 > 0 and 2048 * 3 - 6 > 0, "partial differences")
    for u in (3, 4, 5, 20):
        for L in (2, 3, 10, 100, 1000):
            check(val(u, L) > 0, f"Bernstein guard u={u} L={L}")
    # u0 = K/U^2 <= 1/(64 U) <= 1/64 from U >= 64K
    for U in (2, 10, 64, 1000):
        check(Fraction(1, 64 * U) <= Fraction(1, 64), f"u0<=1/64 U={U}")
    for u0 in (Fraction(1, 64), Fraction(1, 128), Fraction(1, 4096)):
        check(2 * (1 + 2 * u0 / 3) <= 3, "Bernstein denominator <= 3 V^L")
    # 2 D e^{-a} <= 2^{-u-7} via 2^8 (4/e^2)^L e^{-8} <= 1, e >= 65/24, L >= 2
    e_lb = Fraction(65, 24)
    check(Fraction(4, 1) / e_lb ** 2 < 1, "4/e^2<1")
    lhs = 256 * Fraction(2304, 4225) ** 2 * Fraction(24, 65) ** 8
    check(lhs < 1, "union absorption at L=2")
    for L in range(2, 100):
        # (4/e^2)^L <= (4/e_lb^2)^2 for L>=2 because 4/e_lb^2<1
        check((Fraction(4, 1) / e_lb ** 2) ** L <= (Fraction(4, 1) / e_lb ** 2) ** 2,
              f"monotone absorption L={L}")
    check(Fraction(1, 128) + Fraction(1, 16) + Fraction(1, 4) == Fraction(41, 128),
          "error sum")
    check(Fraction(41, 128) < 1, "error sum < 1")
    print("block C passed")


# ---------------------------------------------------------------- D
def blockD():
    # (3): (d-eps)/2 <= dtilde <= 3(d+eps)/2, dlow=max(0,dtilde/2-eps)
    for d in (Fraction(1, 1000), Fraction(1, 10), Fraction(3), Fraction(100)):
        for eps in (Fraction(1, 100), Fraction(1, 10000)):
            dtilde_lo = (d - eps) / 2
            dtilde_hi = 3 * (d + eps) / 2
            dlow_lo = max(Fraction(0), dtilde_lo / 2 - eps)
            dlow_hi = max(Fraction(0), dtilde_hi / 2 - eps)
            check(dlow_lo == max(Fraction(0), d / 4 - 5 * eps / 4), "dlow lower")
            check(dlow_hi <= d, "dlow upper")
    # H/h in [31/32,33/32] from |H-h|<=2K, U>=64K; clean/noisy ratios in [1/4,4]
    check(1 - Fraction(2, 64) == Fraction(31, 32), "H/h lower 31/32")
    for lo, hi, name in ((Fraction(31, 95) * Fraction(32, 33),
                         Fraction(95, 31) * Fraction(33, 32), "mass ratio"),):
        check(lo > Fraction(1, 4) and hi < 4, f"{name} inside [1/4,4]")
    # H^2 >= d/72 from chi-square/18 and q_i <= 4 q_1
    check(Fraction(1, 18) * Fraction(1, 4) == Fraction(1, 72), "1/18 * 1/4")
    # Fano: #551 (2) is /16 with KL <= d; KL <= 4d gives /64
    check(16 * 4 == 64, "Fano conversion")
    # e_ij: m >= 2^20 s gives 2^14 (t+log2(r+1)) - 2 >= t+2log2(r+1)+8
    check(2 ** 14 - 1 == 16383 and 2 ** 14 - 2 == 16382, "coefficients")
    check(16383 * 3 >= 10, "16383 t + 16382 log2(r+1) >= 10 at t=3")
    # m dlow/72 >= m d/288 - 2: floor(x) >= x-1 and 5/(4*100*72) = 1/5760 <= 1
    check(Fraction(5, 4 * 100 * 72) <= 1, "rounding loss <= 1")
    print("block D passed")


# ---------------------------------------------------------------- E
def blockE():
    for M in list(range(1, 1000)) + [10 ** 4, 10 ** 6]:
        b = (16 * (M + 1) - 1).bit_length()
        check(2 ** b >= 16 * (M + 1), f"b def M={M}")
        check(M < Fraction(2 ** b, 16), f"M < 2^b/16 M={M}")
    R = 2000
    s = sum(Fraction(1, (r + 1) ** 2) for r in range(1, R + 1))
    check(s + Fraction(1, R + 1) <= 1, "sum (r+1)^-2 <= 1")
    for b in (5, 10, 100):
        check(Fraction(2 ** b, 16) + Fraction(2 ** b, 128) < Fraction(2 ** b, 4),
              f"row-sum budget b={b}")
    # W algebra: e >= t+2log2(r+1)+8 and e >= t imply 2^(b+1+t-e) <= 2^b/(128(r+1)^2)
    for t in (3, 5):
        for r in (1, 5, 100):
            # integer e = t + 8 + ceil(2 log2(r+1)) is admissible: 2^(e-t-8) >= (r+1)^2
            e = t + 8
            while 2 ** (e - t - 8) < (r + 1) ** 2:
                e += 1
            for b in (5, 20):
                check(2 ** (b + 1 + t - e) * 128 * (r + 1) ** 2 <= 2 ** b,
                      f"W bound t={t} r={r} b={b}")
    print("block E passed")


# ---------------------------------------------------------------- F
def blockF():
    # Sec. 2 fixes a = u+2L+8 (the Bernstein exponent); step 4 also asks
    # 2^a >= 10^4 n2 D for the dyadic mesh.  These can conflict.
    u, L, n2 = 3, 2, 10 ** 6
    a = u + 2 * L + 8
    check(2 ** a < 10 ** 4 * n2 * 4 ** L, "2^(u+2L+8) < 10^4 n2 D")
    # repair: choose a0 = ceil(log2(10^4 n2 D)); then the rounding error
    # sqrt(D) 2^-a0 is at most 1/(10^4 n2) <= eps = 1/(100 n2).
    a0 = 0
    while 2 ** a0 < 10 ** 4 * n2 * 4 ** L:
        a0 += 1
    check(10 ** 4 * n2 * (4 ** L) ** Fraction(1, 2) <= 2 ** a0, "rounding error")
    check(Fraction(1, 10 ** 4 * n2) <= Fraction(1, 100 * n2), "1e-4 <= eps")
    for n in (10 ** 6, 10 ** 12):
        for Ll in (2, 10):
            a0 = 0
            while 2 ** a0 < 10 ** 4 * n * 4 ** Ll:
                a0 += 1
            check(a0 <= 10 ** 4 * n * 4 ** Ll, "a0 finite")
    print("block F passed")


# ---------------------------------------------------------------- G
def c0_fstar(L):
    """The F* promise constant of short-read-long-genome-final-506.md Sec. 2.5."""
    K = kval(L)
    K4 = k4val(L)[0]
    D = 4 ** L
    cL = 2 * Fraction(14, 15) ** 2 * Fraction(28, 31) ** (2 * L)
    kappa = cL * min(Fraction(CB, 4 * L),
                    Fraction(CB * L ** 3, 64 * K ** 4),
                    Fraction(1, 10 ** 8 * L * (L + 2 * K) ** 2))
    terms = [573440000, 36, 16384, 23334,
             Fraction(CU * 3 * K4 * 60 ** L, CB * L ** 3),
             Fraction(CU * 3 * K4 * 60 ** L, Fraction(1, 10 ** 8) * L),
             Fraction(2 ** 27 * 3 * K4 * D, kappa),
             Fraction(52 * D, 3 * kappa) * (K + Fraction(3, 2))]
    return max(-((-x.numerator) // x.denominator) if isinstance(x, Fraction) else x
               for x in terms)


def blockG():
    c_ledger = Fraction(26091926323200000, 7)
    check(c_ledger == 2 ** 27 * 3 * Fraction(384, 5) * 210000 * Fraction(225, 392),
          "ledger constant")
    check(4 * Fraction(31, 28) ** 2 == Fraction(961, 196), "4 (31/28)^2 = 961/196")
    check(Fraction(961, 196) > 1, "961/196 > 1")
    for L in range(2, 61):
        check(c0_fstar(L) >= c_ledger * L * L * Fraction(961, 196) ** L,
              f"C0(L) >= c L^2 (961/196)^L L={L}")
    # the displayed work witness: K^4 is a LOWER bound, so the useful bound is
    # 4^L/K^4 >= (4/V^2)^L/(16 L^4), not .../L^4; and nL >= C_U 64^4 K^4 u is
    # the wrong direction for D/(nL).
    for L in range(2, 101):
        K = kval(L)
        check(K ** 4 * 3136 ** (2 * L) <= 16 * L ** 4 * 3307 ** (2 * L),
              f"K^4 <= 16 L^4 V^(2L) L={L}")
    check(4 / V ** 2 > 3, "4/V^2 > 3")
    # The displayed F* work witness says work/(nL) is at least
    # D/(C_U 64^4 K^4 u) because nL >= C_U 64^4 K^4 u.  But nL >= X only gives
    # D/(nL) <= D/X, not D/(nL) >= D/X.  On inputs with n = 4D the guard
    # D <= n/4 is tight; for large L, X <= nL there, and D/(nL) = 1/(4L).
    u = 3
    witness = None
    for L in range(2, 61):
        D = 4 ** L
        K = kval(L)
        X = CU * 64 ** 4 * K ** 4 * u
        if X <= 4 * D * L:
            witness = L
            break
    check(witness is not None, "some L has C_U 64^4 K^4 u <= 4 D L")
    L = witness
    D = 4 ** L
    n = 4 * D
    K = kval(L)
    X = CU * 64 ** 4 * K ** 4 * u
    check(X <= n * L, "X <= nL at the witness")
    check(Fraction(D, n * L) == Fraction(1, 4 * L), "D/(nL) = 1/(4L)")
    check(Fraction(D, X) >= Fraction(D, n * L),
          "the displayed ratio is at least the proved ratio")
    print("block G passed")


# ---------------------------------------------------------------- H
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


def blockH():
    L, hmax = 2, 6
    K = kval(L)
    U = 64 * K
    groups = {}
    for h in range(L, hmax + 1):
        for w in itertools.product(range(4), repeat=h):
            groups.setdefault((h, tuple(sorted(spectrum(list(w), L).items()))),
                              set()).add(canon(w))
    truths = []
    imprimitive_singletons = 0
    for (h, spec), classes in groups.items():
        if len(classes) == 1:
            rep = list(next(iter(classes)))
            if is_primitive(rep):
                truths.append((h, rep))
            else:
                imprimitive_singletons += 1
    check(imprimitive_singletons > 0, "an imprimitive singleton exists (AA)")
    truth_set = {(h, canon(w)) for h, w in truths}
    for h, S in truths:
        c = spectrum(S, L)
        zmin = Fraction(min(c.values()), h)
        A = list(c.keys())
        for H in range(L, U + 1):
            cH = {}
            for w in A:
                x = Fraction(H * c[w], h) + Fraction(1, 2)
                fl = x.numerator // x.denominator
                if fl > 0:
                    cH[w] = fl
            if sum(cH.values()) != H:
                continue
            out, inn = Counter(), Counter()
            for w, m in cH.items():
                out[w[:-1]] += m
                inn[w[1:]] += m
            if out != inn:
                continue
            if abs(H * zmin - 1) > Fraction(K, U):
                continue
            check(abs(H - h) <= 2 * K, f"|H-h|<=2K L={L} h={h} H={H}")
            g = euler_spell(cH, L)
            check(g is not None, f"eligible spells L={L} h={h} H={H}")
            check(is_primitive(g), f"spelling primitive L={L} h={h} H={H}")
            check((H, canon(g)) in truth_set or H > hmax,
                  f"spelling in C_506 (small scope) L={L} h={h} H={H}")
    print(f"block H passed ({len(truths)} truths at L={L}, h<={hmax})")


def main():
    blockA()
    blockB()
    blockC()
    blockD()
    blockE()
    blockF()
    blockG()
    blockH()
    print(f"dense long-read soundness audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
