#!/usr/bin/env python3
"""Exact checks for the 5% payability comparison of the dense-split certificate.

Companion to docs/research/sparse-dense-audit-506.md (#506, section 5).
All load-bearing checks use fractions.Fraction; float use is confined to the
clearly labelled table printing of ln V, ratios and B_min.

Evidence level: finite exact algebra, not a proof and not a risk bound.
"""
from fractions import Fraction as F
from itertools import product
from math import log
from collections import Counter

# ---------------------------------------------------------------------------
# 1. Exact 5% channel constants
# ---------------------------------------------------------------------------
K = lambda a, b: F(19, 20) if a == b else F(1, 60)
M = lambda a, b: F(59, 56) if a == b else -F(1, 56)
V = F(3307, 3136)          # inverse-product second moment, matching letter
U = F(59, 3136)           # inverse-product second moment, differing letter
alpha = F(59, 56)         # |M(a,b)| maximum
c = U / V                 # U/V = 59/3307
v5 = (F(14, 15) ** 2) * (F(20, 19) + 60)  # chi^2(K_C || K_A) at eps=1/20

assert V == F(3307, 3136)
assert U == F(59, 3136)
assert alpha == F(59, 56)
assert V - alpha == F(3, 3136) > 0
assert 0 < U < V
assert v5 == F(45472, 855)
assert c == F(59, 3307)

# channel inverse and second moment, independently of the dense-split verifier
for a, b in product(range(4), repeat=2):
    assert sum(K(a, y) * M(b, y) for y in range(4)) == int(a == b)
    assert sum(K(a, y) * M(b, y) ** 2 for y in range(4)) == (V if a == b else U)

# ---------------------------------------------------------------------------
# 2. Local-variance split of the union bound
#    E F_x^2 = sum_z p(z) V^{match(x,z)} U^{L-match(x,z)}
#    <= U V^{L-1} + p(x) V^L, with equality of the dominant term at z=x.
# ---------------------------------------------------------------------------
def prod(xs):
    r = F(1)
    for x in xs:
        r *= x
    return r

checks = 0
for L in (2, 3):
    words = list(product(range(4), repeat=L))
    for G in range(L, L + 4):
        # deterministic small genomes, including A^(G-1)C
        for w in [tuple(0 if i < G - 1 else 1 for i in range(G))] + [
            tuple((j * 7 + i * 3) % 4 for i in range(G)) for j in range(3)
        ]:
            cs = Counter(tuple(w[(j + i) % G] for i in range(L)) for j in range(G))
            if min(cs.values()) != 1:
                continue
            p = {x: F(k, G) for x, k in cs.items()}
            for x in words:
                s2 = sum(p[z] * V ** sum(a == b for a, b in zip(x, z))
                         * U ** sum(a != b for a, b in zip(x, z)) for z in cs)
                assert s2 <= U * V ** (L - 1) + p.get(x, 0) * V ** L
                checks += 1
                # variance floor at count-one x: the z=x term alone is V^L/G
                if p.get(x, 0) == F(1, G):
                    assert s2 >= V ** L / G
                    checks += 1
                # absent x: the local variance bound is U V^(L-1)
                if p.get(x, 0) == 0:
                    assert s2 <= U * V ** (L - 1)
                    checks += 1

# ---------------------------------------------------------------------------
# 3. The histogram-linear unbiased estimator is unique: K^{tensor L} g = delta_x
# ---------------------------------------------------------------------------
for L in (2,):
    words = list(product(range(4), repeat=L))
    KT = [[prod(K(a, b) for a, b in zip(z, y)) for y in words] for z in words]
    for xi, x in enumerate(words):
        # solve KT g = e_x by Gaussian elimination over Fractions
        n = len(words)
        A = [row[:] + [F(1) if i == xi else F(0)] for i, row in enumerate(KT)]
        for col in range(n):
            piv = next(r for r in range(col, n) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            A[col] = [v / pv for v in A[col]]
            for r in range(n):
                if r != col and A[r][col] != 0:
                    f = A[r][col]
                    A[r] = [a - f * b for a, b in zip(A[r], A[col])]
        g = [A[i][-1] for i in range(n)]
        assert g == [M(x[0], y[0]) * M(x[1], y[1]) for y in words]
        checks += 1

# ---------------------------------------------------------------------------
# 3b. Adjacent-length lower-bound algebra (exact chi-square, no logs)
#     p_g = (1-L/g) delta_{A^L} + (1/g) sum_j delta_{w_j}
#     q_g = p_g K^{tensor L}
#     clean:  chi^2(p_g||p_h) <= L/(g^2 (h-L))
#     noisy:  chi^2(q_g||q_h) <= L v5/(g^2 h (h-L))
# ---------------------------------------------------------------------------
for L in (2, 3):
    words = list(product(range(4), repeat=L))
    KT = [[prod(K(a, b) for a, b in zip(z, y)) for y in words] for z in words]
    for g in range(L + 1, 8):
        h = g + 1
        wg = tuple(0 if i < g - 1 else 1 for i in range(g))
        wh = tuple(0 if i < h - 1 else 1 for i in range(h))
        cg = Counter(tuple(wg[(j + i) % g] for i in range(L)) for j in range(g))
        ch = Counter(tuple(wh[(j + i) % h] for i in range(L)) for j in range(h))
        assert min(cg.values()) == min(ch.values()) == 1
        pg = {x: F(k, g) for x, k in cg.items()}
        ph = {x: F(k, h) for x, k in ch.items()}
        # clean chi-square
        chi2_clean = sum((pg.get(x, 0) - ph.get(x, 0)) ** 2 / ph[x] for x in ph)
        assert chi2_clean <= F(L, g * g * (h - L))
        # noisy laws
        qg = {y: sum(pg[x] * KT[words.index(x)][words.index(y)] for x in pg) for y in words}
        qh = {y: sum(ph[x] * KT[words.index(x)][words.index(y)] for x in ph) for y in words}
        assert sum(qg.values()) == sum(qh.values()) == 1
        chi2_noisy = sum((qg[y] - qh[y]) ** 2 / qh[y] for y in words if qh[y] > 0)
        assert chi2_noisy <= L * v5 / (g * g * h * (h - L))
        # stronger all-B bound: q_h >= P0/57 pointwise, chi2 <= 57 L v5/(g^2 h^2)
        P0 = {y: prod(K(0, b) for b in y) for y in words}
        assert all(qh[y] * 57 >= P0[y] for y in words)
        assert chi2_noisy <= 57 * L * v5 / (g * g * h * h)
        checks += 4

# ---------------------------------------------------------------------------
# 4. Certification dominates the locally refined training bound
#    Q0 = U V^(L-1) = c V^L, W_G = Q0 + V^L/G = V^L (c + 1/G)
#    Absent words (p=0): variance <= Q0 = c V^L, a = t+2L+5.
#    Present words: variance <= V^L (universal; the p-dependent bound
#    Q0 + p V^L exceeds W_G unless p = 1/G), a_G = t+ln G+5 <= t+G+5.
#    Certification n ~ G^4 W_G t dominates both, up to the factor 2 below:
#       G^2 t (c + 1/G) >= c (t + 2L + 5)          and
#       2 G^2 t (c + 1/G) >= t + G + 5
#    for G >= L >= 2, t >= 3.
# ---------------------------------------------------------------------------
for L in range(2, 60):
    for G in range(L, 200):
        for t in range(3, 40):
            assert G * G * t * (c + F(1, G)) >= c * (t + 2 * L + 5)
            assert 2 * G * G * t * (c + F(1, G)) >= t + G + 5
            checks += 1

# ---------------------------------------------------------------------------
# 5. Payability ratio
#    A(B,L,t) = 4^L + t B^4 V^L (c + 1/B)          [dense sufficient count, C=1]
#    Nlow(B,L,t) = (t-2) ln2 (B-1)^2 (B-L)/L max(1, B/v5)  [B>=2L branch]
#                                                  [explicit 5% lower bound]
#    R = A / Nlow.  lim_{B->oo} R = t/((t-2) ln2) * L v5 c V^L.
#    Exact algebraic limit without ln2:
#       lim R * ln2 = t L v5 c V^L / (t-2).
# ---------------------------------------------------------------------------
for L in range(2, 9):
    for t in (3, 7, 15):
        # lim (R * ln2) = t L v5 c V^L / (t-2); check on a huge B
        algebraic = F(t, t - 2) * L * v5 * c * V ** L
        B = 10 ** 9
        A = F(4) ** L + t * B ** 4 * V ** L * (c + F(1, B))
        # Nlow/ln2 = (t-2)(B-1)^2(B-L)/L * B/v5 ; lhs = A/(Nlow/ln2)
        lhs = A * L * v5 / ((t - 2) * (B - 1) ** 2 * (B - L) * B)
        assert abs(float(lhs - algebraic)) < 1e-5
        checks += 1

# ---------------------------------------------------------------------------
# 5b. Corrected Chebyshev statements at a count-one word (Proposition 3(3))
#     Variance floor:  Var1 >= V^L/G - 1/G^2   (lower bound)
#     Universal upper: Var  <= V^L
#     MSE floor:        MSE >= Var1/n
#     MSE < 1/(4G^4)  requires  n > 4 G^4 Var1 = 4 (G^3 V^L - G^2)
#     Sufficient Chebyshev: n >= 8 G^4 V^L  gives P(error) <= 1/2
#     (A lower bound on the variance cannot make a failure-probability
#      upper bound: the sufficient direction needs the upper bound.)
# ---------------------------------------------------------------------------
for L in range(2, 9):
    for G in range(2, 51):
        VL = V ** L
        var1 = VL / G - F(1, G * G)
        assert var1 > 0
        assert VL >= var1                  # universal upper bound dominates floor
        # 8 G^4 V^L >= 4 G^4 Var1  (sufficient constant at least MSE-necessary)
        assert 8 * G**4 * VL >= 4 * G**4 * var1
        # MSE-accuracy necessary condition is exactly n > 4 G^4 Var1
        assert 4 * G**4 * var1 == 4 * (G**3 * VL - G**2)
        # Chebyshev with epsilon = 1/(2G^2): 4 G^4 Var / n <= 1/2 iff n >= 8 G^4 Var
        for n in (1, 7, 1000):
            if n >= 8 * G**4 * VL:
                assert 4 * G**4 * VL / n <= F(1, 2)
        checks += 1

# ---------------------------------------------------------------------------
# 6. Printed table (floats): asymptotic ratio coefficient and B_min
# ---------------------------------------------------------------------------
v5f = 45472 / 855
cf = 59 / 3307
print("L   V^L        L*V^L      lim R (C=1,t=3)")
for L in range(2, 16):
    VL = (3307 / 3136) ** L
    Rinf = (3 / (1 * log(2))) * L * v5f * cf * VL   # t/((t-2)ln2) L v5 c V^L, t=3
    print(f"{L:2d}  {VL:10.6f}  {L*VL:10.3f}   {Rinf:10.3f}")

def ratio(B, L, t):
    A = 4 ** L + t * B ** 4 * ((3307 / 3136) ** L) * (cf + 1 / B)
    # N_low/(ln2) = (t-2)(B-1)^2/L * max{(B-L)max(1,B/v5), B^2/(57 v5)}
    N = (t - 2) * log(2) * (B - 1) ** 2 / L * max((B - L) * max(1, B / v5f), B ** 2 / (57 * v5f))
    return A / N

print("\nB_min (smallest B with R(B',L,3) <= K for every B' in [B, 20000]):")
for K in (10, 100):
    row = []
    for L in range(2, 11):
        bmin = None
        for B in range(20000, max(2 * L, 2) - 1, -1):
            if ratio(B, L, 3) <= K:
                bmin = B
            else:
                break
        row.append(f"L={L}:{bmin}")
    print(f"K={K}: " + "  ".join(row))

print(f"\nexact checks passed: {checks}")
