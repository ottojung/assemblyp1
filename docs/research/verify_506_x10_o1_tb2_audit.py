#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-tb2-506.md
(#506 milestone 2, leaf O1, the centered-weight arm for TB).

Written from scratch for the audit; it shares no code with the packet
verifier verify_506_x10_o1_tb2.py (which it only executes as mutated copies
in block [G]).  Standard library only; exact integers and Fractions; no
floating point in any decision.  The total number of checks is pinned in
CHECKS_PINNED and asserted at the end; the first failure aborts.

Blocks
  [A] the inverse-channel kernels G_1, G_2 from K and M (M inverted from K
      by exact linear algebra), the centered kernels G_1^v, G_2^v against
      the raw double sums over *every* pattern of degree 1..4 and every
      letter, the exact achievable value set and maximum mu = 1935/3136,
      mu < V, the Q values and the G_1 bound;
  [B] the tensor expansion of the centered weight, the isolation identity
      N_v = N_phi on three instances (r0 < L twice, r0 = L once) with the
      minimality of r0 and the vanishing of every marginal below it
      re-derived by brute force, and the exact counterexample to the
      "N_u is a multiple of p when e_u = 1" subclaim;
  [C] the chain maximum: for pseudo-random exact words the per-window
      product bound and Sigma_v(k) <= mu^r from the support-sum covariance
      formula, and on a genuine word chain H_k = C^{m0+k} W (window counts
      computed from the words) the rational form, the linear derivative
      numerator, the exact grid maximum and the candidate-set maximum;
  [D] the exact constants: 560 = 60*28/3 recomputed from (T3) and the
      absorption, the L = 400 rows, the crossovers and their sharpness,
      the monotonicity of L mu^L (true for L >= 2, false at L = 1), and
      the comparisons behind Corollaries 3.2-3.4;
  [E] the L = 465 comparison of the old full-window route and the centered
      comparison, with the exact failure factor;
  [F] the cost/band endpoints: r0 (L - span A) maximized over the band,
      the two recorded extremes, and the band 17 <= r0 <= L-2;
  [G] mutations of the packet verifier on copies (statement-level ones
      included), each with its expected outcome.
"""

import contextlib
import io
import os
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ------------------------------------------------------------- the model
EPS = Fraction(1, 20)
ALPHABET = (0, 1, 2, 3)
V = Fraction(3307, 3136)
MU = Fraction(1935, 3136)
CP = 1252698796


def sub(x, y):
    """Symmetric substitution channel K(x, y), x the clean letter."""
    return 1 - EPS if x == y else EPS / 3


def inv(a, y):
    """Inverse channel M(a, y) of the source notes."""
    return Fraction(59, 56) if a == y else Fraction(-1, 56)


def invert_matrix(K):
    """Exact inverse of a square Fraction matrix by Gauss-Jordan."""
    n = len(K)
    M = [[K[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = next(row for row in range(col, n) if M[row][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [z / pv for z in M[col]]
        for row in range(n):
            if row != col and M[row][col] != 0:
                f = M[row][col]
                M[row] = [z - f * w for z, w in zip(M[row], M[col])]
    return [row[n:] for row in M]


def g1_raw(x, a):
    return sum(sub(x, y) * inv(a, y) for y in ALPHABET)


def g2_raw(x, a, b):
    return sum(sub(x, y) * inv(a, y) * inv(b, y) for y in ALPHABET)


# ------------------------------------------------------------- word tools
def windows(X, L):
    n = len(X)
    return [tuple(X[(x + t) % n] for t in range(L)) for x in range(n)]


def window_counter(X, L):
    return Counter(windows(X, L))


def pattern_counter(X, A):
    n = len(X)
    return Counter(tuple(X[(x + a) % n] for a in A) for x in range(n))


def is_primitive(X):
    n = len(X)
    for d in range(1, n):
        if n % d == 0 and all(X[x] == X[x % d] for x in range(n)):
            return False
    return True


def is_simple_cycle(C, L):
    verts = windows(C, L - 1)
    return len(set(verts)) == len(verts)


def minimal_separating(S, C, L):
    """(r0, A, phi) by brute force over every offset set and pattern."""
    h, p = len(S), len(C)
    for r in range(1, L + 1):
        for A in combinations(range(L), r):
            cs, cc = pattern_counter(S, A), pattern_counter(C, A)
            for phi in sorted(set(cs) | set(cc)):
                if p * cs[phi] != h * cc[phi]:
                    return r, A, phi
    return None


def centered(phi):
    return [[Fraction(1 if a == phi[i] else 0) - Fraction(1, 4) for a in ALPHABET]
            for i in range(len(phi))]


def Q_of(v, i, j):
    return sum(v[i][a] * v[j][a] for a in ALPHABET)


def product_frac(it):
    out = Fraction(1)
    for z in it:
        out *= z
    return out


def F_weight(X, A, v):
    return sum(product_frac(v[i][X[(x + a) % len(X)]] for i, a in enumerate(A))
               for x in range(len(X)))


def g1v(v, i, x):
    return sum(v[i][a] * g1_raw(x, a) for a in ALPHABET)


def g2v(v, i, j, x):
    return sum(v[i][a] * v[j][b] * g2_raw(x, a, b)
               for a in ALPHABET for b in ALPHABET)


def lcg(seed, cap):
    """Deterministic pseudo-random integer source (no `random` module)."""
    state = seed
    while True:
        state = (1103515245 * state + 12345) % (2 ** 31)
        yield state % cap


# ================================================================ block [A]
def block_A():
    # K and its exact inverse M from the model
    K = [[sub(x, y) for y in ALPHABET] for x in ALPHABET]
    Kinv = invert_matrix(K)
    for a in ALPHABET:
        for y in ALPHABET:
            check(Kinv[a][y] == inv(a, y), "M is the exact inverse of K")
    for x in ALPHABET:
        for a in ALPHABET:
            check(g1_raw(x, a) == (1 if x == a else 0), "G1 raw")
            check(abs(g1_raw(x, a)) <= 1, "G1 raw bound")
            for b in ALPHABET:
                val = g2_raw(x, a, b)
                if a == b:
                    check(val == (V if x == a else Fraction(59, 3136)), "G2 diagonal")
                else:
                    check(val == (Fraction(-57, 3136) if x in (a, b)
                                  else Fraction(-1, 3136)), "G2 off-diagonal")
                check(abs(val) <= V, "G2 raw bound")

    # every pattern of degree 1..4, every letter, every index pair
    values = set()
    for r in range(1, 5):
        for phi in product(ALPHABET, repeat=r):
            v = centered(phi)
            for i in range(r):
                check(sum(v[i][a] for a in ALPHABET) == 0, "A_i = 0")
                for j in range(r):
                    Q = Q_of(v, i, j)
                    check(Q == (Fraction(3, 4) if (i == j or phi[i] == phi[j])
                                else Fraction(-1, 4)), "Q value")
                    for x in ALPHABET:
                        check(g1v(v, i, x) == v[i][x], "G1^v closed form")
                        check(abs(g1v(v, i, x)) <= Fraction(3, 4), "G1^v bound")
                        direct = g2v(v, i, j, x)
                        closed = Fraction(15, 14) * v[i][x] * v[j][x] + Fraction(15, 784) * Q
                        check(direct == closed, "G2^v closed form")
                        values.add(direct)
    check(values == {MU, Fraction(-645, 3136), Fraction(195, 3136),
                     Fraction(255, 3136)}, "exactly the four kernel values")
    check(max(abs(z) for z in values) == MU, "exact kernel maximum")
    check(MU < V, "mu < V")
    check(V == (1 - EPS) * Fraction(59, 56) ** 2 + EPS * Fraction(-1, 56) ** 2,
          "V from the base identity")


# ================================================================ block [B]
def block_B():
    # the tensor expansion of the centered weight, as functions on letters
    for r in range(1, 5):
        for phi in product(ALPHABET, repeat=r):
            v = centered(phi)
            for letters in product(ALPHABET, repeat=r):
                left = product_frac(v[i][letters[i]] for i in range(r))
                right = Fraction(0)
                for k in range(r + 1):
                    for T in combinations(range(r), k):
                        if all(letters[i] == phi[i] for i in T):
                            right += Fraction(-1, 4) ** (r - k)
                check(left == right, "tensor expansion")

    instances = [
        # (L, S, C): r0 < L
        (2, [0, 0, 1], [0, 1]),
        (3, [0, 0, 0, 0, 1, 1], [0, 0, 1]),
        # r0 = L, the tbdec Proposition 4.3 instance (C not simple)
        (3, [0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 1, 1]),
    ]
    for L, S, C in instances:
        h, p = len(S), len(C)
        check(is_primitive(S), "instance S primitive")
        r0, A, phi = minimal_separating(S, C, L)
        check(r0 is not None, "instance separates")
        check(minimal_separating(S, C, r0 - 1) is None if r0 > 1 else True,
              "r0 minimal")
        # every marginal below r0 vanishes
        for r in range(1, r0):
            for B in combinations(range(L), r):
                cs, cc = pattern_counter(S, B), pattern_counter(C, B)
                for psi in set(cs) | set(cc):
                    check(p * cs[psi] == h * cc[psi], "marginal below r0")
        v = centered(phi)
        Nv = abs(p * F_weight(S, A, v) - h * F_weight(C, A, v))
        Nphi = abs(p * pattern_counter(S, A)[phi] - h * pattern_counter(C, A)[phi])
        check(Nv == Nphi, "isolation identity")
        check(Nv >= 1, "separating numerator at least one")
        if r0 == L:
            # full-window case: N_e = p |D(e)| with D = c_S - (h/p) c_C
            csL, ccL = window_counter(S, L), window_counter(C, L)
            e = max(set(csL) | set(ccL),
                    key=lambda w: (abs(csL[w] - Fraction(h, p) * ccL[w]), w))
            D = Fraction(csL[e]) - Fraction(h, p) * ccL[e]
            check(D != 0, "full-window D nonzero")
            check(Nv == p * abs(D), "full-window N_e = p |D(e)|")

    # "N_u is a nonzero multiple of p when e_u = 1" is false:
    # C = 0010 (p = 4, simple at L = 4), u = 1 appears once in C, S = C W
    # with W = 1 has h = 5 and N_u = |4*2 - 5| = 3, not a multiple of 4.
    C = [0, 0, 1, 0]
    W = [1]
    S = C + W
    check(is_simple_cycle(C, 4) and is_primitive(C), "counterexample C simple")
    u = (1,)
    check(pattern_counter(C, (0,))[u] == 1, "counterexample e_u = 1")
    Nu = abs(len(C) * pattern_counter(S, (0,))[u]
             - len(S) * pattern_counter(C, (0,))[u])
    check(Nu == 3, "counterexample N_u = 3")
    check(Nu % len(C) != 0, "counterexample N_u not a multiple of p")

    # enlarging A: the first surviving term is at order r0, not r0+1
    L = 3
    S = [0, 0, 1, 1]
    C = [0, 1]
    r0, A, phi = minimal_separating(S, C, L)
    check(r0 == 2 and A == (0, 1), "enlarging instance pinned")
    check(len(phi) == 2, "enlarging pattern degree")
    A2 = A + (2,)
    phi2 = phi + (0,)
    vA2 = centered(phi2)
    E = Counter()
    for e in set(window_counter(S, L)) | set(window_counter(C, L)):
        E[e] = Fraction(window_counter(S, L)[e]) - Fraction(len(S), len(C)) * window_counter(C, L)[e]
    first = None
    for k in range(len(A2) + 1):
        for T in combinations(range(len(A2)), k):
            marg = sum(val for e, val in E.items()
                       if all(e[A2[i]] == phi2[i] for i in T))
            coef = Fraction(-1, 4) ** (len(A2) - k)
            if marg != 0:
                check(k >= r0, "no surviving term below r0")
                if first is None:
                    first = k
                if T == tuple(range(len(A))):
                    check(coef == Fraction(-1, 4), "coefficient at order r0")
                    check(k == r0, "the subset A survives at order r0")
    check(first == r0, "first surviving order is r0")


# ================================================================ block [C]
def window_product(w, A, v, j, jp):
    val = Fraction(1)
    for t in range(len(w)):
        i1 = [i for i, a in enumerate(A) if a + j == t]
        i2 = [i for i, a in enumerate(A) if a + jp == t]
        if i1 and i2:
            val *= g2v(v, i1[0], i2[0], w[t])
        elif i1:
            val *= g1v(v, i1[0], w[t])
        elif i2:
            val *= g1v(v, i2[0], w[t])
    return val


def placement_sum(cX, A, v, j, jp):
    return sum(mult * window_product(w, A, v, j, jp) for w, mult in cX.items())


def block_C():
    rng = lcg(20261221, 1 << 20)
    for _ in range(6):
        L = 4 + next(rng) % 4
        H = 2 * L + 1 + next(rng) % (2 * L)
        X = [next(rng) % 4 for _ in range(H)]
        r = 1 + next(rng) % 4
        A = tuple(sorted(set([0] + [1 + next(rng) % (L - 1) for _ in range(r - 1)])))
        r = len(A)
        phi = tuple(next(rng) % 4 for _ in range(r))
        v = centered(phi)
        q = L - A[-1]
        cX = window_counter(X, L)
        mean = F_weight(X, A, v) / H
        ez2 = Fraction(0)
        for j in range(q):
            for jp in range(q):
                ez2 += placement_sum(cX, A, v, j, jp) / H
        ez2 /= q * q
        check(ez2 - mean ** 2 <= MU ** r, "Sigma <= mu^r on a random word")
        for j in range(q):
            for jp in range(q):
                absum = Fraction(0)
                for w, mult in cX.items():
                    val = window_product(w, A, v, j, jp)
                    check(abs(val) <= MU ** r, "per-window product bound")
                    absum += mult * abs(val)
                check(absum / H <= MU ** r, "averaged absolute product bound")

    # a genuine word chain: C simple, H_k = C^{m0+k} W, windows from words
    C = [0, 1, 0, 0]
    W = [1, 1, 0]
    L = 4
    m0 = 2
    check(is_simple_cycle(C, L) and is_primitive(C), "chain C simple")
    A = (0, 2)
    phi = (1, 1)
    v = centered(phi)
    q = L - A[-1]
    Hs = [C * (m0 + k) + W for k in range(6)]
    c0 = window_counter(Hs[0], L)
    cC = window_counter(C, L)
    for k in range(6):
        scaled = Counter({e: k * m for e, m in cC.items()})
        check(window_counter(Hs[k], L) == c0 + scaled, "word chain identity")
    Hm = len(Hs[0])
    p = len(C)

    Acoef = sum(placement_sum(c0, A, v, j, jp)
                for j in range(q) for jp in range(q)) / q ** 2
    Bcoef = sum(placement_sum(cC, A, v, j, jp)
                for j in range(q) for jp in range(q)) / q ** 2
    a = F_weight(Hs[0], A, v)
    b = F_weight(C, A, v)
    n2 = Bcoef * p - b ** 2
    n1 = Acoef * p + Bcoef * Hm - 2 * a * b
    n0 = Acoef * Hm - a ** 2
    vals = []
    for k in range(6):
        Hk = Hm + k * p
        cX = window_counter(Hs[k], L)
        direct = sum(placement_sum(cX, A, v, j, jp)
                     for j in range(q) for jp in range(q)) / (q * q * Hk)
        mean = F_weight(Hs[k], A, v) / Hk
        direct -= mean ** 2
        rational = (Acoef + k * Bcoef) / Hk - (a + k * b) ** 2 / Hk ** 2
        check(direct == rational, "chain rational form on words")
        check(F_weight(Hs[k], A, v) == a + k * b, "chain affinity")
        check(rational <= MU ** len(A), "chain value <= mu^r")
        # derivative numerator of N(k)/D(k)^2 equals its linear display
        Nk = n2 * k * k + n1 * k + n0
        Nd = 2 * n2 * k + n1
        Dk = Hm + k * p
        Qk = Nd * Dk - 2 * Nk * p
        check(Qk == (2 * n2 * Hm - p * n1) * k + (n1 * Hm - 2 * p * n0),
              "Q linear display")
        vals.append(rational)
    check(Hm == 11 and p == 4, "chain lengths")
    vmax = max(vals)
    check(vmax <= MU ** len(A), "chain maximum <= mu^r")
    check(vals[0] == vmax, "chain maximum at k = 0")
    denom = 2 * n2 * Hm - p * n1
    check(denom != 0, "candidate-set denominator nonzero")
    kstar = Fraction(2 * p * n0 - n1 * Hm, denom)
    cand = {0, 5}
    for z in (kstar.numerator // kstar.denominator,
              -(-kstar.numerator // kstar.denominator)):
        if 0 <= z <= 5:
            cand.add(z)
    grid = [(Acoef + k * Bcoef) / (Hm + k * p) - (a + k * b) ** 2 / (Hm + k * p) ** 2
            for k in range(6)]
    check(max(grid) == max(grid[k] for k in cand), "candidate set attains maximum")


# ================================================================ block [D]
def block_D():
    # 560 from (T3): m G^2 >= 60 V U^4 and absorption m >= 3 C_eff U^4/(28 L):
    # G^2 >= 60 V U^4 / m = (60*28/3) L V / C_eff = 560 L V / C_eff.
    check(Fraction(60) * Fraction(28, 3) == 560, "560 = 60*28/3")

    # L = 400 rows of Sec. 3.3
    for r in (3, 4, 16, 399, 400):
        check(560 * 400 * MU ** r <= CP, f"L = 400 comparison r = {r}")
    check(MU ** 400 < Fraction(2, 10 ** 84), "mu^400 < 2e-84")
    check(MU ** 400 >= Fraction(1, 10 ** 84), "mu^400 >= 1e-84")
    check(Fraction(560 * 400) * MU ** 3 < 52622, "mu^3 row upper")
    check(Fraction(560 * 400) * MU ** 3 > 52621, "mu^3 row lower")
    check(Fraction(560 * 400) * MU ** 4 < 32469, "mu^4 row upper")
    check(Fraction(560 * 400) * MU ** 4 > 32468, "mu^4 row lower")
    check(Fraction(560 * 400) * MU ** 16 < 99, "mu^16 row upper")
    check(Fraction(560 * 400) * MU ** 16 > 98, "mu^16 row lower")

    # crossovers with sharpness
    for r, pinned in ((3, 9522344), (4, 15432595), (16, 5067339331)):
        x = Fraction(CP, 560) / MU ** r
        check(x.numerator // x.denominator == pinned, f"crossover r = {r}")
        check(560 * pinned * MU ** r <= CP, f"crossover holds r = {r}")
        check(560 * (pinned + 1) * MU ** r > CP, f"crossover sharp r = {r}")

    # L mu^L: decreasing for L >= 2 (mu < 2/3 <= L/(L+1)), not at L = 1
    check(MU < Fraction(2, 3), "mu < 2/3")
    check(2 * MU ** 2 > MU, "L mu^L increases from L = 1")
    for L in (2, 3, 400, 401, 1000):
        check((L + 1) * MU ** (L + 1) < L * MU ** L, f"L mu^L decreasing at {L}")
    check(MU < Fraction(400, 401), "mu < 400/401")

    # Corollaries 3.2 (r0 = L) and 3.3 (r0 = L-1) at L = 400
    check(560 * 400 * MU ** 400 <= CP, "Corollary 3.2 at L = 400")
    check(560 * 400 * MU ** 399 <= CP, "Corollary 3.3 at L = 400")
    for L in range(400, 1201):
        check(560 * L * MU ** L <= CP, f"Corollary 3.2 at {L}")
        check(560 * L * MU ** (L - 1) <= CP, f"Corollary 3.3 at {L}")

    # Corollary 3.4
    check(560 * 5067339331 * MU ** 16 <= CP, "Cor 3.4 last L holds")
    check(560 * 5067339332 * MU ** 16 > CP, "Cor 3.4 next L fails")


# ================================================================ block [E]
def block_E():
    L = 465
    d0 = Fraction(560 * L, CP) * V ** L * (Fraction(1, L) + Fraction(59, 3307))
    check(d0 > L ** 2, "old route fails at L = 465")
    ratio = d0 / L ** 2
    check(ratio > 1, "failure factor above 1")
    check(ratio < Fraction(102, 100), "failure factor below 1.02")
    check(ratio.numerator * 10 ** 5 // ratio.denominator == 101337,
          "failure factor digits 1.01337")
    check(Fraction(560 * (L - 1), CP) * V ** (L - 1)
          * (Fraction(1, L - 1) + Fraction(59, 3307)) <= (L - 1) ** 2,
          "old route holds at L = 464")
    check(Fraction(560 * L, CP) * MU ** L <= 1, "centered route holds at L = 465")
    check(Fraction(560 * L, CP) * MU ** L < Fraction(10, 10 ** 101),
          "centered value below 1e-100")


# ================================================================ block [F]
def block_F():
    L = 400
    # cost r0 q with q = L - span A <= L - r0 + 1
    costs = {r: r * (L - r + 1) for r in range(17, L - 1)}
    check(max(costs.values()) == 40200, "max r0 q over the band")
    check(max(costs.values()) == Fraction(1005, 10) * L, "100.5 L")
    check(costs[200] == 40200 and costs[201] == 40200, "max at 200 and 201")
    check(17 * 384 == 6528, "r0 = 17, span 16 cost")
    check(Fraction(6528, L) == Fraction(408, 25), "16.32 L")
    # band endpoints: r0 > 16 (fixed-degree import), r0 <= L (import),
    # r0 != L and r0 != L-1 (Corollaries 3.2-3.3), r0 an integer
    check(17 == 16 + 1 and L - 2 == L - 1 - 1, "band endpoints")
    check(560 * 400 * MU ** 17 <= CP, "centered threshold passes at r0 = 17")
    x = Fraction(CP, 560) / MU ** 17
    check(x.numerator // x.denominator == 8212494130, "r0 = 17 crossover pin")
    check(560 * 8212494130 * MU ** 17 <= CP, "r0 = 17 crossover holds")
    check(560 * 8212494131 * MU ** 17 > CP, "r0 = 17 crossover sharp")


# ================================================================ block [G]
def block_G():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "verify_506_x10_o1_tb2.py")
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    mutations = [
        ("kernel maximum constant", "MU = Fraction(1935, 3136)",
         "MU = Fraction(1935, 3137)", "caught"),
        ("mu < V reversed", 'check(MU < V, "mu < V")',
         'check(MU > V, "mu < V")', "caught"),
        ("assay constant C'", "CP = 1252698796", "CP = 1252698797", "caught"),
        ("G2^v closed form", "Fraction(15, 14) * v[i][x] * v[j][x]",
         "Fraction(15, 13) * v[i][x] * v[j][x]", "caught"),
        ("isolation instance", '    L = 3\n    S = list(map(int, "0011"))',
         '    L = 3\n    S = list(map(int, "0010"))', "caught"),
        ("isolation numerator pin", 'check(Nv == 2, "instance numerator pinned")',
         'check(Nv == 3, "instance numerator pinned")', "caught"),
        ("chain maximum pin", "Fraction(133425, 19668992)",
         "Fraction(133425, 19668993)", "caught"),
        ("crossover r = 3 pin", "(3, 9522344)", "(3, 9522345)", "caught"),
        ("crossover r = 16 pin", "(16, 5067339331)", "(16, 5067339330)", "caught"),
        ("L = 465 comparison", "    L = 465\n", "    L = 464\n", "caught"),
        ("failure factor digits", "== 101337,", "== 101338,", "caught"),
        ("threshold mutation", "x600 = Fraction(CP, 600) / MU ** 3",
         "x600 = Fraction(CP, 560) / MU ** 3", "caught"),
        ("pinned check total", "CHECKS_PINNED = 382", "CHECKS_PINNED = 381", "caught"),
        ("statement-level negation", 'check(direct == closed, "G2 closed form")',
         'check(direct != closed, "G2 closed form")', "caught"),
        ("weakened chain bound", 'check(rational <= MU ** r, "chain maximum bound")',
         'check(rational <= MU ** (r + 1), "chain maximum bound")', "survives"),
    ]
    for name, old, new, expected in mutations:
        check(src.count(old) == 1, f"mutation anchor unique: {name}")
        mutated = src.replace(old, new, 1)
        ns = {"__name__": "mutated_packet_verifier"}
        outcome = "survives"
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                exec(compile(mutated, path, "exec"), ns)
                ns["main"]()
        except Exception:
            outcome = "caught"
        check(outcome == expected, f"mutation outcome: {name}")


# ================================================================ main
CHECKS_PINNED = 135815


def main():
    print("[A] centered kernels from the substitution matrix")
    block_A()
    print("[B] tensor expansion and isolation identity")
    block_B()
    print("[C] chain maximum and the rational chain form")
    block_C()
    print("[D] exact constants and crossovers")
    block_D()
    print("[E] the L = 465 comparison")
    block_E()
    print("[F] cost and band endpoints")
    block_F()
    print("[G] mutations of the packet verifier")
    block_G()
    print(f"{CHECKS} exact checks")
    assert CHECKS == CHECKS_PINNED, (CHECKS, CHECKS_PINNED)
    print("OK")


if __name__ == "__main__":
    main()
