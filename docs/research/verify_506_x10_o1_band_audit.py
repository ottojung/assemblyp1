#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-band-506.md (#506, milestone 2, leaf O1).

Written for the audit x10-o1-band-506-review.md, with no code reuse from the
packet verifier verify_506_x10_o1_band.py.  Standard library only; exact
integers and Fractions; no floating point in any decision.  Every block
failure is fatal; the total check count is pinned and asserted at the end.

Blocks:
  [A] the channel, its exact inverse, the raw and centered kernels, the
      uncentered kernel G_2^{u_c,u_c} and the exact maxima mu and M(beta);
  [B] the padded numerator identity on an explicit small instance, with the
      lower-marginal vanishing checked (not assumed);
  [C] the chain maximum on a pinned chain: rational form against the support
      sums, and the bound mu^{r0} M(beta);
  [D] the exact crossovers of the padded and unpadded J* criteria;
  [E] the localization function of Proposition 4.1 for several (L, r0);
  [F] the R3 arithmetic of Proposition 4.3 at L = 400 and the slope bound;
  [G] S_401: window-multiset identity, pair balance, simplicity and the
      full-span separating triples at the pinned multiplicity;
  [H] the L = 5 census and the r0 = 2 mechanism instance (whose recorded
      "pair-balanced" label is refuted exactly here);
  [I] the full-window joint family: exact moments against read enumeration,
      the covariance-matrix identity, and the exact optimal ratio;
  [J] the cost inequalities of the four padded weights;
  [K] scope text: no axiom/sorry/admit, the pinned check total is quoted;
  [L] mutations of the packet verifier on copies (each expected to be
      rejected).

Completeness of the exhaustive statements is only for the stated bounds.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def ck_eq(got, want, msg):
    ck(got == want, "%s: got %r, want %r" % (msg, got, want))


# ---------------------------------------------------------------------------
# exact linear algebra over the rationals
# ---------------------------------------------------------------------------
def solve_linear(mat, rhs):
    """Solve mat * x = rhs exactly by Gauss-Jordan; mat is a list of lists."""
    n = len(mat)
    aug = [[Fr(x) for x in row] + [Fr(rhs[i])] for i, row in enumerate(mat)]
    for col in range(n):
        pivot = next((i for i in range(col, n) if aug[i][col] != 0), None)
        if pivot is None:
            raise ValueError("singular")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        lead = aug[col][col]
        aug[col] = [x / lead for x in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] != 0:
                f = aug[i][col]
                aug[i] = [x - f * y for x, y in zip(aug[i], aug[col])]
    return [aug[i][n] for i in range(n)]


def invert(mat):
    n = len(mat)
    cols = [solve_linear(mat, [Fr(1) if i == j else Fr(0) for i in range(n)])
            for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------------------
# [A] the channel and the kernels
# ---------------------------------------------------------------------------
AB = "ACGT"
SUB = Fr(1, 20)


def chan(x, y):
    return 1 - SUB if x == y else SUB / 3


K4 = [[chan(x, y) for y in AB] for x in AB]
M4 = invert(K4)
V = Fr(3307, 3136)
MU = Fr(1935, 3136)


def kernel_g1(x, a):
    return sum(chan(x, y) * M4[AB.index(a)][AB.index(y)] for y in AB)


def kernel_g2(x, a, b):
    return sum(chan(x, y) * M4[AB.index(a)][AB.index(y)]
               * M4[AB.index(b)][AB.index(y)] for y in AB)


def centered(letter):
    return {l: (Fr(1) if l == letter else Fr(0)) - Fr(1, 4) for l in AB}


def uncentered(letter, beta):
    return {l: (Fr(1) if l == letter else Fr(0)) - beta for l in AB}


def g2_vec(vec_i, vec_i2, x):
    return sum(vec_i[a] * vec_i2[b] * kernel_g2(x, a, b) for a in AB for b in AB)


def block_a():
    for x in AB:
        ck_eq(sum(chan(x, y) for y in AB), 1, "channel row sums to one")
    for a in AB:
        for b in AB:
            ck_eq(sum(K4[AB.index(a)][y] * M4[AB.index(b)][y]
                      for y in range(4)),
                  Fr(1) if a == b else Fr(0), "M is the exact inverse")
    # raw kernels: V on the diagonal, 59/3136 equal off the diagonal,
    # -57/3136 when exactly one of a,b is x, -1/3136 otherwise
    for x in AB:
        for a in AB:
            for b in AB:
                if a == b == x:
                    want = V
                elif a == b:
                    want = Fr(59, 3136)
                elif x in (a, b):
                    want = Fr(-57, 3136)
                else:
                    want = Fr(-1, 3136)
                ck_eq(kernel_g2(x, a, b), want, "raw G_2 value")
            ck_eq(kernel_g1(x, a), Fr(1) if x == a else Fr(0), "raw G_1")
            ck_eq(sum(kernel_g2(x, a, b) for b in AB),
                  Fr(1) if x == a else Fr(0), "G_2 support sum over b")
        ck_eq(sum(kernel_g2(x, a, b) for a in AB for b in AB), 1,
              "G_2 total support sum")
    # centered kernel: closed form against the double sum, for every pattern
    # of degree <= 3 and every index pair; the exact maximum is mu
    seen = []
    for deg in (1, 2, 3):
        for phi in product(AB, repeat=deg):
            vecs = [centered(phi[i]) for i in range(deg)]
            for i in range(deg):
                for i2 in range(deg):
                    qi = sum(vecs[i][l] * vecs[i2][l] for l in AB)
                    for x in AB:
                        direct = g2_vec(vecs[i], vecs[i2], x)
                        closed = (Fr(15, 14) * vecs[i][x] * vecs[i2][x]
                                  + Fr(15, 784) * qi)
                        ck_eq(direct, closed, "centered closed form")
                        seen.append(abs(direct))
    ck_eq(max(seen), MU, "mu is the exact centered maximum")
    ck(MU < V, "mu < V")
    # the uncentered kernel at the extra offset
    for beta in (Fr(1024), Fr(29, 56), Fr(1, 2)):
        cap = beta * beta + Fr(59, 3136)
        top = Fr(0)
        for c in AB:
            uc = uncentered(c, beta)
            for x in AB:
                direct = sum(uc[a] * uc[b] * kernel_g2(x, a, b)
                             for a in AB for b in AB)
                closed = kernel_g2(x, c, c) - 2 * beta * (1 if x == c else 0) \
                    + beta * beta
                ck_eq(direct, closed, "u_c closed form")
                top = max(top, direct)
        if beta >= Fr(29, 56):
            ck_eq(top, cap, "M(beta) is the exact maximum")
        else:
            ck(top > cap, "beta < 29/56 is not sufficient")
    ck_eq(V - Fr(59, 3136), Fr(29, 28), "the beta threshold is V - 59/3136")
    ck_eq(Fr(29, 28), 2 * Fr(29, 56), "29/28 = 2 * 29/56")


# ---------------------------------------------------------------------------
# circular-word helpers
# ---------------------------------------------------------------------------
def cyc_windows(w, L):
    n = len(w)
    return [tuple(w[(x + i) % n] for i in range(L)) for x in range(n)]


def proj(w, A):
    n = len(w)
    return Counter(tuple(w[(x + a) % n] for a in A) for x in range(n))


def diff_windows(S, C, L):
    """E = c_S - (h/p) c_C as a dictionary over all length-L windows."""
    h, p = len(S), len(C)
    cS, cC = Counter(cyc_windows(S, L)), Counter(cyc_windows(C, L))
    keys = set(cS) | set(cC)
    return {e: Fr(cS[e]) - Fr(h, p) * cC[e] for e in keys}


def marginal(E, A, pat):
    """T_A(E) at the pattern pat, given in the order of A."""
    A = tuple(A)
    return sum(val * (1 if all(e[A[j]] == pat[j] for j in range(len(A))) else 0)
               for e, val in E.items())


def is_primitive(w):
    n = len(w)
    return not any(n % d == 0 and all(w[i] == w[i % d] for i in range(n))
                   for d in range(1, n))


def binary_necklaces(n):
    seen = set()
    for x in range(2 ** n):
        w = tuple((x >> i) & 1 for i in range(n))
        if is_primitive(w):
            seen.add(min(tuple(w[(i + d) % n] for i in range(n))
                         for d in range(n)))
    return sorted(seen)


def simple_cycles(support, verts, L):
    """All simple cycles of the spectrum graph, once each, as vertex lists."""
    nxt = {}
    for e in support:
        nxt.setdefault(e[:L - 1], []).append(e[1:])
    out = []
    for start in sorted(verts):
        stack = [(start, [start])]
        while stack:
            u, path = stack.pop()
            for v in nxt.get(u, []):
                if v == start:
                    out.append(tuple(path))
                elif v > start and v not in path:
                    stack.append((v, path + [v]))
    return out


def first_separating(S, C, L):
    """The first separating offset set at the minimal degree and its span."""
    h, p = len(S), len(C)
    for r in range(1, L + 1):
        found = []
        for A in combinations(range(L), r):
            pS, pC = proj(S, A), proj(C, A)
            for phi in sorted(set(pS) | set(pC)):
                if pS[phi] * p != pC[phi] * h:
                    found.append((A, phi, max(A) - min(A)))
                    break
        if found:
            return r, found
    return None, []


# ---------------------------------------------------------------------------
# [B] the padded numerator identity on an explicit instance
# ---------------------------------------------------------------------------
def block_b():
    L = 4
    S, C = "CACAAAAA", "AACA"
    h, p = len(S), len(C)
    r0, seps = first_separating(S, C, L)
    ck_eq(r0, 2, "instance minimal degree")
    A, phi = seps[0][0], dict(zip(seps[0][0], seps[0][1]))
    ck(max(A) - min(A) <= L - 2, "instance has a clustered separating set")
    d = -min(A)
    Ap = tuple(sorted(a + d for a in A))
    phip = {a + d: phi[a] for a in A}
    ck_eq(Ap[0], 0, "translation puts 0 into A'")
    ck(L - 1 not in Ap, "translation stays in [0, L-2]")
    B = Ap + (L - 1,)
    ck_eq(len(B), r0 + 1, "padded size r0 + 1")
    E = diff_windows(S, C, L)
    # the lower marginals vanish - checked, not assumed
    for size in range(r0):
        for T in combinations(Ap, size):
            for pat in set(tuple(e[a] for a in T) for e in E):
                ck_eq(marginal(E, T, pat), 0, "lower marginal vanishes")
    T_A = marginal(E, Ap, tuple(phip[a] for a in Ap))
    ck(T_A != 0, "A' separates")
    beta = Fr(1024)
    total = Fr(0)
    nums = []
    for c in AB:
        weight = {a: centered(phip[a]) for a in Ap}
        weight[L - 1] = uncentered(c, beta)
        Fh = sum(product_of(weight, S, x) for x in range(h))
        Fc = sum(product_of(weight, C, x) for x in range(p))
        val = Fh - Fr(h, p) * Fc
        pairing = sum(E[e] * product_of(weight, e, 0) for e in E)
        ck_eq(pairing, val, "pairing form equals the F_v form")
        ck_eq(Fr(p) * val, Fr(p) * Fh - Fr(h) * Fc, "p times the numerator")
        total += val
        nums.append(abs(Fr(p) * val))
    ck_eq(total, (1 - 4 * beta) * T_A, "family sum over the four weights")
    ck(max(nums) >= (4 * beta - 1) / 4, "padded lower bound")


def product_of(weight, word, x):
    n = len(word)
    out = Fr(1)
    for pos, vec in weight.items():
        out *= vec[word[(x + pos) % n]]
    return out


# ---------------------------------------------------------------------------
# [C] the chain maximum on a pinned chain
# ---------------------------------------------------------------------------
def block_c():
    L = 4
    S, C = "CACAAAAA", "AACA"
    h, p = len(S), len(C)
    r0, seps = first_separating(S, C, L)
    ck_eq(r0, 2, "chain instance minimal degree")
    A, phi = seps[0][0], dict(zip(seps[0][0], seps[0][1]))
    d = -min(A)
    Ap = tuple(sorted(a + d for a in A))
    phip = {a + d: phi[a] for a in A}
    B = Ap + (L - 1,)
    ck(max(B) <= L - 1, "padded set inside the window")
    beta = Fr(1024)
    cap = MU ** r0 * (beta * beta + Fr(59, 3136))
    cS = Counter(cyc_windows(S, L))
    cC = Counter(cyc_windows(C, L))
    Hminus = h
    Kmax = 3
    for c in AB:
        weight = {a: centered(phip[a]) for a in Ap}
        weight[L - 1] = uncentered(c, beta)
        # U_{0,0}(X) = sum_w c_X(w) prod_t G^{v_t,v_t}(w_t)
        def uu(X):
            tot = Fr(0)
            for w, mult in X.items():
                prod = Fr(1)
                for pos, vec in weight.items():
                    prod *= g2_vec(vec, vec, w[pos])
                tot += mult * prod
            return tot
        Acoef = uu(cS)
        Bcoef = uu(cC)
        a = sum(product_of(weight, S, x) for x in range(h))
        b = sum(product_of(weight, C, x) for x in range(p))
        for k in range(Kmax + 1):
            Hk = Hminus + k * p
            chain = Counter(cS)
            for w, mult in cC.items():
                chain[w] += k * mult
            ck_eq(sum(chain.values()), Hk, "chain multiset total")
            rational = (Acoef + k * Bcoef) / Hk - (a + k * b) ** 2 / Hk ** 2
            # independent evaluation of the same variance through the read law
            mu = read_law(chain, Hk, L)
            u = {y: prod_m(weight, y) for y in mu}
            direct = (sum(mu[y] * u[y] ** 2 for y in mu)
                      - sum(mu[y] * u[y] for y in mu) ** 2)
            ck_eq(rational, direct, "rational chain form")
            ck(rational <= cap, "chain maximum under mu^r0 M(beta)")


def prod_m(weight, y):
    out = Fr(1)
    for pos, vec in weight.items():
        out *= sum(vec[a] * M4[AB.index(a)][AB.index(y[pos])] for a in AB)
    return out


def read_law(chain, H, L):
    """Law of one read window from the candidate window multiset `chain`."""
    out = {}
    for y in product(AB, repeat=L):
        tot = Fr(0)
        for x, mult in chain.items():
            prod = Fr(mult, H)
            for i in range(L):
                prod *= chan(x[i], y[i])
            tot += prod
        out[y] = tot
    return out


# ---------------------------------------------------------------------------
# [D] the exact crossovers
# ---------------------------------------------------------------------------
C_PRIME = 1252698796
C_Q3 = 22548731222


def max_L(r0, ceff, scale):
    """Largest L with 560 L mu^r0 <= scale * ceff (scale = f or 1)."""
    lo, hi = 1, 1
    while 560 * hi * MU ** r0 <= scale * ceff:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if 560 * mid * MU ** r0 <= scale * ceff:
            lo = mid
        else:
            hi = mid - 1
    return lo


def block_d():
    beta = 1024
    mbeta = beta * beta + Fr(59, 3136)
    f = Fr(4 * beta - 1) ** 2 / (16 * mbeta)
    ck_eq(f, Fr(219115260, 219222293), "the padding factor f")
    rows = {(17, C_PRIME): 8208484465, (17, C_Q3): 147753722246,
            (18, C_PRIME): 13303259578, (19, C_PRIME): 21560218108}
    for (r0, ceff), pinned in rows.items():
        ck_eq(max_L(r0, ceff, f), pinned, "padded crossover")
        ck(560 * pinned * MU ** r0 <= f * ceff, "passes at the pin")
        ck(560 * (pinned + 1) * MU ** r0 > f * ceff, "fails above the pin")
    ck_eq(max_L(17, C_PRIME, 1), 8212494130, "unpadded r0 = 17 crossover")
    ck_eq(max_L(16, C_PRIME, 1), 5067339331, "unpadded r0 = 16 crossover")
    ck(max_L(17, C_Q3, 1) > max_L(17, C_Q3, f), "C_Q(3) padded below unpadded")
    ck(8208484465 < 8212494130, "the padded r0 = 17 row is below the unpadded one")
    ck(8208484465 < 13303259578, "the r0 = 17 row is binding")
    # monotone in r0: the r0 = 17 row covers every r0 >= 17
    for r0 in range(18, 60):
        ck(560 * 8208484465 * MU ** r0 <= f * C_PRIME, "band covered up to L = 8208484465")


# ---------------------------------------------------------------------------
# [E] the localization function of Proposition 4.1
# ---------------------------------------------------------------------------
def block_e():
    cases = [(4, 3), (5, 3), (5, 4), (6, 3)]
    for (L, r0) in cases:
        families = []
        families.append([(Fr(1), Fr(1), Fr(-1), Fr(-1))] * r0)
        families.append([tuple(Fr(1) if j == i % 4 else (Fr(-1) if j == (i + 1) % 4
                          else Fr(0)) for j in range(4)) for i in range(r0)])
        for fam in families:
            vecs = [{l: fam[i][j] for j, l in enumerate(AB)} for i in range(r0)]
            for vec in vecs:
                ck_eq(sum(vec.values()), 0, "zero letter sum")
            prod_nonzero = any(all(vecs[i][pat[i]] != 0 for i in range(r0))
                               for pat in product(AB, repeat=r0))
            ck(prod_nonzero, "product not identically zero")
            subsets = [A for size in range(r0 + 1)
                       for A in combinations(range(L), size)]
            margins = {A: Counter() for A in subsets}
            for e in product(AB, repeat=L):
                val = Fr(1)
                for i in range(r0):
                    val *= vecs[i][e[i]]
                for A in subsets:
                    margins[A][tuple(e[a] for a in A)] += val
            for A in subsets:
                if len(A) < r0:
                    ck(all(val == 0 for val in margins[A].values()),
                       "marginal below r0 vanishes")
                elif max(A) - min(A) > r0 - 1:
                    ck(all(val == 0 for val in margins[A].values()),
                       "marginal of large span vanishes")
            A0 = tuple(range(r0))
            nonzero = 0
            for pat in product(AB, repeat=r0):
                want = 4 ** (L - r0)
                for i in range(r0):
                    want *= vecs[i][pat[i]]
                ck_eq(margins[A0][pat], want, "exact localized marginal")
                nonzero += 1 if margins[A0][pat] != 0 else 0
            ck(nonzero > 0, "the localized marginal is nonzero")


# ---------------------------------------------------------------------------
# [F] the R3 arithmetic of Proposition 4.3
# ---------------------------------------------------------------------------
def block_f():
    L = 400
    val = Fr(L * L) * V ** L
    num, den = val.numerator, val.denominator
    k = math_isqrt(num // den)
    while k * k * den < num:
        k += 1
    ck_eq(k, 16356417, "K at L = 400")
    ck(k * k * den >= num and (k - 1) * (k - 1) * den < num, "K is minimal")
    x = 4 ** L * k * L
    q4 = math_isqrt(math_isqrt(x))
    while q4 ** 4 < x:
        q4 += 1
    ck(q4 ** 4 >= x and (q4 - 1) ** 4 < x, "K4 is the exact fourth root")
    k4 = max(64 * k, q4)
    ck(4 ** 105 > k4, "295 is impossible")
    ck(4 ** 104 < k4, "296 is not excluded")
    ck(4 ** (L - 296) < 4 ** 105, "r0 = 296 is the first allowed")
    ck(4 ** (L - 295) >= 4 ** 105, "r0 = 295 would need 4^105 <= K4")
    ck(V ** 25 < 4, "log_4 V < 1/25, so the slope exceeds 0.745")


def math_isqrt(n):
    # exact integer square root (Newton)
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


# ---------------------------------------------------------------------------
# [G] S_401
# ---------------------------------------------------------------------------
C401 = "A" * 397 + "C" + "A" + "C" + "C"
W401 = "A" * 397 + "C" + "C" + "A" + "C"
M401 = 17921310237374902377966781967607865937338905871278056212439


def block_g():
    L = 400
    p = len(C401)
    h = (M401 + 1) * p
    ck_eq(len(W401), p, "W has length p")
    ck_eq(h, (M401 + 1) * p, "h = (m+1)p")
    cC = Counter(cyc_windows(C401, L))
    cCW = Counter(cyc_windows(C401 + W401, L))
    for m in (2, 3, 10):
        S = C401 * m + W401
        expected = Counter()
        for w, mult in cC.items():
            expected[w] += (m - 1) * mult
        for w, mult in cCW.items():
            expected[w] += mult
        ck_eq(Counter(cyc_windows(S, L)), expected, "window multiset identity")
    for t in range(L):
        MC = Counter((C401[x], C401[(x + t) % p]) for x in range(p))
        MCW = Counter(((C401 + W401)[x % (2 * p)],
                       (C401 + W401)[(x + t) % (2 * p)]) for x in range(2 * p))
        for key in set(MC) | set(MCW):
            ck_eq(MCW[key], 2 * MC[key], "pair balance reduces to M_t(CW) = 2 M_t(C)")
    ck_eq(len(set(cyc_windows(C401, L - 1))), p, "C is simple")
    seps = []
    for a in range(1, L - 1):
        A = (0, a, L - 1)
        e, d1 = proj(C401, A), proj(C401 + W401, A)
        top = max(abs(p * d1[phi] - 2 * p * e[phi]) for phi in set(e) | set(d1))
        if top:
            seps.append((a, top))
    ck_eq(seps, [(1, 401), (398, 401)], "exactly two full-span separating triples")
    A = (0, 1, 3)
    e, d1 = proj(C401, A), proj(C401 + W401, A)
    top = max(abs(p * d1[phi] - 2 * p * e[phi]) for phi in set(e) | set(d1))
    ck_eq(top, 401, "the CCC triple separates at degree 3")


# ---------------------------------------------------------------------------
# [H] the L = 5 census and the r0 = 2 mechanism instance
# ---------------------------------------------------------------------------
def spectrum_cycles(w, L):
    cnt = Counter(cyc_windows(w, L))
    labels = {}
    for e in cnt:
        labels[(e[:L - 1], e[1:])] = e
    out = []
    for cyc in simple_cycles(list(cnt), set(v for e in cnt for v in (e[:L - 1], e[1:])), L):
        out.append((cyc, tuple(labels[(cyc[i], cyc[(i + 1) % len(cyc)])][0]
                              for i in range(len(cyc)))))
    return out


def pair_balanced(S, C, L):
    h, p = len(S), len(C)
    for t in range(L):
        MS = Counter((S[x], S[(x + t) % h]) for x in range(h))
        MC = Counter((C[x], C[(x + t) % p]) for x in range(p))
        for key in set(MS) | set(MC):
            if MS[key] * p != MC[key] * h:
                return False
    return True


def block_h():
    L = 5
    pairs = []
    for h in range(L, 13):
        for w in binary_necklaces(h):
            for cyc, C in spectrum_cycles(w, L):
                if len(cyc) >= h:
                    continue
                if pair_balanced(w, C, L):
                    r0, seps = first_separating(w, C, L)
                    pairs.append((w, C, r0, max(sp for _, _, sp in seps)))
    ck_eq(len(pairs), 4, "four pair-balanced pairs at L = 5, h <= 12")
    ck_eq(sorted(set((r, top) for (_, _, r, top) in pairs)), [(3, 4)],
          "every pair has r0 = 3 and maximal span L - 1")
    ck_eq(sorted(set("".join(map(str, w)) for (w, _, _, _) in pairs)),
          ["001011001101", "001011010011"], "pinned census words")
    # the r0 = 2 mechanism instance
    S, C = "0110111111", "01111"
    ck_eq(len(S), 10, "mechanism h")
    ck_eq(len(C), 5, "mechanism p")
    r0, seps = first_separating(S, C, L)
    ck_eq(r0, 2, "mechanism r0")
    ck_eq(sorted(set(sp for _, _, sp in seps)), [3], "mechanism spans are exactly {3}")
    cyc_words = [''.join(Cw) for (_, Cw) in spectrum_cycles(S, L)]
    rotations = [C[d:] + C[:d] for d in range(len(C))]
    ck(any(rot in cyc_words for rot in rotations),
       "C is a simple cycle of the spectrum graph up to rotation")
    ck_eq(len(set(cyc_windows(C, L))), 5, "C is simple")
    # the recorded "pair-balanced" label is refuted exactly
    bad = []
    for t in range(L):
        MS = Counter((S[x], S[(x + t) % 10]) for x in range(10))
        MC = Counter((C[x], C[(x + t) % 5]) for x in range(5))
        if any(MS[key] * 5 != MC[key] * 10 for key in set(MS) | set(MC)):
            bad.append(t)
    ck_eq(bad, [3], "the mechanism instance is not pair-balanced (lag 3)")
    ck(not pair_balanced(S, C, L), "pair balance fails")


# ---------------------------------------------------------------------------
# [I] the full-window joint family
# ---------------------------------------------------------------------------
def block_i():
    L = 2
    S, C = "AAC", "AC"
    h, p = len(S), len(C)
    allw = list(product(AB, repeat=L))
    cS, cC = Counter(cyc_windows(S, L)), Counter(cyc_windows(C, L))
    P = {y: Fr(cS[y], h) for y in allw}
    PC = {y: Fr(cC[y], p) for y in allw}
    idx = AB.index

    def kron_apply(A, x):
        return {y: sum(x[z] * A[idx(z[0])][idx(y[0])] * A[idx(z[1])][idx(y[1])]
                       for z in allw) for y in allw}

    mu = kron_apply(K4, P)
    muC = kron_apply(K4, PC)
    ck_eq(sum(mu.values()), 1, "read law total")
    ck_eq(sum(muC.values()), 1, "read law of C total")
    rng = random.Random(7)
    for _ in range(6):
        v0 = [Fr(rng.randint(-2, 2)) for _ in range(4)]
        v1 = [Fr(rng.randint(-2, 2)) for _ in range(4)]
        v = {y: v0[idx(y[0])] * v1[idx(y[1])] for y in allw}
        u = {y: sum(v0[idx(a)] * M4[idx(a)][idx(y[0])] for a in AB)
                * sum(v1[idx(b)] * M4[idx(b)][idx(y[1])] for b in AB) for y in allw}
        vvec = [v[y] for y in allw]
        uvec = [u[y] for y in allw]
        ck_eq([sum(M4kronM4()[i][j] * vvec[j] for j in range(len(allw)))
               for i in range(len(allw))], uvec, "M^{x2} acts as the Kronecker square")
        mean_read = sum(mu[y] * u[y] for y in allw)
        mean_form = sum(v0[idx(S[x])] * v1[idx(S[(x + 1) % h])]
                        for x in range(h)) / h
        ck_eq(mean_read, mean_form, "mean = F_v(S)/h")
        second_read = sum(mu[y] * u[y] ** 2 for y in allw)
        second_form = Fr(0)
        for w, mult in cS.items():
            prod = Fr(1)
            for vec, pos in ((v0, 0), (v1, 1)):
                prod *= sum(vec[idx(a)] * vec[idx(b)] * kernel_g2(w[pos], a, b)
                            for a in AB for b in AB)
            second_form += mult * prod
        second_form /= h
        ck_eq(second_read, second_form, "second moment support sum")
    # the covariance matrix: M2^T diag(mu) M2 is the second-moment matrix
    M2 = [[M4[i][j] for j in range(4)] for i in range(4)]
    K2 = [[K4[i][j] for j in range(4)] for i in range(4)]
    # 16 x 16 Kronecker matrices, row/column index = 4*i0+i1
    M16 = [[M2[a][b] * M2[a2][b2] for b in range(4) for b2 in range(4)]
           for a in range(4) for a2 in range(4)]
    K16 = [[K2[a][b] * K2[a2][b2] for b in range(4) for b2 in range(4)]
           for a in range(4) for a2 in range(4)]
    diagmu = [[mu[y] if allw[i] == y else Fr(0) for y in allw] for i in range(len(allw))]
    second = matmul(matmul(transpose(M16), diagmu), M16)
    covmat = [[second[i][j] - P[allw[i]] * P[allw[j]] for j in range(len(allw))]
              for i in range(len(allw))]
    ck_eq(matmul(K16, M16), identity(len(allw)), "K2 M2 = I")
    ck_eq(matmul(matmul(K16, invert_diag(mu)), K16),
          inverse_matrix(second), "the inverse is K diag(mu)^-1 K")
    mean_est = {y: sum(M16[allw.index(z)][allw.index(y)] * mu[z] for z in allw)
                for y in allw}
    ck_eq(mean_est, P, "M2 mu = P (the mean of the unbiased estimator)")
    # the exact optimal ratio
    d = {y: mu[y] - muC[y] for y in allw}
    ck_eq(sum(d.values()), 0, "the mean is zero")
    opt = sum(d[y] ** 2 / mu[y] for y in allw)
    ustar = {y: d[y] / mu[y] for y in allw}
    num = sum(d[y] * ustar[y] for y in allw) ** 2
    var = sum(mu[y] * ustar[y] ** 2 for y in allw) \
        - sum(mu[y] * ustar[y] for y in allw) ** 2
    ck_eq(num / var, opt, "the optimal ratio is attained")
    for _ in range(200):
        u = {y: Fr(rng.randint(-3, 3)) for y in allw}
        varu = sum(mu[y] * u[y] ** 2 for y in allw) \
            - sum(mu[y] * u[y] for y in allw) ** 2
        if varu == 0:
            continue
        ck(sum(d[y] * u[y] for y in allw) ** 2 / varu <= opt, "no larger ratio")
    note_formula = p * p * sum((P[y] - Fr(h, p) * PC[y]) ** 2 / P[y]
                              for y in allw if P[y])
    ck(note_formula != p * p * h * h * opt, "the note's displayed ratio is not the optimum")


def M4kronM4():
    return [[M4[a][b] * M4[a2][b2] for b in range(4) for b2 in range(4)]
            for a in range(4) for a2 in range(4)]


def matmul(X, Y):
    n, m, r = len(X), len(Y), len(Y[0])
    return [[sum(X[i][k] * Y[k][j] for k in range(m)) for j in range(r)]
            for i in range(n)]


def transpose(X):
    return [list(row) for row in zip(*X)]


def identity(n):
    return [[Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]


def invert_diag(vec):
    keys = list(vec)
    return [[Fr(1) / vec[keys[i]] if i == j else Fr(0) for j in range(len(keys))]
            for i in range(len(keys))]


def inverse_matrix(X):
    n = len(X)
    cols = [solve_linear(X, [Fr(1) if i == j else Fr(0) for i in range(n)])
            for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------------------
# [J] cost
# ---------------------------------------------------------------------------
def block_j():
    for L in (400, 465, 1000, 5000000):
        for r0 in (17, L // 2, L - 2):
            if r0 < 17 or r0 > L - 2:
                continue
            span = L - 1
            q = L - span
            ck_eq(q, 1, "q = 1 at the padded span")
            ck(4 * (r0 + 1) <= 4 * L, "read cost")
            ck(16 * (r0 + 1) <= 2 ** 28 * L ** 3, "training cost")


# ---------------------------------------------------------------------------
# [K] scope text
# ---------------------------------------------------------------------------
def block_k():
    note = open(os.path.join(HERE, "x10-o1-band-506.md")).read()
    ver = open(os.path.join(HERE, "verify_506_x10_o1_band.py")).read()
    for word in ("axiom", "sorry", "admit"):
        ck(not re.search(r"\b%s\b" % word, note), "note has no " + word)
        ck(not re.search(r"\b%s\b" % word, ver), "verifier has no " + word)
    m = re.search(r"CHECKS_PINNED = (\d+)", ver)
    ck(m is not None, "the packet verifier pins its total")
    ck_eq(m.group(1), "751", "the pinned total is 751")
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    ck("`751`" in gap, "the gap map quotes the pinned total")
    ck("not independently audited" in gap, "the packet paragraph is labelled unaudited")


# ---------------------------------------------------------------------------
# [L] mutations of the packet verifier on copies
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("CHECKS_PINNED = 751", "CHECKS_PINNED = 750"),
    ("M_BETA = F(BETA * BETA) + F(59, 3136)", "M_BETA = F(BETA * BETA) + F(58, 3136)"),
    ('check_eq(mx, M_BETA, "M(beta) is the exact maximum")',
     'check_eq(mx, M_BETA + F(1, 3136), "M(beta) is the exact maximum")'),
    ('check(MU < V, "mu < V")', 'check(MU > V, "mu < V")'),
    ('check_eq(sum(vals.values()), (1 - 4 * BETA) * T_A, "family sum")',
     'check_eq(sum(vals.values()), (1 + 4 * BETA) * T_A, "family sum")'),
    ('check(max(Nvals.values()) >= F(4 * BETA - 1, 4), "padded lower bound")',
     'check(max(Nvals.values()) >= F(4 * BETA + 1, 4), "padded lower bound")'),
    ('check(pad_ok(L, r0, Ceff), "crossover passes at L")',
     'check(pad_ok(L + 1, r0, Ceff), "crossover passes at L")'),
    ("CROSSOVERS = {(17, C_PRIME): 8208484465,",
     "CROSSOVERS = {(17, C_PRIME): 8208484466,"),
    ('check_eq(cnt, 7, "seven 3-sets have span > 2")',
     'check_eq(cnt, 8, "seven 3-sets have span > 2")'),
    ("if max(A) - min(A) > r0 - 1:", "if max(A) - min(A) >= r0 - 1:"),
    ('check_eq(len(pairs), 4, "four pair-balanced pairs at L=5, h<=12")',
     'check_eq(len(pairs), 5, "four pair-balanced pairs at L=5, h<=12")'),
    ('check_eq(r0, 2, "mechanism r0")', 'check_eq(r0, 3, "mechanism r0")'),
    ('check_eq(spans, [3], "mechanism spans are exactly {3}")',
     'check_eq(spans, [4], "mechanism spans are exactly {3}")'),
    ('check_eq(s401_triples(C401), [(1, 401), (398, 401)],\n             "exactly two full-span triples, N=401")',
     'check_eq(s401_triples(C401), [(1, 401)],\n             "exactly two full-span triples, N=401")'),
    ('check_eq(kk, 16356417, "K at L = 400")', 'check_eq(kk, 16356418, "K at L = 400")'),
    ('check(4 ** 105 > k4, "r0 = 295 is impossible")', 'check(4 ** 104 > k4, "r0 = 295 is impossible")'),
    ('check_eq(G2("A", "C", "C"), F(59, 3136), "raw off-diagonal")',
     'check_eq(G2("A", "C", "C"), F(59, 3137), "raw off-diagonal")'),
    ('check(F(29, 28) <= 2 * BETA, "beta >= 29/56")', 'check(F(29, 28) > 2 * BETA, "beta >= 29/56")'),
    ('check(tot / h <= prod_bound, "second moment <= mu^r0 M(beta)")',
     'check(tot / h >= prod_bound + 1, "second moment <= mu^r0 M(beta)")'),
    ('check_eq((1 - 4 * F(1, 4)) * F(7, 2), 0, "beta = 1/4 gives zero family sum")',
     'check_eq((1 - 4 * F(1, 5)) * F(7, 2), 0, "beta = 1/4 gives zero family sum")'),
]


# The one mutation that is not rejected: the padded lower bound is replaced by
# the stronger threshold (4 beta + 1)/4, which still holds on the packet
# instance because its numerator is far above the bound.  A survivor of this
# kind is a coverage weakness of the packet check, not a false statement.
SURVIVORS = {
    'check(max(Nvals.values()) >= F(4 * BETA - 1, 4), "padded lower bound")':
        "a strengthened threshold still passes on the instance",
}


def block_l():
    src = open(os.path.join(HERE, "verify_506_x10_o1_band.py")).read()
    caught = 0
    survived = 0
    for old, new in MUTATIONS:
        ck_eq(src.count(old), 1, "mutation anchor is unique: " + old[:40])
        mutated = src.replace(old, new)
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "mut.py")
            with open(path, "w") as handle:
                handle.write(mutated)
            proc = subprocess.run([sys.executable, path], capture_output=True,
                                  text=True, timeout=300)
        rejected = proc.returncode != 0
        if old in SURVIVORS:
            ck(not rejected, "recorded survivor survives: " + old[:60])
            survived += 1
        else:
            ck(rejected, "mutation rejected: " + old[:60])
            caught += 1
    ck_eq(caught, len(MUTATIONS) - len(SURVIVORS), "every other mutation is caught")
    ck_eq(survived, len(SURVIVORS), "the recorded survivors are the only ones")


CHECKS_PINNED = 5571


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    block_j()
    block_k()
    block_l()
    global CHECKS_PINNED
    if CHECKS != CHECKS_PINNED:
        raise AssertionError("check total %d != pinned %r" % (CHECKS, CHECKS_PINNED))
    print("OK: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())




