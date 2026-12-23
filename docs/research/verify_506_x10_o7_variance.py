#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-variance-506.md.

Variance-aware KL lower bound for the B = L reversal pair
x = A^{L-2}CG, g = rev(x) = GCA^{L-2}, at exactly epsilon = 1/20
symmetric substitution.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision; no substring tests; own code.

Blocks
  [A] base constants: the substitution table, the mean constant a, the
      variance constant c0, the range R0, the affine forms of S_f, V, V'.
  [B] exact variance Var_x[z] = 2aL + c0 for every L >= 4: local pair/triple
      decomposition, cyclic multiset reduction, brute force over all reads at
      L = 4..6, i-independence of the per-rotation mean and variance, the
      exact pair-class read-law ratio.
  [C] block partition: blocks of two consecutive terms (one block of three
      when L is odd); same-class blocks depend on disjoint Y-sets; the
      partition variance sum is at most C_L.
  [D] Bennett per block, Hoelder over the two classes, Donsker-Varadhan
      constant with certified rational square roots (sandwich lb <= sup <= ub).
  [E] pinned constants and thresholds: old 1/4 vs new a/8 and a/4, exact
      values at pinned L, and the limit a^2/kappa.
  [F] antipodal family: exact finite E_i distribution and variance range,
      the two-point mixture, and the two explicit constants.

`--mutate` runs semantic wrong variants; each is required to be rejected in
the named block.
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt
import sys

SIGMA = "ACGT"
CHECKS = 0
BLOCK = "?"
MUTATE = False


def ck(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(f"[{BLOCK}] {msg}")
    CHECKS += 1


def ck_eq(x, y, msg):
    ck(x == y, f"{msg} ({x} != {y})")


# ---------------------------------------------------------------- local model
# epsilon = 1/20: K(u|v) = 19/20 if u == v else (1/20)/3 = 1/60.
def tt(u, v):
    return F(57) ** (-(u == "A") - (v == "A") + (u == "C") + (v == "G"))


def ff(u, v):
    return tt(u, v) - tt(v, u)


def prob(u, hidden):
    return F(19, 20) if u == hidden else F(1, 60)


def pe(p, q, fn):
    return sum(prob(u, p) * prob(v, q) * fn(u, v) for u in SIGMA for v in SIGMA)


def te(p, q, r, fn):
    return sum(prob(u, p) * prob(v, q) * prob(w, r) * fn(u, v, w)
               for u in SIGMA for v in SIGMA for w in SIGMA)


_G2_CACHE = {}
_G3_CACHE = {}


def G2(p, q):
    """Var(f(Y_p, Y_q)) for independent Y_p, Y_q with hidden letters p, q."""
    key = (p, q)
    if key not in _G2_CACHE:
        m = pe(p, q, ff)
        _G2_CACHE[key] = pe(p, q, lambda u, v: ff(u, v) ** 2) - m * m
    return _G2_CACHE[key]


def G3(p, q, r):
    """Cov(f(Y_p,Y_q), f(Y_q,Y_r)) with the middle letter Y_q shared."""
    key = (p, q, r)
    if key not in _G3_CACHE:
        _G3_CACHE[key] = (te(p, q, r, lambda u, v, w: ff(u, v) * ff(v, w))
                          - pe(p, q, ff) * pe(q, r, ff))
    return _G3_CACHE[key]


# ------------------------------------------------------------ named constants
A_MEAN = F(36264704, 12825)
C0 = F(195452779741184, 164480625)
KAPPA = F(73870048, 12825)
LAM = F(199967165076224, 164480625)
R0 = F(57) ** 2 - F(57) ** -2
B_PARAM = 20 * R0 / 3   # (4/3) s_max R0 with s_max <= 5


def pair_multiset(x):
    L = len(x)
    return sorted((x[j], x[(j + 1) % L]) for j in range(L))


def triple_multiset(x):
    L = len(x)
    return sorted((x[j], x[(j + 1) % L], x[(j + 2) % L]) for j in range(L))


def V_direct(L):
    """Exact Var_x[z] from the local pair/triple decomposition on the cycle."""
    x = "A" * (L - 2) + "CG"
    tot = sum(G2(x[j], x[(j + 1) % L]) for j in range(L))
    tot += 2 * sum(G3(x[j], x[(j + 1) % L], x[(j + 2) % L]) for j in range(L))
    return tot


def V_formula(L):
    b2 = G2("A", "C") + G2("C", "G") + G2("G", "A")
    b3 = G3("A", "A", "C") + G3("A", "C", "G") + G3("C", "G", "A") + G3("G", "A", "A")
    return (L - 3) * G2("A", "A") + b2 + 2 * ((L - 4) * G3("A", "A", "A") + b3)


def Sf_formula(L):
    return ((L - 3) * G2("A", "A")
            + G2("A", "C") + G2("C", "G") + G2("G", "A"))


def Vp_formula(L):
    return KAPPA * L + LAM


def C_formula(L):
    return KAPPA * L + LAM


def V_exact(L):
    return 2 * A_MEAN * L + C0


def sqrt_lb(x):
    """Certified rational lower bound for sqrt(x), x >= 0 Fraction."""
    P, Q = x.numerator, x.denominator
    return F(isqrt(P * Q), Q)


def sqrt_ub(x):
    P, Q = x.numerator, x.denominator
    return F(isqrt(P * Q) + 1, Q)


def g_bounds(L, C=None, b=None):
    """Certified (lb, ub) for sup_{0<=t<1/b} [2at - C t^2/(1-bt)]."""
    C = C_formula(L) if C is None else C
    b = B_PARAM if b is None else b
    D2 = C * C + 2 * A_MEAN * C * b
    dl = max(C, sqrt_lb(D2))
    du = max(C, sqrt_ub(D2))
    return ((dl - C) ** 2 / (C * b * b), (du - C) ** 2 / (C * b * b))


def g_lb(L, C=None, b=None):
    return g_bounds(L, C, b)[0]


def g_t0_lb(L, C=None, b=None):
    """Value at t0 = a/(2C): (a^2/C)(3-u)/(4-u), u = 2ab/C < 3."""
    C = C_formula(L) if C is None else C
    b = B_PARAM if b is None else b
    u = 2 * A_MEAN * b / C
    ck(0 < u < 3, f"u in (0,3) at L={L}")
    return (A_MEAN * A_MEAN / C) * (3 - u) / (4 - u)


def c_t0_lb(L):
    """L times the t0 value: the explicit lower bound on the KL constant."""
    return L * g_t0_lb(L)


def read_law(x, y):
    """q_x(y): uniform over the h windows of x, product substitution law."""
    h = len(x)
    L = len(y)
    tot = F(0)
    for i in range(h):
        p = F(1, h)
        for j in range(L):
            p *= prob(y[j], x[(i + j) % h])
        tot += p
    return tot


def T_of(y):
    L = len(y)
    return sum(F(57) ** (-(y[j] == "A") - (y[(j + 1) % L] == "A")
                        + (y[j] == "C") + (y[(j + 1) % L] == "G"))
               for j in range(L))


# ------------------------------------------------------------------ [A] base
def block_A():
    global BLOCK
    BLOCK = "A"
    ck_eq(tt("A", "A"), F(1, 3249), "t(A,A)")
    ck_eq(tt("C", "G"), F(3249), "t(C,G)")
    ck_eq(tt("A", "C"), F(1, 57), "t(A,C)")
    ck_eq(tt("C", "A"), F(1), "t(C,A)")
    ck_eq(tt("G", "A"), F(1, 57), "t(G,A)")
    ck_eq(tt("T", "T"), F(1), "t(T,T)")
    ck_eq(sum(tt(u, v) for u in SIGMA for v in SIGMA),
          (59 + F(1, 57)) ** 2, "sum of the pair table")
    ck_eq(A_MEAN, F(196, 225) * (3246 + F(2, 57)), "a = (14/15)^2 (3246 + 2/57)")
    ck_eq(R0, F(10556000, 3249), "R0 = 57^2 - 57^-2")
    ck_eq(4 * R0, F(42224000, 3249), "4 R0")
    ck_eq(KAPPA, G2("A", "A") + G3("A", "A", "A"), "kappa = G2(AA) + G3(AAA)")
    ck_eq(G2("A", "A") + 2 * G3("A", "A", "A"), 2 * A_MEAN, "2a = G2(AA) + 2G3(AAA)")
    ck_eq(Vp_formula(9), (Sf_formula(9) + V_exact(9)) / 2, "V' = (S_f+V)/2 at L=9")
    ck_eq(Vp_formula(10), (Sf_formula(10) + V_exact(10)) / 2, "V' = (S_f+V)/2 at L=10")
    ck_eq(C0, -3 * G2("A", "A")
          + G2("A", "C") + G2("C", "G") + G2("G", "A")
          - 8 * G3("A", "A", "A")
          + 2 * (G3("A", "A", "C") + G3("A", "C", "G")
                 + G3("C", "G", "A") + G3("G", "A", "A")),
          "c0 from the local coefficients")
    ck(KAPPA > 2 * A_MEAN, "kappa > 2a")


# --------------------------------------------------------------- [B] variance
def block_B():
    global BLOCK
    BLOCK = "B"
    for L in range(5, 10):
        x = "A" * (L - 2) + "CG"
        pm = pair_multiset(x)
        ck_eq(pm.count(("A", "A")), L - 3, f"pair multiset AA count L={L}")
        ck_eq(sorted(set(pm) - {("A", "A")}),
              [("A", "C"), ("C", "G"), ("G", "A")],
              f"pair multiset specials L={L}")
        tm = triple_multiset(x)
        ck_eq(tm.count(("A", "A", "A")), L - 4, f"triple multiset AAA count L={L}")
        ck_eq(sorted(set(tm) - {("A", "A", "A")}),
              [("A", "A", "C"), ("A", "C", "G"), ("C", "G", "A"), ("G", "A", "A")],
              f"triple multiset specials L={L}")
    for L in range(4, 13):
        ck_eq(V_direct(L), V_exact(L), f"Var_x[z] = 2aL + c0 at L={L}")
    for L in range(5, 13):
        ck_eq(V_formula(L), V_direct(L), f"closed form = direct at L={L}")
    for L in range(4, 11):
        x = "A" * (L - 2) + "CG"
        means = set()
        vars_ = set()
        for i in range(L):
            means.add(sum(pe(x[(i + j) % L], x[(i + j + 1) % L], ff)
                          for j in range(L)))
            v = F(0)
            for j in range(L):
                p = x[(i + j) % L]
                q = x[(i + j + 1) % L]
                r = x[(i + j + 2) % L]
                v += G2(p, q) + 2 * G3(p, q, r)
            vars_.add(v)
        ck_eq(means, {A_MEAN}, f"E_i[z] = a for every i at L={L}")
        ck_eq(vars_, {V_exact(L)}, f"Var_i[z] = V(L) for every i at L={L}")
    for L in range(4, 7):
        x = "A" * (L - 2) + "CG"
        m2 = F(0)
        for y in product(SIGMA, repeat=L):
            z = sum(ff(y[j], y[(j + 1) % L]) for j in range(L))
            m2 += read_law(x, y) * z * z
        ck_eq(m2 - A_MEAN ** 2, V_exact(L), f"brute force Var at L={L}")
    for L in range(3, 6):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        bad = 0
        for y in product(SIGMA, repeat=L):
            yr = y[::-1]
            if read_law(x, y) * T_of(yr) != read_law(g, y) * T_of(y):
                bad += 1
        ck_eq(bad, 0, f"pair-class ratio q_x(y)/q_g(y) = T(y)/T(rev y) at L={L}")
    for L in range(4, 10):
        x = "A" * (L - 2) + "CG"
        sf = sum(G2(x[j], x[(j + 1) % L]) for j in range(L))
        ck_eq(sf, Sf_formula(L), f"S_f closed form at L={L}")
        ck_eq((sf + V_exact(L)) / 2, Vp_formula(L), f"V' closed form at L={L}")


# --------------------------------------------------------------- [C] partition
def partition(L):
    """Consecutive read positions: pairs, one triple when L is odd."""
    for s0 in (2, 3, 4, 5):
        if (L - s0) % 2 == 0 and (1 + (L - s0) // 2) % 2 == 0:
            blocks = [tuple(range(0, s0))]
            s = s0
            while s < L:
                blocks.append((s, s + 1))
                s += 2
            return blocks
    raise AssertionError(f"no partition at L={L}")


def y_support(block):
    return set(range(block[0] - 1, block[-1] + 2))


def partition_variance(L):
    x = "A" * (L - 2) + "CG"
    tot = F(0)
    for b in partition(L):
        for j in b:
            tot += G2(x[j], x[(j + 1) % L])
            for k in b:
                if k < j and j - k == 1:
                    tot += 2 * G3(x[k], x[(k + 1) % L], x[(k + 2) % L])
    return tot


def block_C():
    global BLOCK
    BLOCK = "C"
    for L in range(8, 65):
        blocks = partition(L)
        ck_eq(sorted(j for b in blocks for j in b), list(range(L)),
              f"partition covers Z_L at L={L}")
        ck(all(2 <= len(b) <= 5 for b in blocks), f"block sizes at L={L}")
        ck(len(blocks) % 2 == 0, f"even number of blocks at L={L}")
        for r in (0, 1):
            cls = [b for k, b in enumerate(blocks) if k % 2 == r]
            for i in range(len(cls)):
                for j in range(i + 1, len(cls)):
                    si = {v % L for v in y_support(cls[i])}
                    sj = {v % L for v in y_support(cls[j])}
                    ck(not (si & sj),
                       f"same-class blocks disjoint L={L} r={r}")
        vp = partition_variance(L)
        ck(vp <= C_formula(L), f"partition variance <= C_L at L={L}")
        if L + 4 <= 64:
            ck_eq(partition_variance(L + 4) - vp, 4 * KAPPA,
                  f"C_L - kappa L is 4-periodic at L={L}")
        if L % 4 == 0:
            ck_eq(vp, Vp_formula(L), f"partition variance = V' at L={L}")


# ------------------------------------------------------------------ [D] mgf/KL
def factorial(m):
    r = 1
    for k in range(2, m + 1):
        r *= k
    return r


def block_D():
    global BLOCK
    BLOCK = "D"
    # e^u - 1 - u = sum_{k>=2} u^k/k! <= sum_m (u^m/3^m)/2 = u^2/(2(1-u/3))
    # coefficientwise on 0 <= u <= 3: 1/(m+2)! <= (1/2) 3^-m.
    for m in range(0, 21):
        ck(F(1, 2) / 3 ** m >= F(1, factorial(m + 2)),
           f"Bennett remainder coefficient m={m}")
    # Hoelder arithmetic: (1/2) sum over two classes of
    # sum_k v_k (2t)^2/(2(1-2t m_k R0/3)) <= V t^2/(1-bt) when sum v_k = V
    # and m_k R0 <= M.  Checked on the actual partition at sample t.
    for L in (8, 9, 30, 31, 6498):
        # t inside the mgf range |t| < 1/beta (Lemma 3.3); at t = 1/40000 the
        # block of size 5 makes 4 t m R0/3 = beta t saturate.
        t = F(1, 40000)
        b = B_PARAM
        blocks = partition(L)
        V = partition_variance(L)
        lhs = F(0)
        for r in (0, 1):
            for k, blk in enumerate(b for i, b in enumerate(blocks) if i % 2 == r):
                vk = partition_block_variance(L, blk)
                lhs += F(1, 2) * vk * (2 * t) ** 2 / (
                    2 * (1 - 4 * t * len(blk) * R0 / 3))
        rhs = V * t * t / (1 - b * t)
        ck(lhs <= rhs, f"Hoelder/Bennett exponent <= V t^2/(1-bt) at L={L}")
    # DV at t0 = a/(2C)
    for L in (10000, 19362):
        C = C_formula(L)
        b = B_PARAM
        t0 = A_MEAN / (2 * C)
        ck(t0 < 1 / b, f"t0 < 1/b at L={L}")
        direct = 2 * A_MEAN * t0 - C * t0 * t0 / (1 - b * t0)
        u = 2 * A_MEAN * b / C
        ck_eq(direct, (A_MEAN * A_MEAN / C) * (3 - u) / (4 - u),
              f"g(t0) closed form at L={L}")
    # certified sandwich of the exact optimum
    for L in range(8, 80):
        lb, ub = g_bounds(L)
        ck(lb <= ub, f"g lb <= ub at L={L}")
        ck(ub - lb <= 1, f"g sandwich width <= 1 at L={L}")
        ck(lb >= 0, f"g lb >= 0 at L={L}")


def partition_block_variance(L, blk):
    x = "A" * (L - 2) + "CG"
    tot = F(0)
    for j in blk:
        tot += G2(x[j], x[(j + 1) % L])
        for k in blk:
            if k < j and j - k == 1:
                tot += 2 * G3(x[k], x[(k + 1) % L], x[(k + 2) % L])
    return tot


# --------------------------------------------------------------- [E] constants
def block_E():
    global BLOCK
    BLOCK = "E"
    ck(F(1, 4) < A_MEAN / 8, "old 1/4 < new a/8")
    ck(A_MEAN / 8 < A_MEAN / 4, "a/8 < a/4")
    ck(c_t0_lb(8000) >= A_MEAN / 8, "L t0 bound >= a/8 at L=8000")
    ck(c_t0_lb(12000) >= A_MEAN / 4, "L t0 bound >= a/4 at L=12000")
    for start in (8000, 12000):
        for L in range(start, start + 150):
            ck(c_t0_lb(L + 1) > c_t0_lb(L), f"L t0 bound increasing at L={L}")
    pins = {5000: 500, 19362: 915, 38722: 1090, 100000: 1250}
    for L, pin in pins.items():
        ck(g_lb(L) * L >= pin, f"L g_L >= {pin} at L={L}")
        ck(g_lb(L) * L < A_MEAN, f"L g_L < a at L={L}")
    ck(A_MEAN * A_MEAN / KAPPA > A_MEAN / 3, "limit a^2/kappa > a/3")
    for L in (10000, 100000, 1000000):
        u = 2 * A_MEAN * B_PARAM / C_formula(L)
        bound = 16 * A_MEAN * A_MEAN * L / (C_formula(L) * (4 + u) ** 2)
        ck(bound >= 587, f"liminf lower bound >= 587 at L={L}")


# ---------------------------------------------------------------- [F] antipodal
def anti_local(i, j, x, h, L, fn, w):
    tot = F(0)
    for ys in product(SIGMA, repeat=w):
        p = F(1)
        for k, y in enumerate(ys):
            p *= prob(y, x[(i + ((j + k) % L)) % h])
        tot += p * fn(ys)
    return tot


def anti_Ez(i, x, h, L):
    return sum(anti_local(i, j, x, h, L, lambda ys: ff(*ys), 2) for j in range(L))


def anti_Var(i, x, h, L):
    tot = F(0)
    for j in range(L):
        m = anti_local(i, j, x, h, L, lambda ys: ff(*ys), 2)
        m2 = anti_local(i, j, x, h, L, lambda ys: ff(*ys) ** 2, 2)
        tot += m2 - m * m
    for j in range(L):
        m3 = anti_local(i, j, x, h, L,
                        lambda ys: ff(ys[0], ys[1]) * ff(ys[1], ys[2]), 3)
        m1 = anti_local(i, j, x, h, L, lambda ys: ff(*ys), 2)
        m1n = anti_local(i, j + 1, x, h, L, lambda ys: ff(*ys), 2)
        tot += 2 * (m3 - m1 * m1n)
    return tot


def block_F():
    global BLOCK
    BLOCK = "F"
    for h in range(6, 31, 2):
        L = h // 2 + 1
        x = "A" * (h - 2) + "CG"
        mus = [anti_Ez(i, x, h, L) for i in range(h)]
        vs = [anti_Var(i, x, h, L) for i in range(h)]
        ck_eq(sorted(mus), sorted([F(0)] * (h // 2) + [A_MEAN] * (h // 2)),
              f"antipodal E_i is h/2 zeros and h/2 a's at h={h}")
        ck_eq(sum(mus), A_MEAN * (h // 2), f"antipodal sum of E_i = (h/2) a at h={h}")
        ck_eq(min(vs), 2 * A_MEAN * L, f"antipodal min variance at h={h}")
        ck_eq(max(vs), V_exact(L), f"antipodal max variance at h={h}")
        # cosh(w) <= exp(w^2/2) coefficientwise: 1/(2k)! <= 1/(2^k k!)
        for k in range(0, 16):
            ck(F(1, factorial(2 * k)) <= F(1, 2 ** k * factorial(k)),
               f"cosh coefficient k={k}")
    c_crude = A_MEAN * A_MEAN / (4 * R0 * R0)
    ck(c_crude < F(1, 4), "range-bound antipodal constant below 1/4")
    c_cond = A_MEAN * A_MEAN / (4 * KAPPA)
    ck(c_cond > F(1, 4), "conditional antipodal constant > 1/4")
    ck(c_cond < A_MEAN / 4, "conditional antipodal constant < a/4")


# ---------------------------------------------------------------- mutation mode
MUTATIONS = [
    ("c0 off by one", {"C0": C0 + 1}, "A"),
    ("range R0 = 57^2", {"R0": F(57) ** 2}, "A"),
    ("mean doubled", {"A_MEAN": 2 * A_MEAN}, "A"),
    ("kappa drops G3", {"KAPPA": G2("A", "A")}, "A"),
    ("partition coefficient = V", {"C_formula": V_exact}, "C"),
    ("t range halved", {"R0": R0 / 2}, "A"),
    ("single-block partition", {"partition": lambda L: [tuple(range(L))]}, "C"),
    ("b = 2 R0", {"B_PARAM": 2 * R0}, "D"),
    ("antipodal variance collapsed", {"anti_Var": lambda i, x, h, L: V_exact(L)}, "F"),
]

BLOCKS = [block_A, block_B, block_C, block_D, block_E, block_F]


def run_blocks():
    global CHECKS
    CHECKS = 0
    for b in BLOCKS:
        b()


def main(argv):
    global MUTATE
    if "--mutate" in argv:
        MUTATE = True
        caught = 0
        for name, patch, expected in MUTATIONS:
            saved = {k: globals()[k] for k in patch}
            globals().update(patch)
            try:
                failed_block = None
                try:
                    run_blocks()
                except AssertionError as exc:
                    failed_block = str(exc).split("]")[0].lstrip("[")
                ck(failed_block == expected,
                   f"mutation '{name}' must be rejected in [{expected}] "
                   f"(got [{failed_block}])")
                caught += 1
            finally:
                globals().update(saved)
        print(f"OK (x10-o7-variance-506, mutations included: {caught} caught)")
        return 0
    run_blocks()
    print(f"OK (x10-o7-variance-506, {CHECKS} checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
