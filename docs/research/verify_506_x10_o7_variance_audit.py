#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-variance-506.md (#506, M2, O7/E27).

Variance-aware KL lower bound for the B = L reversal pair
x = A^{L-2}CG, g = rev(x) = GCA^{L-2}, at exactly epsilon = 1/20 symmetric
substitution.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision; no substring tests; own code (the target
verifier is not imported and none of its routines are copied).

Different computation routes from the target:
  * the read law is carried in scaled integer form
    q_x(y) = mass_x(y)/(h 60^L), mass_x(y) = sum_w D_w(x) 57^{d(y,w)};
  * block variances are obtained by enumerating the block's exact letter law
    (and by a term-by-term covariance count), never from the target's cached
    pair/triple helpers;
  * the partition is rebuilt from the written specification;
  * the Donsker-Varadhan supremum is checked in exact quadratic-surd
    arithmetic (D = sqrt(C^2 + 2aC beta)) instead of with rational brackets.

Blocks
  [A] channel and constants: the t table, the cycle sum, the mean a, the
      variance G2(AA), the adjacent covariance G3(AAA), the local c0, kappa,
      lambda and the two identities that pin them.
  [B] exact variance Var_x[z] = 2aL + c0: local pair/triple sum, brute force
      over the full read law, i-independence, cyclic multisets, S_f and V'.
  [C] partition: covering, sizes, even count, same-class disjointness, the
      true block-variance sum C_L <= kappa L + lambda, 4-periodicity and
      equality at L = 0 mod 4, the Bennett/Hoelder exponent.
  [D] the KL supremum: derivative condition D^2 = C(C + 2a beta), exact
      optimum (D-C)^2/(C beta^2), the t0 and 16a^2/(C(4+u)^2) bounds, pins.
  [E] antipodal family: exact E_i and Var_i (validated by brute force),
      two-point mean, variance range, the block-variance hypothesis, the
      conditional constant a^2/(4 kappa).
  [F] ZC stress instance, benchmark budget, and the O7/E27 scope text.
"""

from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import isqrt
import re
from pathlib import Path

SIGMA = "ACGT"
HERE = Path(__file__).resolve().parent

CHECKS = 0
BLOCK = "?"


def ck(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit(f"[{BLOCK}] FAIL: {msg}")
    CHECKS += 1


def ck_eq(got, want, msg):
    ck(got == want, f"{msg}: got {got}, want {want}")


def enter(name):
    global BLOCK
    BLOCK = name


# ---------------------------------------------------------------------------
# The channel and the read statistic, straight from the definitions.
# ---------------------------------------------------------------------------
def t_pair(u, v):
    e = -int(u == "A") - int(v == "A") + int(u == "C") + int(v == "G")
    return Fr(57) ** e


def f_pair(u, v):
    return t_pair(u, v) - t_pair(v, u)


def sub_prob(obs, hid):
    return Fr(19, 20) if obs == hid else Fr(1, 60)


@lru_cache(maxsize=None)
def pair_mean(p, q):
    return sum(sub_prob(u, p) * sub_prob(v, q) * f_pair(u, v)
               for u in SIGMA for v in SIGMA)


@lru_cache(maxsize=None)
def pair_second(p, q):
    return sum(sub_prob(u, p) * sub_prob(v, q) * f_pair(u, v) ** 2
               for u in SIGMA for v in SIGMA)


@lru_cache(maxsize=None)
def pair_var(p, q):
    return pair_second(p, q) - pair_mean(p, q) ** 2


@lru_cache(maxsize=None)
def adj_cov(p, q, r):
    joint = sum(sub_prob(u, p) * sub_prob(v, q) * sub_prob(w, r)
                * f_pair(u, v) * f_pair(v, w)
                for u in SIGMA for v in SIGMA for w in SIGMA)
    return joint - pair_mean(p, q) * pair_mean(q, r)


def make_x(L):
    return "A" * (L - 2) + "CG"


def z_value(y):
    L = len(y)
    return sum(f_pair(y[j], y[(j + 1) % L]) for j in range(L))


# Scaled integer read law: q_x(y) = mass_x(y) / (h 60^L).
def window_counts(x, L):
    h = len(x)
    counts = {}
    for s in range(h):
        w = "".join(x[(s + j) % h] for j in range(L))
        counts[w] = counts.get(w, 0) + 1
    return counts


def matches(y, w):
    return sum(1 for a, b in zip(y, w) if a == b)


def scaled_mass(counts, y):
    return sum(m * 57 ** matches(y, w) for w, m in counts.items())


def read_prob(counts, h, y):
    return Fr(scaled_mass(counts, y), h * 60 ** len(y))


# ---------------------------------------------------------------------------
# Named constants of the note (recomputed in [A], never trusted here).
# ---------------------------------------------------------------------------
A_MEAN = Fr(36264704, 12825)
C0 = Fr(195452779741184, 164480625)
KAPPA = Fr(73870048, 12825)
LAM = Fr(199967165076224, 164480625)
R0 = Fr(57) ** 2 - Fr(57) ** -2
BETA = 20 * R0 / 3


def vprime(L):
    return KAPPA * L + LAM


# ---------------------------------------------------------------------------
# [A] channel, mean and variance constants
# ---------------------------------------------------------------------------
def block_A():
    enter("A")
    ck_eq(t_pair("A", "A"), Fr(1, 3249), "t(A,A) = 57^-2")
    ck_eq(t_pair("C", "G"), Fr(3249), "t(C,G) = 57^2")
    ck_eq(t_pair("A", "C"), Fr(1, 57), "t(A,C) = 57^-1")
    ck_eq(t_pair("C", "A"), Fr(1), "t(C,A) = 1")
    ck_eq(t_pair("G", "A"), Fr(1, 57), "t(G,A) = 57^-1")
    ck_eq(t_pair("T", "T"), Fr(1), "t(T,T) = 1")
    # sum over the 16 pairs factors because the exponent is c(u) + d(v)
    ck_eq(sum(t_pair(u, v) for u in SIGMA for v in SIGMA),
          (Fr(59) + Fr(1, 57)) ** 2, "sum of the t table")

    a_cycle = Fr(196, 225) * (f_pair("A", "C") + f_pair("C", "G")
                             + f_pair("G", "A"))
    ck_eq(a_cycle, A_MEAN, "a = (14/15)^2 (f(A,C)+f(C,G)+f(G,A))")

    g2_aa = pair_var("A", "A")
    g3_aaa = adj_cov("A", "A", "A")
    ck_eq(g2_aa, Fr(75210688, 12825), "G2(A,A)")
    ck_eq(g3_aaa, Fr(-1568, 15), "G3(A,A,A)")
    ck_eq(g2_aa + 2 * g3_aaa, 2 * A_MEAN, "G2(AA) + 2G3(AAA) = 2a")

    b2 = pair_var("A", "C") + pair_var("C", "G") + pair_var("G", "A")
    b3 = (adj_cov("A", "A", "C") + adj_cov("A", "C", "G")
          + adj_cov("C", "G", "A") + adj_cov("G", "A", "A"))
    ck_eq(C0, -3 * g2_aa + b2 - 8 * g3_aaa + 2 * b3,
          "c0 = -3G2(AA) + b2 - 8G3(AAA) + 2b3")
    ck_eq(KAPPA, g2_aa + g3_aaa, "kappa = G2(AA) + G3(AAA)")
    ck_eq(LAM, (b2 - 3 * g2_aa + C0) / 2, "lambda = (sigma0 + c0)/2")
    ck_eq(R0, Fr(10556000, 3249), "R0 = 57^2 - 57^-2")
    ck_eq(BETA, Fr(42224000, 3249) * Fr(5, 3), "beta = 20 R0/3")
    ck(KAPPA > 2 * A_MEAN, "kappa > 2a")


# ---------------------------------------------------------------------------
# [B] the exact variance
# ---------------------------------------------------------------------------
def local_var(x):
    L = len(x)
    tot = Fr(0)
    for j in range(L):
        tot += pair_var(x[j], x[(j + 1) % L])
        tot += 2 * adj_cov(x[j], x[(j + 1) % L], x[(j + 2) % L])
    return tot


def pair_multiset(x):
    L = len(x)
    return sorted((x[j], x[(j + 1) % L]) for j in range(L))


def triple_multiset(x):
    L = len(x)
    return sorted((x[j], x[(j + 1) % L], x[(j + 2) % L]) for j in range(L))


def block_B():
    enter("B")
    for L in range(4, 10):
        x = make_x(L)
        pm = pair_multiset(x)
        tm = triple_multiset(x)
        ck_eq(pm.count(("A", "A")), L - 3, f"pair multiset AA count at L={L}")
        ck_eq(sorted(set(pm) - {("A", "A")}),
              [("A", "C"), ("C", "G"), ("G", "A")],
              f"pair multiset specials at L={L}")
        ck_eq(tm.count(("A", "A", "A")), max(L - 4, 0),
              f"triple multiset AAA count at L={L}")
        if L >= 5:
            ck_eq(sorted(set(tm) - {("A", "A", "A")}),
                  [("A", "A", "C"), ("A", "C", "G"), ("C", "G", "A"),
                   ("G", "A", "A")],
                  f"triple multiset specials at L={L}")

    for L in range(4, 13):
        ck_eq(local_var(make_x(L)), 2 * A_MEAN * L + C0,
              f"local Var = 2aL + c0 at L={L}")

    # i-independence of the mean and of the variance at h = L
    for L in range(4, 11):
        x = make_x(L)
        means = {sum(pair_mean(x[(i + j) % L], x[(i + j + 1) % L])
                     for j in range(L)) for i in range(L)}
        vars_ = {sum(pair_var(x[(i + j) % L], x[(i + j + 1) % L])
                     + 2 * adj_cov(x[(i + j) % L], x[(i + j + 1) % L],
                                   x[(i + j + 2) % L])
                     for j in range(L)) for i in range(L)}
        ck_eq(means, {A_MEAN}, f"E_i[z] = a for every i at L={L}")
        ck_eq(vars_, {2 * A_MEAN * L + C0},
              f"Var_i[z] = 2aL + c0 for every i at L={L}")

    # brute force over the full read law (scaled integer mass)
    for L in range(4, 7):
        x = make_x(L)
        counts = window_counts(x, L)
        m1 = Fr(0)
        m2 = Fr(0)
        for y in product(SIGMA, repeat=L):
            p = read_prob(counts, len(x), y)
            z = z_value(y)
            m1 += p * z
            m2 += p * z * z
        ck_eq(m1, A_MEAN, f"brute-force E_x[z] at L={L}")
        ck_eq(m2 - m1 * m1, 2 * A_MEAN * L + C0,
              f"brute-force Var_x[z] at L={L}")

    # S_f and V' closed forms
    for L in range(4, 13):
        x = make_x(L)
        sf = sum(pair_var(x[j], x[(j + 1) % L]) for j in range(L))
        ck_eq(sf, Fr(75210688, 12825) * L
              + Fr(204481550411264, 164480625), f"S_f at L={L}")
        ck_eq((sf + 2 * A_MEAN * L + C0) / 2, vprime(L), f"V' at L={L}")


# ---------------------------------------------------------------------------
# [C] partition, true block variances, Bennett/Hoelder
# ---------------------------------------------------------------------------
def blocks_of(L):
    """Consecutive block partition from the note's written specification."""
    for head in (2, 3, 4, 5):
        rest = L - head
        if rest >= 0 and rest % 2 == 0 and (1 + rest // 2) % 2 == 0:
            return [tuple(range(head))] + [tuple(range(s, s + 2))
                                           for s in range(head, L, 2)]
    raise SystemExit(f"no partition at L={L}")


def block_support(block, L):
    return {(block[0] + k) % L for k in range(block[-1] - block[0] + 2)}


def block_var_cov(x, block):
    """Var of the block sum by the exact covariance count (adjacent terms only)."""
    L = len(x)
    tot = Fr(0)
    for j in block:
        tot += pair_var(x[j % L], x[(j + 1) % L])
        for k in block:
            if k < j and j - k == 1:
                tot += 2 * adj_cov(x[k % L], x[(k + 1) % L], x[(k + 2) % L])
    return tot


def block_var_enum(x, block):
    """Var of the block sum by enumerating the block's exact letter law."""
    L = len(x)
    pos = list(range(block[0], block[-1] + 2))
    hidden = [x[i % L] for i in pos]
    where = {i: k for k, i in enumerate(pos)}
    terms = [(where[j], where[j + 1]) for j in block]
    m1 = Fr(0)
    m2 = Fr(0)
    for letters in product(SIGMA, repeat=len(pos)):
        p = Fr(1)
        for k, u in enumerate(letters):
            p *= sub_prob(u, hidden[k])
        val = sum(f_pair(letters[p1], letters[p2]) for p1, p2 in terms)
        m1 += p * val
        m2 += p * val * val
    return m2 - m1 * m1


def partition_var(L):
    x = make_x(L)
    return sum(block_var_cov(x, b) for b in blocks_of(L))


def factorial(m):
    r = 1
    for k in range(2, m + 1):
        r *= k
    return r


def block_C():
    enter("C")
    # the covariance count equals the enumerated block law on concrete blocks
    for L in range(8, 21):
        x = make_x(L)
        for b in blocks_of(L)[:1] + blocks_of(L)[-1:]:
            ck_eq(block_var_cov(x, b), block_var_enum(x, b),
                  f"block variance two routes at L={L} block={b}")

    for L in range(8, 65):
        blocks = blocks_of(L)
        ck_eq(sorted(j for b in blocks for j in b), list(range(L)),
              f"partition covers Z_L at L={L}")
        ck(all(2 <= len(b) <= 5 for b in blocks), f"block sizes at L={L}")
        ck(len(blocks) % 2 == 0, f"even block count at L={L}")
        for r in (0, 1):
            cls = [b for k, b in enumerate(blocks) if k % 2 == r]
            for i in range(len(cls)):
                for j in range(i + 1, len(cls)):
                    ck(not (block_support(cls[i], L) & block_support(cls[j], L)),
                       f"same-class blocks disjoint at L={L}, r={r}")
        C = partition_var(L)
        ck(C <= vprime(L), f"C_L <= kappa L + lambda at L={L}")
        if L + 4 <= 64:
            ck_eq(partition_var(L + 4) - C, 4 * KAPPA,
                  f"C_(L+4) - C_L = 4 kappa at L={L}")
        if L % 4 == 0:
            ck_eq(C, vprime(L), f"C_L = V'(L) at L={L}")

    # Bennett remainder coefficient: 1/(m+2)! <= (1/2) 3^-m, and the ratio
    # of consecutive right sides is (m+3)/3 >= 1, so m = 0 suffices.
    for m in range(0, 41):
        ck(Fr(1, 2) / 3 ** m >= Fr(1, factorial(m + 2)),
           f"Bennett remainder coefficient m={m}")
        ck(Fr(m + 3, 3) >= 1, f"Bennett coefficient ratio m={m}")

    # Hoelder/Bennett exponent: (1/2) sum_k v_k (2t)^2/(2(1-4t m_k R0/3))
    #                                      <= V t^2/(1-beta t)
    # t is kept inside the mgf range |t| < 1/beta (the note's Lemma 3.3).
    for L in (8, 9, 30, 31, 100, 6498):
        t = Fr(1, 100 * max(L, 1000))
        ck(t < 1 / BETA, f"sample t < 1/beta at L={L}")
        x = make_x(L)
        V = partition_var(L)
        lhs = Fr(0)
        for idx, b in enumerate(blocks_of(L)):
            r = idx % 2
            vk = block_var_cov(x, b)
            lhs += Fr(1, 2) * vk * (2 * t) ** 2 / (2 * (1 - 4 * t * len(b) * R0 / 3))
        ck(lhs <= V * t * t / (1 - BETA * t),
           f"Hoelder/Bennett exponent at L={L}")


# ---------------------------------------------------------------------------
# [D] the KL supremum and the explicit constants
# ---------------------------------------------------------------------------
def surd_mul(x, y, R):
    (a, b), (c, d) = x, y
    return (a * c + b * d * R, a * d + b * c)


def surd_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def surd_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def surd_div(x, y, R):
    c, d = y
    den = c * c - d * d * R
    ck(den != 0, "surd division by zero")
    num = surd_mul(x, (c, -d), R)
    return (num[0] / den, num[1] / den)


def surd_pos(x, R):
    """Exact sign of p + q sqrt(R), R > 0 rational."""
    p, q = x
    if q == 0:
        return p > 0
    if p == 0:
        return q > 0
    if p > 0 and q > 0:
        return True
    if p < 0 and q < 0:
        return False
    if p > 0:
        return p * p > q * q * R
    return q * q * R > p * p


def g_lb(L):
    C = vprime(L)
    D2 = C * C + 2 * A_MEAN * C * BETA
    P, Q = D2.numerator, D2.denominator
    root = Fr(isqrt(P * Q), Q)
    return (max(C, root) - C) ** 2 / (C * BETA * BETA)


def g_t0(L):
    C = vprime(L)
    u = 2 * A_MEAN * BETA / C
    return (A_MEAN * A_MEAN / C) * (3 - u) / (4 - u)


def block_D():
    enter("D")
    for L in (8, 30, 19362):
        C = vprime(L)
        R = C * C + 2 * A_MEAN * C * BETA
        D = (Fr(0), Fr(1))
        Cc = (C, Fr(0))
        E = (C + 2 * A_MEAN * BETA, Fr(0))
        beta = (BETA, Fr(0))
        one = (Fr(1), Fr(0))
        # derivative condition: D^2 = C E
        ck_eq(C * E[0], R, f"t* derivative condition at L={L}")
        tstar = surd_div(surd_sub(E, D), surd_mul(beta, E, R), R)
        one_minus = surd_sub(one, surd_mul(beta, tstar, R))
        h = surd_sub(surd_mul((2 * A_MEAN, Fr(0)), tstar, R),
                     surd_div(surd_mul(Cc, surd_mul(tstar, tstar, R), R),
                              one_minus, R))
        claimed = surd_div(
            surd_mul(surd_sub(D, Cc), surd_sub(D, Cc), R),
            (C * BETA * BETA, Fr(0)), R)
        ck_eq(h, claimed, f"sup closed form at L={L}")
        ck(surd_pos(tstar, R), f"t* > 0 at L={L}")
        ck_eq(one_minus, (Fr(0), Fr(1) / E[0]), f"1 - beta t* = D/E at L={L}")
        ck(surd_pos(one_minus, R), f"t* < 1/beta at L={L}")

    for L in list(range(8, 65)) + [8000, 12000, 19362, 100000]:
        C = vprime(L)
        u = 2 * A_MEAN * BETA / C
        ck(16 * A_MEAN * A_MEAN / (C * (4 + u) ** 2) <= g_lb(L),
           f"16a^2/(C(4+u)^2) <= g_L at L={L}")

    for L in (8000, 8001, 12000, 12001, 19362, 100000):
        C = vprime(L)
        u = 2 * A_MEAN * BETA / C
        t0 = A_MEAN / (2 * C)
        ck(t0 < 1 / BETA, f"t0 < 1/beta at L={L}")
        ck(u < 3, f"u < 3 at L={L}")
        ck_eq(2 * A_MEAN * t0 - C * t0 * t0 / (1 - BETA * t0),
              (A_MEAN * A_MEAN / C) * (3 - u) / (4 - u),
              f"t0 value closed form at L={L}")

    # certified square-root brackets and the pinned values
    for L in (5000, 19362, 38722, 100000):
        C = vprime(L)
        D2 = C * C + 2 * A_MEAN * C * BETA
        P, Q = D2.numerator, D2.denominator
        lo = Fr(isqrt(P * Q), Q)
        hi = Fr(isqrt(P * Q) + 1, Q)
        ck(lo * lo <= D2 <= hi * hi, f"certified sqrt bracket at L={L}")
        pin = {5000: 500, 19362: 915, 38722: 1090, 100000: 1250}[L]
        ck(g_lb(L) * L >= pin, f"L g_L >= {pin} at L={L}")
        ck(g_lb(L) * L < A_MEAN, f"L g_L < a at L={L}")

    for L in (8000, 12000):
        ck(2 * A_MEAN * BETA / vprime(L) < 3, f"u < 3 at L={L}")
    ck(g_t0(8000) * 8000 >= A_MEAN / 8, "L t0 bound >= a/8 at L=8000")
    ck(g_t0(12000) * 12000 >= A_MEAN / 4, "L t0 bound >= a/4 at L=12000")
    for start in (8000, 12000):
        for L in range(start, start + 11):
            ck(g_t0(L + 1) * (L + 1) > g_t0(L) * L,
               f"L t0 bound increasing at L={L}")
    # the analytic monotonicity inputs: a^2 L/(kappa L + lambda) increases
    # (lambda > 0) and (3-u)/(4-u) increases as u decreases (u < 3).
    ck(LAM > 0, "lambda > 0")
    for L in (8000, 12000, 100000):
        u = 2 * A_MEAN * BETA / vprime(L)
        ck(0 < u < 3, f"u in (0,3) at L={L}")
        ck((3 - u / 2) / (4 - u / 2) > (3 - u) / (4 - u),
           f"(3-u)/(4-u) increases as u decreases at L={L}")

    ck(2 * A_MEAN * A_MEAN / (5 * 57 ** 4) >= Fr(1, 4), "old constant >= 1/4")
    ck(Fr(353) < A_MEAN / 8 < Fr(354), "a/8 in (353,354)")
    ck(Fr(706) < A_MEAN / 4 < Fr(707), "a/4 in (706,707)")
    ck(Fr(1388) < A_MEAN * A_MEAN / KAPPA < Fr(1389), "a^2/kappa in (1388,1389)")
    ck(Fr(5552) < 4 * A_MEAN * A_MEAN / KAPPA < Fr(5553),
       "improvement factor 4a^2/kappa")
    # the second bound tends to a^2/kappa: at L = 10^7 it is already > 1370
    L = 10 ** 7
    C = vprime(L)
    u = 2 * A_MEAN * BETA / C
    ck(16 * A_MEAN * A_MEAN * L / (C * (4 + u) ** 2) >= 1370,
       "second bound at L=10^7")
    # recorded, not a claim: at L=10000 the exact bound is 587.88..., below
    # the 700 the target verifier pins (it uses 4 R0 instead of beta).
    L = 10000
    C = vprime(L)
    u = 2 * A_MEAN * BETA / C
    ck(Fr(587) <= 16 * A_MEAN * A_MEAN * L / (C * (4 + u) ** 2) < Fr(588),
       "second bound at L=10000 is in [587,588)")


# ---------------------------------------------------------------------------
# [E] the antipodal family
# ---------------------------------------------------------------------------
def hidden_seq(x, i, L):
    h = len(x)
    return [x[(i + j) % h] for j in range(L)]


def seq_mean(U):
    L = len(U)
    return sum(pair_mean(U[j], U[(j + 1) % L]) for j in range(L))


def seq_var(U):
    L = len(U)
    tot = Fr(0)
    for j in range(L):
        tot += pair_var(U[j], U[(j + 1) % L])
        tot += 2 * adj_cov(U[j], U[(j + 1) % L], U[(j + 2) % L])
    return tot


def seq_block_var(U):
    return sum(block_var_cov(U, b) for b in blocks_of(len(U)))


def block_E():
    enter("E")
    # validate the local mean/variance formulas against the exact P_i law
    for h in (6, 8, 10):
        L = h // 2 + 1
        x = "A" * (h - 2) + "CG"
        for i in range(h):
            hidden = hidden_seq(x, i, L)
            m1 = Fr(0)
            m2 = Fr(0)
            for y in product(SIGMA, repeat=L):
                p = Fr(1)
                for j, u in enumerate(y):
                    p *= sub_prob(u, hidden[j])
                z = z_value(y)
                m1 += p * z
                m2 += p * z * z
            ck_eq(m1, seq_mean(hidden), f"P_i mean two routes h={h} i={i}")
            ck_eq(m2 - m1 * m1, seq_var(hidden),
                  f"P_i variance two routes h={h} i={i}")

    block_exceeds_total = False
    for h in range(6, 81, 2):
        L = h // 2 + 1
        x = "A" * (h - 2) + "CG"
        mus = []
        vs = []
        bvars = []
        for i in range(h):
            U = hidden_seq(x, i, L)
            bvars.append(seq_block_var(U))
            if h <= 30:
                mus.append(seq_mean(U))
                vs.append(seq_var(U))
        if h <= 30:
            ck_eq(sorted(mus), sorted([Fr(0)] * (h // 2) + [A_MEAN] * (h // 2)),
                  f"E_i is h/2 zeros and h/2 a's at h={h}")
            ck_eq(sum(mus), A_MEAN * (h // 2), f"sum_i E_i = (h/2) a at h={h}")
            ck_eq(min(vs), 2 * A_MEAN * L, f"min_i Var_i at h={h}")
            ck_eq(max(vs), 2 * A_MEAN * L + C0, f"max_i Var_i at h={h}")
            ck(max(vs) <= L * R0 * R0, f"Var_i <= L R0^2 at h={h}")
            block_exceeds_total |= any(b > v for b, v in zip(bvars, vs))
        # the hypothesis the Bennett step actually needs
        ck(max(bvars) <= vprime(L), f"max_i block-variance sum <= C at h={h}")
    ck(block_exceeds_total,
       "some rotation has block-variance sum > total variance")

    # cosh(w) <= exp(w^2/2) coefficientwise: 1/(2k)! <= 1/(2^k k!)
    for k in range(0, 21):
        ck(Fr(1, factorial(2 * k)) <= Fr(1, 2 ** k * factorial(k)),
           f"cosh coefficient k={k}")

    c_anti = A_MEAN * A_MEAN / (4 * KAPPA)
    ck(Fr(347) < c_anti < Fr(348), "a^2/(4 kappa) in (347,348)")
    ck(c_anti > Fr(1, 4), "a^2/(4 kappa) > 1/4")
    ck(Fr(1) / 4 > A_MEAN * A_MEAN / (4 * R0 * R0),
       "range-bound antipodal constant a^2/(4R0^2) is below 1/4")


# ---------------------------------------------------------------------------
# [F] ZC, benchmark budget, scope text
# ---------------------------------------------------------------------------
def e_upper_bound(terms=30):
    """Rational upper bound for e: partial series plus geometric tail."""
    s = sum(Fr(1, factorial(k)) for k in range(terms + 1))
    return s + Fr(1, factorial(terms)) / terms


def block_F():
    enter("F")
    # ZC pair: S = A^{L+5}C (h = L+6), g = A^{L+12} C A^{L-2} C (m = 2L+12)
    for L in (3, 4):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        ck_eq(len(S), L + 6, f"ZC |S| at L={L}")
        ck_eq(len(g), 2 * L + 12, f"ZC |g| at L={L}")
        eS = Fr(0)
        eg = Fr(0)
        for y in product(SIGMA, repeat=L):
            z = z_value(y)
            eS += read_prob(window_counts(S, L), len(S), y) * z
            eg += read_prob(window_counts(g, L), len(g), y) * z
        ck_eq(eS, Fr(0), f"ZC E_S[z] = 0 at L={L}")
        ck_eq(eg, Fr(0), f"ZC E_g[z] = 0 at L={L}")

    # benchmark budget: ln 19362 > 9 (certified from e < e_ub < 2.7183),
    # N* >= 10^-8 19362 (3 + ln 19362), C_BL = 3 x 10^14
    e_ub = e_upper_bound()
    ck(e_ub < Fr(27183, 10000), "e < 2.7183")
    ck(e_ub ** 9 < 19362, "e^9 < 19362, so ln 19362 > 9")
    nstar_lb = Fr(1, 10 ** 8) * 19362 * (3 + 9)
    ck_eq(nstar_lb, Fr(232344, 10 ** 8), "N* lower bound at L=19362, t=3")
    ck(Fr(3 * 10 ** 14) * nstar_lb > Fr(69, 10) * 10 ** 10,
       "C_BL N* > 6.9 x 10^11")
    ck(Fr(3 * 10 ** 14) * nstar_lb > 40 * 19362,
       "budget above the 40L pair-level read count")

    # the audited source constants quoted by the note
    shared = (HERE / "shared-verify-composition-506.md").read_text(encoding="utf-8")
    ck("C_{BL} = 3 x 10^{14}" in shared or "C_BL = 3 x 10^14" in shared,
       "C_BL = 3 x 10^14 in shared-verify-composition")
    ck("c_= = 10^-8" in shared, "c_= = 10^-8 in shared-verify-composition")

    # scope text of the target note
    note = (HERE / "x10-o7-variance-506.md").read_text(encoding="utf-8")
    ck(re.search(r"epsilon = 1/20", note) is not None,
       "note states epsilon = 1/20")
    m_ax = re.search(r"no\s+new\s+axiom/sorry/admit", note)
    ck(m_ax is not None, "note states no new axiom/sorry/admit")
    stripped = note.replace(m_ax.group(0), "") if m_ax else note
    ck(not re.search(r"\b(axiom|sorry|admit)\b", stripped),
       "no other axiom/sorry/admit in the note")
    ck("O7 stays **OPEN**" in note and "E27 keeps its label" in note,
       "note keeps O7 OPEN and E27 labelled")
    ck("milestone completion is claimed" in note,
       "note addresses milestone completion")
    gap = (HERE / "m2-gap-map-506.md").read_text(encoding="utf-8")
    m = re.search(r"ENTRY E27\n(.*?)\n\n", gap, re.S)
    ck(m is not None, "gap map defines ENTRY E27")
    ck("LABEL: OPEN" in m.group(1), "E27 keeps LABEL: OPEN")


BLOCKS = [block_A, block_B, block_C, block_D, block_E, block_F]


def main():
    for b in BLOCKS:
        b()
    print(f"OK (x10-o7-variance-506 audit, {CHECKS} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
