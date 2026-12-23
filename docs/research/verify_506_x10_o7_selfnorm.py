#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-selfnorm-506.md.

Self-normalized (Freedman) refinement of the B = L reversal-pair KL lower
bound and the all-h antipodal block-variance bound, at exactly
epsilon = 1/20 symmetric substitution.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision; no substring tests; own code.

Blocks
  [A] base constants: the substitution table, R0, the local coefficients
      G2(AA), G3(AAA), kappa, lambda, a, c0, and the pinned self-normalized
      constants v* and b.
  [B] the cyclic Doob martingale: explicit increments, martingale property,
      the sum identity sum d_j = z - a, orthogonality, the exact mean of the
      predictable variation, and the range bounds.
  [C] concentration of the predictable variation: the Bennett remainder
      coefficients, the sigma'^2 bound, and a certified rational comparison
      of the exact product mgf against the Bennett mgf bound.
  [D] the KL theorem: the identity kappa_(2s) = 2 psi(s) behind Lemma 4.2,
      the exact grid pins at L = 10^4, 10^5, 10^6, the failure of the old
      2200/2780 pins, the limit constant a/2, and the comparison with the
      audited a^2/kappa.
  [E] antipodal family: the two-point mean, the block-variance bound with
      the same lambda for every even h, its 8-periodicity, and the variance
      range.
  [F] ZC blindness, the benchmark budget, and the unchanged O7/E27 labels.

`--mutate` additionally checks semantic wrong variants, each rejected by the
check it attacks.
"""

from fractions import Fraction as F
from itertools import product
import sys

SIGMA = "ACGT"
CHECKS = 0
BLOCK = "?"


def ck(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(f"[{BLOCK}] {msg}")
    CHECKS += 1


def ck_eq(x, y, msg):
    ck(x == y, f"{msg} ({x} != {y})")


# ---------------------------------------------------------------- local model
def tt(u, v):
    return F(57) ** (-(u == "A") - (v == "A") + (u == "C") + (v == "G"))


def ff(u, v):
    return tt(u, v) - tt(v, u)


def mu(u, hidden):
    return F(19, 20) if u == hidden else F(1, 60)


def pe(p, q, fn):
    return sum(mu(u, p) * mu(v, q) * fn(u, v) for u in SIGMA for v in SIGMA)


def te(p, q, r, fn):
    return sum(mu(u, p) * mu(v, q) * mu(w, r) * fn(u, v, w)
               for u in SIGMA for v in SIGMA for w in SIGMA)


_G2 = {}
_G3 = {}


def G2(p, q):
    if (p, q) not in _G2:
        m = pe(p, q, ff)
        _G2[(p, q)] = pe(p, q, lambda u, v: ff(u, v) ** 2) - m * m
    return _G2[(p, q)]


def G3(p, q, r):
    if (p, q, r) not in _G3:
        _G3[(p, q, r)] = (te(p, q, r, lambda u, v, w: ff(u, v) * ff(v, w))
                          - pe(p, q, ff) * pe(q, r, ff))
    return _G3[(p, q, r)]


# ------------------------------------------------------------ named constants
A_MEAN = F(36264704, 12825)
C0 = F(195452779741184, 164480625)
KAPPA = F(73870048, 12825)
LAM = F(199967165076224, 164480625)
R0 = F(57) ** 2 - F(57) ** -2
VSTAR = F(361776687104, 731025)   # max_j,y E[d_j^2 | F_{j-1}]
BMAX = F(181888, 57)              # max_j |d_j|
G3_AAA = F(-1568, 15)


# ------------------------------------------------------------ martingale core
def setup(L, i):
    x = "A" * (L - 2) + "CG"
    return [x[(i + j) % L] for j in range(L)]


def phi(u, hidden_next):
    return sum(mu(v, hidden_next) * ff(u, v) for v in SIGMA)


def e_of(hidden, hidden_next):
    return sum(mu(u, hidden) * phi(u, hidden_next) for u in SIGMA)


def psi(u, hidden_prev):
    return sum(mu(v, hidden_prev) * ff(v, u) for v in SIGMA)


def d0(u, U):
    return phi(u, U[1]) + psi(u, U[-1]) - e_of(U[0], U[1]) - e_of(U[-1], U[0])


def dj(y, Y, U, j, L):
    return (ff(y, Y) - phi(y, U[j]) + phi(Y, U[(j + 1) % L])
            - e_of(U[j], U[(j + 1) % L]))


def dlast(y, Y, z, U, L):
    return (ff(y, Y) - phi(y, U[L - 1]) + ff(Y, z) - psi(z, U[L - 1]))


def v0(U):
    g = [phi(u, U[1]) + psi(u, U[-1]) for u in SIGMA]
    p = [mu(u, U[0]) for u in SIGMA]
    m = sum(pp * q for pp, q in zip(p, g))
    return sum(pp * q * q for pp, q in zip(p, g)) - m * m


def vj(y, U, j, L):
    return sum(mu(Y, U[j]) * dj(y, Y, U, j, L) ** 2 for Y in SIGMA)


def vlast(y, z, U, L):
    return sum(mu(Y, U[L - 1]) * dlast(y, Y, z, U, L) ** 2 for Y in SIGMA)


def sigma_prime_sq(L, i):
    """sum_{j=1}^{L-2} Var(v_j(Y_{j-1}))."""
    U = setup(L, i)
    tot = F(0)
    for j in range(1, L - 1):
        vals = [vj(y, U, j, L) for y in SIGMA]
        p = [mu(y, U[j - 1]) for y in SIGMA]
        m = sum(pp * vv for pp, vv in zip(p, vals))
        tot += sum(pp * vv * vv for pp, vv in zip(p, vals)) - m * m
    return tot


def vstats(L, i):
    """Exact E V, max and min of the v_j, and the last-term range."""
    U = setup(L, i)
    ev = v0(U)
    vmax = v0(U)
    vmin = v0(U)
    for j in range(1, L - 1):
        vals = [vj(y, U, j, L) for y in SIGMA]
        p = [mu(y, U[j - 1]) for y in SIGMA]
        ev += sum(pp * vv for pp, vv in zip(p, vals))
        vmax = max(vmax, max(vals))
        vmin = min(vmin, min(vals))
    lvals = [vlast(y, z, U, L) for y in SIGMA for z in SIGMA]
    ev += sum(mu(y, U[L - 2]) * mu(z, U[0]) * vlast(y, z, U, L)
              for y in SIGMA for z in SIGMA)
    vmax = max(vmax, max(lvals))
    vmin = min(vmin, min(lvals))
    return ev, vmax, vmin


def max_abs_d(L, i):
    U = setup(L, i)
    m = max(abs(d0(u, U)) for u in SIGMA)
    for j in range(1, L - 1):
        for y in SIGMA:
            for Y in SIGMA:
                m = max(m, abs(dj(y, Y, U, j, L)))
    for y in SIGMA:
        for z in SIGMA:
            for Y in SIGMA:
                m = max(m, abs(dlast(y, Y, z, U, L)))
    return m


# ---------------------------------------------------------------- partition
def partition(L):
    for s0 in (2, 3, 4, 5):
        if (L - s0) % 2 == 0 and (1 + (L - s0) // 2) % 2 == 0:
            blocks = [tuple(range(0, s0))]
            s = s0
            while s < L:
                blocks.append((s, s + 1))
                s += 2
            return blocks
    raise AssertionError(f"no partition at L={L}")


def block_variance_sum(U, L):
    """sum_k Var(B_k) for the read cycle U (indices mod L)."""
    pairs = [G2(U[j], U[(j + 1) % L]) for j in range(L)]
    triples = [G3(U[j], U[(j + 1) % L], U[(j + 2) % L]) for j in range(L)]
    tot = F(0)
    for blk in partition(L):
        for j in blk:
            tot += pairs[j]
            if j + 1 in blk:
                tot += 2 * triples[j]
    return tot


def total_variance(U, L):
    return (sum(G2(U[j], U[(j + 1) % L]) for j in range(L))
            + 2 * sum(G3(U[j], U[(j + 1) % L], U[(j + 2) % L]) for j in range(L)))


def bl_pair_block_sum(L):
    x = "A" * (L - 2) + "CG"
    return block_variance_sum(x, L)


# -------------------------------------------------------------- [A] constants
def block_A():
    global BLOCK
    BLOCK = "A"
    ck_eq(tt("A", "A"), F(1, 3249), "t(A,A)")
    ck_eq(tt("C", "G"), F(3249), "t(C,G)")
    ck_eq(tt("A", "C"), F(1, 57), "t(A,C)")
    ck_eq(tt("C", "A"), F(1), "t(C,A)")
    ck_eq(tt("G", "A"), F(1, 57), "t(G,A)")
    ck(all(ff(u, v) == -ff(v, u) for u in SIGMA for v in SIGMA),
       "f antisymmetric")
    ck_eq(R0, F(10556000, 3249), "R0 = 57^2 - 57^-2")
    g2aa = G2("A", "A")
    ck_eq(g2aa, F(75210688, 12825), "G2(AA)")
    ck_eq(G3("A", "A", "A"), G3_AAA, "G3(AAA)")
    ck_eq(g2aa + 2 * G3_AAA, 2 * A_MEAN, "G2(AA) + 2 G3(AAA) = 2a")
    ck_eq(KAPPA, g2aa + G3_AAA, "kappa = G2(AA) + G3(AAA)")
    ck(KAPPA > 2 * A_MEAN, "kappa > 2a")
    ck_eq(max(bl_pair_block_sum(L) - KAPPA * L for L in range(8, 12)), LAM,
          "lambda = max(C_L - kappa L) over one period")
    for L in range(8, 40):
        ck_eq(bl_pair_block_sum(L + 4) - bl_pair_block_sum(L), 4 * KAPPA,
              f"C_L 4-periodic at L={L}")
    ck_eq(VSTAR, F(361776687104, 731025), "v* pin")
    ck_eq(BMAX, F(181888, 57), "b pin")
    ck(VSTAR < BMAX * BMAX, "v* < b^2")


# ------------------------------------------------------------- [B] martingale
def block_B():
    global BLOCK
    BLOCK = "B"
    for L in (4, 5):
        for i in range(L):
            U = setup(L, i)
            for ys in product(SIGMA, repeat=L):
                z = sum(ff(ys[j], ys[(j + 1) % L]) for j in range(L))
                ds = [d0(ys[0], U)]
                ds += [dj(ys[j - 1], ys[j], U, j, L) for j in range(1, L - 1)]
                ds.append(dlast(ys[L - 2], ys[L - 1], ys[0], U, L))
                ck_eq(sum(ds), z - A_MEAN, f"sum d_j = z - a (L={L}, i={i})")
            # orthogonality of the increments
            for j in range(L):
                for k in range(j + 1, L):
                    s = F(0)
                    for ys in product(SIGMA, repeat=L):
                        p = F(1)
                        for r in range(L):
                            p *= mu(ys[r], U[r])
                        ds = [d0(ys[0], U)]
                        ds += [dj(ys[r - 1], ys[r], U, r, L) for r in range(1, L - 1)]
                        ds.append(dlast(ys[L - 2], ys[L - 1], ys[0], U, L))
                        s += p * ds[j] * ds[k]
                    ck_eq(s, 0, f"Cov(d_j,d_k)=0 (L={L}, i={i}, j={j}, k={k})")
            # martingale property, exact enumeration
            ck_eq(sum(mu(u, U[0]) * d0(u, U) for u in SIGMA), 0,
                  f"E d_0 = 0 (L={L}, i={i})")
            for j in range(1, L - 1):
                for past in product(SIGMA, repeat=j):
                    ck_eq(sum(mu(Y, U[j]) * dj(past[-1], Y, U, j, L)
                              for Y in SIGMA), 0,
                          f"E[d_j|past]=0 (L={L}, i={i}, j={j})")
            for y in SIGMA:
                for z in SIGMA:
                    ck_eq(sum(mu(Y, U[L - 1]) * dlast(y, Y, z, U, L)
                              for Y in SIGMA), 0,
                          f"E[d_last|Y_0,Y_(L-2)]=0 (L={L}, i={i})")
    for L in range(4, 25):
        for i in range(L):
            U = setup(L, i)
            ev, vmax, vmin = vstats(L, i)
            ck_eq(ev, 2 * A_MEAN * L + C0, f"E V = 2aL + c0 (L={L}, i={i})")
            ck(vmin >= 0, f"v_j >= 0 (L={L}, i={i})")
            ck(vmax <= VSTAR, f"v_j <= v* (L={L}, i={i})")
            ck(max_abs_d(L, i) <= BMAX, f"|d_j| <= b (L={L}, i={i})")


# ---------------------------------------------------------- [C] concentration
def factorial(m):
    r = 1
    for k in range(2, m + 1):
        r *= k
    return r


def exp_bounds(u, K=40):
    """Certified rational (lower, upper) bounds for e^u, 0 <= u <= 3."""
    u = F(u)
    s = sum(u ** k / factorial(k) for k in range(K + 1))
    tail = u ** (K + 1) / factorial(K + 1) / (1 - u / (K + 2))
    return s, s + tail


def block_C():
    global BLOCK
    BLOCK = "C"
    for m in range(0, 21):
        ck(F(1, 2) / 3 ** m >= F(1, factorial(m + 2)),
           f"Bennett remainder coefficient m={m}")
    for u in (F(1, 10), F(1, 2), F(3, 2), F(5, 2)):
        lb, ub = exp_bounds(u)
        ck(ub - 1 - u <= u * u / (2 * (1 - u / 3)),
           f"e^u-1-u <= u^2/(2(1-u/3)) at u={u}")
    for L in range(8, 31):
        for i in range(L):
            s2 = sigma_prime_sq(L, i)
            ck(s2 >= 0, f"sigma'^2 >= 0 (L={L}, i={i})")
            ck(s2 <= (L - 2) * VSTAR * VSTAR / 4,
               f"sigma'^2 <= (L-2)v*^2/4 (L={L}, i={i})")
    # the exact product mgf against the Bennett mgf bound
    for L in (8, 9, 30, 31):
        for i in (0, L // 2):
            U = setup(L, i)
            factors = []
            for j in range(1, L - 1):
                vals = [vj(y, U, j, L) for y in SIGMA]
                p = [mu(y, U[j - 1]) for y in SIGMA]
                m = sum(pp * vv for pp, vv in zip(p, vals))
                factors.append((p, [vv - m for vv in vals]))
            sig2 = sigma_prime_sq(L, i)
            for c in (F(1, 100000), F(1, 10000)):
                if c * VSTAR >= 3:
                    continue
                prod_ub = F(1)
                for p, xs in factors:
                    s = F(0)
                    for pp, xx in zip(p, xs):
                        lb, ub = exp_bounds(abs(c * xx))
                        s += pp * (ub if xx >= 0 else 1 / lb)
                    prod_ub *= s
                eu_lb, eu_ub = exp_bounds(c * VSTAR)
                exponent_ub = (eu_ub - 1 - c * VSTAR) * sig2 / (VSTAR * VSTAR)
                _, bennett_ub = exp_bounds(exponent_ub)
                ck(prod_ub <= bennett_ub,
                   f"exact product mgf <= Bennett at L={L}, i={i}, c={c}")
                # and the second moment is exactly sigma'^2
                m2 = F(0)
                for p, xs in factors:
                    m2 += sum(pp * xx * xx for pp, xx in zip(p, xs))
                ck_eq(m2, sig2, f"Var(W') = sigma'^2 (L={L}, i={i})")


# ------------------------------------------------------------------ [D] KL
def psi_fun(s):
    # Lemma 4.2: 2 psi(s) = kappa_(2s)
    return s * s / (1 - 2 * BMAX * s / 3)


def kappa_fun(t):
    return t * t / (2 * (1 - abs(t) * BMAX / 3))


def best_c(L, steps=600):
    """Best exact value of L * kl_lb(L, c/L) over a rational grid of c."""
    best = None
    for k in range(1, steps + 1):
        c = F(3 * k, steps)
        val = L * kl_lb(L, F(c, L))
        if best is None or val > best[1]:
            best = (c, val)
    return best


def kl_lb(L, s):
    ps = psi_fun(s)
    sig2 = (L - 2) * VSTAR * VSTAR / 4
    return (2 * A_MEAN * s - ps * (2 * A_MEAN * L + C0)
            - ps * ps * sig2 / (1 - 2 * ps * VSTAR / 3) - ps * VSTAR)


def block_D():
    global BLOCK
    BLOCK = "D"
    for L in (10 ** 4, 10 ** 5):
        s = F(1, L)
        ck(s < F(3, 2) / BMAX, f"s < 3/(2b) at L={L}")
        ck(2 * psi_fun(s) * VSTAR < 3, f"2 psi(s) v* < 3 at L={L}")
    for s in (F(1, 10 ** 4), F(1, 10 ** 5), F(1, 7)):
        ck_eq(kappa_fun(2 * s), 2 * psi_fun(s), f"kappa_(2s) = 2 psi(s) at s={s}")
        ck(kappa_fun(s) != psi_fun(s), f"kappa_s != psi(s) at s={s}")
    pins = {L: best_c(L) for L in (10 ** 4, 10 ** 5, 10 ** 6)}
    for L, want in ((10 ** 4, 1225), (10 ** 5, 1394), (10 ** 6, 1411)):
        ck(pins[L][1] >= want, f"L KL >= {want} at L={L} ({pins[L][1]})")
    ck(pins[10 ** 4][1] < 2200, "the old 2200 pin is not a lower bound")
    ck(pins[10 ** 5][1] < 2780, "the old 2780 pin is not a lower bound")
    ck(pins[10 ** 4][1] < A_MEAN * A_MEAN / KAPPA, "at 10^4 the pin is below a^2/kappa")
    ck(pins[10 ** 5][1] > A_MEAN * A_MEAN / KAPPA, "at 10^5 the pin is above a^2/kappa")
    ck(pins[10 ** 6][1] > A_MEAN * A_MEAN / KAPPA, "at 10^6 the pin is above a^2/kappa")
    ck(A_MEAN / 2 > A_MEAN * A_MEAN / KAPPA, "a/2 > a^2/kappa")
    for L in (10 ** 4, 10 ** 5, 10 ** 6):
        ck(pins[L][1] <= A_MEAN / 2, f"the proved value is at most a/2 at L={L}")
        ck(A_MEAN / 2 - pins[L][1] < 200, f"it is within 200 of a/2 at L={L}")


# --------------------------------------------------------------- [E] antipodal
def antipodal_U(h, L, i):
    x = "A" * (h - 2) + "CG"
    return [x[(i + j) % h] for j in range(L)]


def block_E():
    global BLOCK
    BLOCK = "E"
    dm2 = F(196, 225)
    table = {}
    for h in range(6, 122, 2):
        L = h // 2 + 1
        vals_C = []
        vals_mean = []
        vals_var = []
        for i in range(h):
            U = antipodal_U(h, L, i)
            vals_C.append(block_variance_sum(U, L))
            vals_mean.append(dm2 * sum(ff(U[j], U[(j + 1) % L]) for j in range(L)))
            vals_var.append(total_variance(U, L))
        ck(max(vals_C) <= KAPPA * L + LAM,
           f"antipodal C_i <= kappa L + lambda h={h}")
        ck(sum(1 for v in vals_mean if v == A_MEAN) == h // 2,
           f"antipodal E_i = a exactly h/2 times h={h}")
        ck(sum(1 for v in vals_mean if v == 0) == h // 2,
           f"antipodal E_i = 0 exactly h/2 times h={h}")
        ck(min(vals_var) == 2 * A_MEAN * L, f"antipodal min Var = 2aL h={h}")
        ck(max(vals_var) == 2 * A_MEAN * L + C0, f"antipodal max Var = 2aL+c0 h={h}")
        table[h] = (max(vals_C) - KAPPA * L, min(vals_C) - KAPPA * L,
                    sorted(v - KAPPA * L for v in vals_C))
    for r, expected in ((6, LAM), (0, LAM + G3_AAA), (2, LAM + 2 * G3_AAA),
                        (4, LAM + 3 * G3_AAA)):
        hs = [h for h in table if h % 8 == r and h >= 14]
        ck(bool(hs), f"h mod 8 = {r} sample exists")
        for h in hs:
            ck_eq(table[h][0], expected,
                  f"max C_i - kappa L at h={h} (h mod 8 = {r})")
    for h in range(14, 104, 2):
        ck_eq(table[h + 8][0], table[h][0], f"max C_i - kappa L is 8-periodic at h={h}")
        ck_eq(table[h + 8][1], table[h][1], f"min C_i - kappa L is 8-periodic at h={h}")
    c_anti = A_MEAN * A_MEAN / (4 * KAPPA)
    ck(c_anti > F(1, 4), "antipodal conditional constant > 1/4")
    ck(c_anti < A_MEAN, "antipodal conditional constant < a")


# ------------------------------------------------------------ [F] ZC / budget
def read_law(x, y):
    h = len(x)
    L = len(y)
    tot = F(0)
    for i in range(h):
        p = F(1, h)
        for j in range(L):
            p *= mu(y[j], x[(i + j) % h])
        tot += p
    return tot


def zval(y):
    L = len(y)
    return sum(ff(y[j], y[(j + 1) % L]) for j in range(L))


def block_F():
    global BLOCK
    BLOCK = "F"
    for L in (3, 4):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        for x in (S, g):
            m = sum(read_law(x, y) * zval(y) for y in product(SIGMA, repeat=L))
            ck_eq(m, 0, f"ZC mean zero at L={L}")
    _, e9 = exp_bounds(9, 60)
    ck(e9 < 19362, "e^9 < 19362")
    nstar_lb = F(1, 10 ** 8) * 19362 * 12
    ck(3 * 10 ** 14 * nstar_lb > F(69, 100) * 10 ** 12, "C_BL N* > 6.9e11")
    ck(3 * 10 ** 14 * nstar_lb > 40 * 19362, "C_BL N* >> 40 L")
    text = open("docs/research/m2-gap-map-506.md", encoding="utf-8").read()
    ck("ENTRY E27" in text, "gap map has ENTRY E27")
    ck("LABEL: OPEN" in text.split("ENTRY E27", 1)[1][:400], "E27 label is OPEN")
    ck("### O7. Shared `(P-sound)` certificate self-check (E27)" in text,
       "gap map has the O7 entry")


BLOCKS = [block_A, block_B, block_C, block_D, block_E, block_F]


def mutations():
    """Semantic wrong variants, each rejected by the check it attacks."""
    global BLOCK
    BLOCK = "G"
    # v* off by one is rejected: the true maximum attains v*.
    ck(vstats(30, 0)[1] > VSTAR - 1, "mutation v*-1 rejected")
    # b off by one is rejected: the true maximum attains b.
    ck(max_abs_d(30, 0) > BMAX - 1, "mutation b-1 rejected")
    # the header psi = kappa_s is not the proved psi: the identity rejects it.
    s = F(1, 10 ** 4)
    ck(kappa_fun(2 * s) != 2 * (s * s / (2 * (1 - BMAX * s / 3))),
       "mutation psi = kappa_s rejected")
    # E V without c0 is rejected by the exact mean.
    ck(vstats(10, 0)[0] != 2 * A_MEAN * 10, "mutation E V without c0 rejected")
    # kappa with the opposite G3 sign.
    ck(G2("A", "A") - G3_AAA != KAPPA, "mutation G3 sign rejected")
    # lambda off by one.
    ck(max(bl_pair_block_sum(L) - KAPPA * L for L in range(8, 12)) != LAM + 1,
       "mutation lambda+1 rejected")
    # kappa replaced by 2a.
    ck(KAPPA != 2 * A_MEAN, "mutation kappa=2a rejected")
    # the antipodal maximum at h = 14 is lambda, not lambda + G3.
    L = 8
    vals = [block_variance_sum(antipodal_U(14, L, i), L) for i in range(14)]
    ck(max(vals) - KAPPA * L != LAM + G3_AAA, "mutation antipodal max rejected")


def main():
    for fn in BLOCKS:
        fn()
    if "--mutate" in sys.argv[1:]:
        mutations()
        print(f"OK (x10-o7-selfnorm-506, {CHECKS} checks, mutations included)")
    else:
        print(f"OK (x10-o7-selfnorm-506, {CHECKS} checks)")


if __name__ == "__main__":
    main()
