#!/usr/bin/env python3
"""Finite exact checks for the full-length 5%-noise lower bound (#506 M3).

The load-bearing evidence for the `t` term is the Lean file
`AssemblyP1/Noisy5FullLengthLower.lean`.  This script is a finite supplement:

(a) it enumerates the 5% channel and the one-defect read laws exactly over the
    rationals for small read lengths, and checks the identities and
    inequalities that the Lean proof uses (density form, `q_G/P0 >= 1/57`,
    `E[(Z_C-Z_G)^2] = L w`, `chi^2(q_C,q_G) <= 57 w / L`);
(b) it checks the exact rational constants of the `t` term and the arithmetic
    facts used by the planned Fano (`ln L`) step of
    `docs/research/noisy5-full-length-lower-506.md`.

The finite enumeration in (a) is not a proof for all `L`; the Lean proof is.
The arithmetic in (b) is arithmetic only, not a proof of the Fano step.

Run from the repository root:
    python3 docs/research/verify_506_full_length_lower.py
"""
from fractions import Fraction as F
from itertools import product

checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


A, C, G, T = 0, 1, 2, 3
DNA = (A, C, G, T)


def K(x, y):
    """The exact 5% substitution channel."""
    return F(19, 20) if x == y else F(1, 60)


def read_law(S, L):
    """q_S(y) = (1/L) sum_t prod_i K(S_{i+t}, y_i), exactly."""
    out = {}
    for y in product(DNA, repeat=L):
        acc = F(0)
        for t in range(L):
            p = F(1)
            for i in range(L):
                p *= K(S[(i + t) % L], y[i])
            acc += p
        out[y] = acc / L
    return out


def p0_law(L):
    return {y: prod_K(y) for y in product(DNA, repeat=L)}


def prod_K(y):
    p = F(1)
    for a in y:
        p *= K(A, a)
    return p


def ratio(b, a):
    return K(b, a) / K(A, a)


# ---- exact channel constants ----
v5 = sum(K(A, a) * (ratio(C, a) - 1) ** 2 for a in DNA)
w5 = sum(K(A, a) * ((ratio(C, a) - 1) - (ratio(G, a) - 1)) ** 2 for a in DNA)
chk(v5 == F(45472, 855), "v5 = 45472/855")
chk(w5 == F(1568, 15), "w5 = 1568/15")
K1 = 57 * w5
chk(K1 == F(29792, 5), "K1 = 57 w5 = 29792/5")

# a = ln 2/(3 K1) > 3.8e-5, using the certified bound ln 2 > 69/100.
a_lower = F(69, 100) / (3 * K1)
chk(F(38, 1000000) < a_lower, "3.8e-5 < ln2/(3 K1) under ln2 > 0.69")

# ---- finite exact checks of the full-length pair for small L ----
for L in range(2, 6):
    SC = [A] * (L - 1) + [C]
    SG = [A] * (L - 1) + [G]
    qC = read_law(SC, L)
    qG = read_law(SG, L)
    P0 = p0_law(L)
    chk(sum(qC.values()) == 1, f"q_C is a pmf (L={L})")
    chk(sum(qG.values()) == 1, f"q_G is a pmf (L={L})")
    chi2 = F(0)
    second = F(0)
    for y in product(DNA, repeat=L):
        chk(qG[y] > 0, f"q_G positive (L={L})")
        # density form q_b/P0 = 1 + Z_b/L
        ZC = sum(ratio(C, a) - 1 for a in y)
        ZG = sum(ratio(G, a) - 1 for a in y)
        chk(qC[y] == P0[y] * (1 + ZC / L), f"q_C/P0 = 1+Z_C/L (L={L})")
        chk(qG[y] == P0[y] * (1 + ZG / L), f"q_G/P0 = 1+Z_G/L (L={L})")
        chk(1 + ZG / L >= F(1, 57), f"q_G/P0 >= 1/57 (L={L})")
        chi2 += (qC[y] - qG[y]) ** 2 / qG[y]
        second += (qC[y] - qG[y]) ** 2 / P0[y]
    chk(second == w5 / L, f"E_P0[(Z_C-Z_G)^2] = L w5 (L={L})")
    chk(chi2 <= 57 * w5 / L, f"chi^2(q_C,q_G) <= 57 w5/L (L={L})")

# ---- arithmetic used by the planned Fano / ln L step ----
K2 = 57 ** 2 * 2 * v5 ** 2
chk(K2 == F(4135405568, 225), "K2 = 57^2 2 v5^2 = 4135405568/225")
chk(K2 < 21875000, "b/4 = 7/(32 K2) > 1e-8 iff K2 < 21875000")
chk(8 ** 8 < 14 ** 7, "h(1/8) <= 7/16 ln4 reduces to 8^8 <= 14^7")

print(f"OK: {checks} checks passed")
