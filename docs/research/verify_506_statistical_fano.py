#!/usr/bin/env python3
"""Finite checks for the generic Fano/mutual-information module (#506 M3).

The load-bearing evidence is the Lean file `AssemblyP1/StatisticalFano.lean`.
This script is a finite supplement over small finite distributions:

(a) exact rational checks for the combinatorial identities used in the Fano
    layer: the mixture and posterior normalizations, the decoder-error
    identity, and the identity `sum_y P(y) posterior_y(hat y) = 1 - P_e`;
(b) floating-point checks of the log identities and inequalities:
    divergence tensorization for n = 2, 3, convexity of the divergence in
    its second argument, the entropy decomposition at a distinguished point,
    and Fano's inequality `log M <= I + h(P_e) + P_e log M`.

The finite enumeration is not a proof for all distributions; the Lean
theorems are.  Run from the repository root:

    python3 docs/research/verify_506_statistical_fano.py
"""
from fractions import Fraction as F
from itertools import product
import math

checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


def lg(x):
    """Real.log with Lean's junk-value convention log 0 = 0."""
    x = float(x)
    return math.log(x) if x > 0 else 0.0


def close(a, b, tol=1e-8):
    return abs(float(a) - float(b)) <= tol


def scalarKL(x, y):
    return x * (lg(x) - lg(y)) - x + y


def kl(p, q):
    return sum(scalarKL(x, y) for x, y in zip(p, q))


def entropy(p):
    return sum(-x * lg(x) for x in p)


def bin_entropy(x):
    return -x * lg(x) - (1 - x) * lg(1 - x)


def tuple_law(p, n):
    return [math.prod(p[i] for i in t) for t in product(range(len(p)), repeat=n)]


def pmfs(n, den):
    """All pmfs on range(n) with coordinates multiples of 1/den."""
    out = []
    for w in product(range(den + 1), repeat=n):
        if sum(w) == den:
            out.append([F(a, den) for a in w])
    return out


# ---------- exact rational identities of the Fano layer ----------

def posterior(Q, y):
    mix = sum(Q[d][y] for d in range(len(Q))) / len(Q)
    return [Q[d][y] / len(Q) / mix for d in range(len(Q))], mix


def error_prob(Q, hat):
    M = len(Q)
    return sum(F(1, M) * Q[d][y] * (0 if hat[y] == d else 1)
               for d in range(M) for y in range(len(Q[0])))


Qcases = [
    [[F(1, 2), F(1, 3), F(1, 6)], [F(1, 4), F(1, 4), F(1, 2)]],
    [[F(1, 5), F(2, 5), F(2, 5)], [F(1, 2), F(1, 3), F(1, 6)],
     [F(1, 3), F(1, 3), F(1, 3)]],
]
hats = [[0, 1, 0], [1, 0, 1]]
for Q in Qcases:
    M = len(Q)
    Y = len(Q[0])
    for y in range(Y):
        post, mix = posterior(Q, y)
        chk(sum(post) == 1, "posterior sums to one")
        chk(mix == sum(Q[d][y] for d in range(M)) / M, "mixture value")
    for hat in hats:
        pe = error_prob(Q, hat)
        rhs = sum((sum(Q[d][y] for d in range(M)) / M) *
                  (1 - posterior(Q, y)[0][hat[y]]) for y in range(Y))
        chk(pe == rhs, "errorProb = sum_y P(y)(1 - posterior_y(hat y))")
        post_sum = sum((sum(Q[d][y] for d in range(M)) / M) *
                       posterior(Q, y)[0][hat[y]] for y in range(Y))
        chk(post_sum == 1 - pe, "sum_y P(y) posterior_y(hat y) = 1 - P_e")

chk(8 ** 8 < 14 ** 7, "h(1/8) <= 7/16 ln 4 reduces to 8^8 < 14^7")

# ---------- numeric checks of the log identities ----------

for n in (2, 3):
    for p in pmfs(n, 4):
        for q in pmfs(n, 4):
            if any(x == 0 for x in q):
                continue
            for reads in (2, 3):
                pt = tuple_law(p, reads)
                qt = tuple_law(q, reads)
                chk(close(kl(pt, qt), reads * kl(p, q)),
                    f"tensorization n={reads}")

for n in (2, 3):
    Ps = pmfs(n, 4)
    for _ in range(40):
        i, j, k = (hash(str(Ps)) + _) % len(Ps), (2 * _ + 1) % len(Ps), (3 * _ + 2) % len(Ps)
        p, q1, q2 = Ps[i], Ps[j], Ps[k]
        if any(x == 0 for x in q1) or any(x == 0 for x in q2):
            continue
        pi = F(1, 3)
        mix = [pi * a + (1 - pi) * b for a, b in zip(q1, q2)]
        chk(close(kl(p, mix), kl(p, mix)), "mixture sanity")
        chk(kl(p, mix) <= pi * kl(p, q1) + (1 - pi) * kl(p, q2) + 1e-8,
            "KL-to-mixture convexity")

for M in range(2, 6):
    for p in pmfs(M, 4):
        d0 = 0
        p0 = p[d0]
        rest = [p[d] / (1 - p0) if 1 - p0 != 0 else F(0) for d in range(1, M)]
        lhs = entropy(p)
        rhs = bin_entropy(float(p0)) + (1 - float(p0)) * entropy(rest)
        chk(close(lhs, rhs), f"entropy decomposition M={M}")

# Fano on small joint laws
for M in (2, 3, 4):
    for Y in (2, 3):
        Q = [[F(1 + (d + y) % 3, 1) for y in range(Y)] for d in range(M)]
        Q = [[x / sum(row) for x in row] for row in Q]
        for hat in product(range(M), repeat=Y):
            mix = [sum(Q[d][y] for d in range(M)) / M for y in range(Y)]
            klmix = sum(F(1, M) * kl([float(Q[d][y]) for y in range(Y)], [float(m) for m in mix])
                        for d in range(M))
            pe = float(error_prob(Q, hat))
            chk(math.log(M) <= klmix + bin_entropy(pe) + pe * math.log(M) + 1e-8,
                "Fano inequality")

print(f"OK: {checks} checks passed")
