#!/usr/bin/env python3
"""Finite verifier for the corrected Var(Z*) proof in
docs/research/lean-506-guard-q3-506.md (#506 milestone 3, epsilon = 1/20).

Exact arithmetic only: integer weights and fractions.Fraction.  No randomness
and no floating-point decisions (fractions are printed as fractions).

Literal read law at h = L: uniform start t, clean window = rotation of S,
then the symmetric 5% product channel.  A matching output letter has weight
57/60 and a mismatching letter weight 1/60, so a read y under start t has
probability (product of weights)/(L * 60^L).  The mean of X_a is
(L + 56*c_a)/60 where c_a is the count of a in S.

Checks:
[A] E[Z*] = 29L/300 for every DNA genome S, L = 1..5, and every binary
    genome S in {A,C}^L, L = 6.
[B] Var(Z*) <= L^2/2 on the same finite families (direct enumeration).
[C] The corrected identity Var(Z*) = kappa*L + 2*(sum M_ab^2 - L*theta)
    with kappa = 931/5625 and theta = 137/30000, computed from the exact
    one-position covariances M_ab for the window S itself (all rotations
    have the same letter counts, hence the same sigma_a and m_ab).
[D] The dropped-negative-term bound kappa*L + 2*sum M_ab^2 <= L^2/2, and
    sum M_ab^2 <= 551 L^2/90000, on the same families; plus the exact
    refutation of the old explicit bound 0.106L + 0.0217L^2 at S = AA, L = 2.
[E] Downstream arithmetic at c = 1/2, for u = 3..500: with G = 6u+25 and
    k = G/2+1, q = G/(49(u+2)) <= 1/4 and C(G,k) q^k <= 2^{-(u+2)}.
    (Finite range check; the q <= 1/4 inequality is elementary for all u.)
"""

from fractions import Fraction
from itertools import product
from math import comb

DNA = (0, 1, 2, 3)  # A, C, G, T
NAMES = "ACGT"
KAPPA = Fraction(931, 5625)
THETA = Fraction(137, 30000)
OLD_LIN = Fraction(106, 1000)
OLD_QUAD = Fraction(217, 10000)


def channel_q(clean, out):
    return Fraction(19, 20) if clean == out else Fraction(1, 60)


def components(S):
    """sigma_a, m_ab, M_ab for the clean word S (one fixed window)."""
    L = len(S)
    sigma = []
    for a in DNA:
        s = Fraction(0)
        for x in S:
            q = channel_q(x, a)
            s += q * (1 - q)
        sigma.append(s)
    m = [[Fraction(0)] * 4 for _ in DNA]
    for a in DNA:
        for b in DNA:
            s = Fraction(0)
            for x in S:
                s += channel_q(x, a) * channel_q(x, b)
            m[a][b] = s
    M = [[sigma[a] if a == b else -m[a][b] for b in DNA] for a in DNA]
    sum_m2 = sum((M[a][b] ** 2 for a in DNA for b in DNA), Fraction(0))
    return sigma, m, sum_m2


def direct_moments(S, reads, read_counts):
    """(E Z*, Var Z*) by literal enumeration over starts and reads."""
    L = len(S)
    counts = [S.count(a) for a in DNA]
    mu_num = [L + 56 * counts[a] for a in DNA]  # mu_a = mu_num/60
    denom = L * (60 ** L)
    ez_num = 0
    ez2_num = 0
    for y, X in zip(reads, read_counts):
        w = 0
        for t in range(L):
            p = 1
            for i in range(L):
                p *= 57 if y[i] == S[(t + i) % L] else 1
            w += p
        znum = sum((60 * X[a] - mu_num[a]) ** 2 for a in DNA)
        ez_num += w * znum
        ez2_num += w * znum * znum
    EZ = Fraction(ez_num, denom * 3600)
    EZ2 = Fraction(ez2_num, denom * 3600 * 3600)
    return EZ, EZ2 - EZ * EZ


def check_family(L, alphabet, label):
    reads = list(product(DNA, repeat=L))
    read_counts = [tuple(y.count(a) for a in DNA) for y in reads]
    ok = True
    worst = Fraction(-1)
    worst_name = None
    for S in product(alphabet, repeat=L):
        name = "".join(NAMES[a] for a in S)
        EZ, VarZ = direct_moments(S, reads, read_counts)
        _, _, sum_m2 = components(S)
        ident = KAPPA * L + 2 * (sum_m2 - L * THETA)
        bound = KAPPA * L + 2 * sum_m2
        checks = [
            EZ == Fraction(29 * L, 300),
            VarZ <= Fraction(L * L, 2),
            VarZ == ident,
            bound <= Fraction(L * L, 2),
            sum_m2 <= Fraction(551 * L * L, 90000),
        ]
        if not all(checks):
            ok = False
            print(f"  FAIL {label} S={name} checks={checks} "
                  f"E={EZ} Var={VarZ} ident={ident} bound={bound} sumM2={sum_m2}")
        ratio = VarZ / (L * L)
        if ratio > worst:
            worst, worst_name = ratio, name
    print(f"  {label} L={L}: ok={ok}, max Var/L^2 = {worst} at S={worst_name}")
    if S == (0, 0):
        pass
    return ok


def main():
    ok = True
    print("[A]-[D] exhaustive direct enumeration, all DNA genomes:")
    for L in range(1, 6):
        ok &= check_family(L, DNA, "DNA")
    print("[A]-[D] exhaustive direct enumeration, binary genomes:")
    ok &= check_family(6, (0, 1), "binary")

    # Exact refutation of the old explicit bound at S = AA, L = 2.
    reads = list(product(DNA, repeat=2))
    read_counts = [tuple(y.count(a) for a in DNA) for y in reads]
    _, VarAA = direct_moments((0, 0), reads, read_counts)
    old = OLD_LIN * 2 + OLD_QUAD * 4
    refuted = VarAA > old
    print(f"  S=AA, L=2: Var(Z*) = {VarAA}; old bound = {old}; refuted = {refuted}")
    ok &= refuted and VarAA == Fraction(7859, 22500)

    print("[E] downstream arithmetic at c = 1/2 (u = 3..500):")
    okE = True
    min_threshold = None
    for u in range(3, 501):
        G = 6 * u + 25
        k = G // 2 + 1
        q = Fraction(G, 49 * (u + 2))
        if not (q <= Fraction(1, 4) and comb(G, k) * q ** k <= Fraction(1, 2 ** (u + 2))):
            okE = False
            print(f"  FAIL u={u} q={q}")
        # Largest c with (2c)*G/(49(u+2)) <= 1/4 at this u.
        thr = Fraction(49 * (u + 2), 8 * G)
        if min_threshold is None or thr < min_threshold:
            min_threshold = thr
    print(f"  q<=1/4 and C(G,k)q^k<=2^-(u+2) ok={okE}; "
          f"min over range of c-threshold for q<=1/4 is {min_threshold}")
    ok &= okE
    if ok:
        print("OK: guard-q3 variance checks passed")
    else:
        raise SystemExit("FAIL")


if __name__ == "__main__":
    main()
