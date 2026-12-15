#!/usr/bin/env python3
"""Independent re-computation for the review of the guard-q3 variance work
(docs/research/lean-506-guard-q3-review.md, #506 milestone 3, epsilon = 1/20).

This deliberately uses a different method from
docs/research/verify_506_guard_q3_var.py: instead of enumerating reads and
summing their weights, it propagates the exact distribution of the letter-count
vector through the product channel for each clean-window start, then evaluates
Z* on the count vector.  Everything is fractions.Fraction; no floating point is
used in a decision.

Checks, at h = L under the literal read law (uniform start, rotation window,
5% symmetric product channel):
  * E[Z*] = 29L/300;
  * Var(Z*) <= (7999/45000) L^2 and Var(Z*) <= L^2/2;
  * Var(Z*) = kappa L + 2 (sum_{a,b} M_ab^2 - sum_i sum_{a,b} Mi_ab^2) with
    kappa = 931/5625;
  * sum_{a,b} M_ab^2 <= 551 L^2/90000 and sum_i sum_{a,b} Mi_ab^2 = L*137/30000;
  * the maximum Var(Z*)/L^2 values quoted in the note for L = 1..5 (all DNA
    genomes) and L = 6 (binary genomes); binary L = 7 is added beyond the note;
  * the reviewer's all-u binomial argument: q <= 43/245 for u >= 3,
    C(G,k) <= 2^G, base case 2^48 <= (245/43)^22 and growth step
    2^7 <= (245/43)^3, plus the actual inequality for u = 3..500.
"""

from fractions import Fraction
from itertools import product

DNA = (0, 1, 2, 3)
NAMES = "ACGT"
KAPPA = Fraction(931, 5625)
THETA = Fraction(137, 30000)

EXPECTED_MAX = {
    (1, "DNA"): Fraction(931, 5625),
    (2, "DNA"): Fraction(7859, 90000),
    (3, "DNA"): Fraction(827, 13500),
    (4, "DNA"): Fraction(8681, 180000),
    (5, "DNA"): Fraction(2273, 56250),
    (6, "binary"): Fraction(9503, 270000),
}


def q(clean, out):
    return Fraction(19, 20) if clean == out else Fraction(1, 60)


def moments(S):
    """Exact (E Z*, Var Z*) under the literal h = L read law."""
    L = len(S)
    counts = [S.count(a) for a in DNA]
    mu = [Fraction(L + 56 * counts[a], 60) for a in DNA]
    EZ = Fraction(0)
    EZ2 = Fraction(0)
    for t in range(L):
        clean = [S[(t + i) % L] for i in range(L)]
        dist = {(0, 0, 0, 0): Fraction(1)}
        for c in clean:
            nd = {}
            for cnt, pr in dist.items():
                for x in DNA:
                    p = pr * q(c, x)
                    if p == 0:
                        continue
                    key = list(cnt)
                    key[x] += 1
                    key = tuple(key)
                    nd[key] = nd.get(key, Fraction(0)) + p
            dist = nd
        for cnt, pr in dist.items():
            z = sum((cnt[a] - mu[a]) ** 2 for a in DNA)
            EZ += pr * z
            EZ2 += pr * z * z
    EZ /= L
    EZ2 /= L
    return EZ, EZ2 - EZ * EZ


def M_and_Mi(S):
    """sum_{a,b} M_ab^2 and sum_i sum_{a,b} Mi_ab^2 for the window S."""
    L = len(S)
    sigma = [sum(q(x, a) * (1 - q(x, a)) for x in S) for a in DNA]
    m = [[sum(q(x, a) * q(x, b) for x in S) for b in DNA] for a in DNA]
    M = [[sigma[a] if a == b else -m[a][b] for b in DNA] for a in DNA]
    sumM2 = sum(M[a][b] ** 2 for a in DNA for b in DNA)
    sumMi2 = Fraction(0)
    for i in range(L):
        for a in DNA:
            for b in DNA:
                qa, qb = q(S[i], a), q(S[i], b)
                Mi = (qa if a == b else Fraction(0)) - qa * qb
                sumMi2 += Mi * Mi
    return sumM2, sumMi2


def check_family(L, alphabet, label):
    ok = True
    worst = Fraction(-1)
    worst_name = None
    for S in product(alphabet, repeat=L):
        name = "".join(NAMES[a] for a in S)
        EZ, Var = moments(S)
        sumM2, sumMi2 = M_and_Mi(S)
        ident = KAPPA * L + 2 * (sumM2 - sumMi2)
        checks = [
            EZ == Fraction(29 * L, 300),
            Var <= Fraction(7999 * L * L, 45000),
            Var <= Fraction(L * L, 2),
            Var == ident,
            sumM2 <= Fraction(551 * L * L, 90000),
            sumMi2 == L * THETA,
        ]
        if not all(checks):
            ok = False
            print("  FAIL", label, L, name, checks, "E=", EZ, "Var=", Var)
        ratio = Var / (L * L)
        if ratio > worst:
            worst, worst_name = ratio, name
    expected = EXPECTED_MAX.get((L, label))
    if expected is not None:
        ok = ok and worst == expected
        print(f"  {label} L={L}: ok={ok}, max Var/L^2 = {worst} at S={worst_name} "
              f"(note: {expected}, match={worst == expected})")
    else:
        print(f"  {label} L={L}: ok={ok}, max Var/L^2 = {worst} at S={worst_name} "
              f"(beyond the note)")
    return ok


def check_binomial_all_u(limit=500):
    """Reviewer observation: C(G,k) q^k <= 2^-(u+2) for all u >= 3.

    Proof core, checked exactly with integers: q <= 43/245 for u >= 3,
    C(G,k) <= 2^G, the base case 2^48 <= (245/43)^22 at u = 3 and the growth
    step 2^7 <= (245/43)^3.  The actual inequality is also checked exactly
    for u = 3..limit as a sanity check of the range claimed by the packet.
    """
    from math import comb
    base = 2 ** 48 * 43 ** 22 <= 245 ** 22
    growth = 2 ** 7 * 43 ** 3 <= 245 ** 3
    actual = True
    for u in range(3, limit + 1):
        G = 6 * u + 25
        k = (G + 1) // 2
        q = Fraction(G, 49 * (u + 2))
        if not (q <= Fraction(43, 245)
                and comb(G, k) * q ** k <= Fraction(1, 2 ** (u + 2))):
            actual = False
            print(f"  FAIL binomial u={u}")
    print(f"  binomial: proof core base={base} growth={growth}; "
          f"actual inequality for u=3..{limit}: {actual}")
    return base and growth and actual


def main():
    ok = True
    for L in range(1, 6):
        ok &= check_family(L, DNA, "DNA")
    for L in (6, 7):
        ok &= check_family(L, (0, 1), "binary")
    ok &= check_binomial_all_u()
    _, VarAA = moments((0, 0))
    print(f"  S=AA L=2: Var = {VarAA} == 7859/22500: {VarAA == Fraction(7859, 22500)}; "
          f"Var/L^2 == 7859/90000: {VarAA / 4 == Fraction(7859, 90000)}")
    ok &= VarAA == Fraction(7859, 22500)
    print("OK: independent guard-q3 variance checks passed" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
