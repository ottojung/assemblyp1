#!/usr/bin/env python3
"""Finite verifier for the Var(Z*) input of docs/research/lean-506-guard-q2-506.md
(#506 milestone 3, exactly epsilon = 1/20).

Exact rational arithmetic only (fractions.Fraction); no randomness, no
floating point in any decision.

The read law at h = L is: a uniform start t in Fin L, the clean window
S.window L t, then each of the L letters passes independently through the
symmetric 5% channel baseChannel(1/20).  For a genome S of length L this is
a distribution over the 4^L reads.

Z* = sum_{a in DNA} (X_a - mu_a)^2,  X_a = readCount of the read, and
mu_a = E[X_a] (exact under the same law).

[A] E[Z*] = 29 L / 300 for every S (the note's mean step).
[B] Var(Z*) <= L^2/2 for every genome S of length L, L = 1..5
    (exhaustive over all 4^L genomes; each genome's exact read
    distribution is enumerated over all 4^L reads).
[C] The same bound also holds with S restricted to binary words
    (S in {A,C}^L), L = 1..6, which is the family the earlier verifiers
    used.
[D] The worst case over S is attained, and max_S Var(Z*)/L^2 is reported
    so the constant 1/2 is not merely a numerical coincidence.

The h = L read law is used because [[S]] = 0 in the completeness regime
(Wblock_eq_zero_of_len_eq); this is a finite statement about that law.
"""

from fractions import Fraction
from itertools import product

DNA = "ACGT"
EPS = Fraction(1, 20)


def base(x, y):
    return (1 - EPS) if x == y else EPS / 3


def read_distribution(S):
    """Exact distribution of one read at h = L (dict read -> Fraction)."""
    L = len(S)
    dist = {}
    for t in range(L):
        W = S[t:] + S[:t]
        for y in product(DNA, repeat=L):
            p = Fraction(1, L)
            for i in range(L):
                p *= base(W[i], y[i])
            if p:
                dist[y] = dist.get(y, 0) + p
    return dist


def moments(S):
    L = len(S)
    dist = read_distribution(S)
    counts = {a: [sum(1 for c in y if c == a) for y in dist] for a in DNA}
    # mu_a = E[X_a]
    mu = {a: sum((dist[y] * sum(1 for c in y if c == a) for y in dist), Fraction(0))
          for a in DNA}
    # E[Z*], Var(Z*) by direct summation with Fractions
    EZ = Fraction(0)
    EZ2 = Fraction(0)
    for y, p in dist.items():
        X = {a: sum(1 for c in y if c == a) for a in DNA}
        z = sum((X[a] - mu[a]) ** 2 for a in DNA)
        EZ += p * z
        EZ2 += p * z * z
    return mu, EZ, EZ2 - EZ * EZ


def check_L(L, alphabet):
    okA = okB = True
    worst = Fraction(0)
    worstS = None
    for S in ("".join(w) for w in product(alphabet, repeat=L)):
        mu, EZ, VarZ = moments(S)
        target_mean = Fraction(29 * L, 300)
        if EZ != target_mean:
            okA = False
            print(f"  [A] FAIL mean at S={S}: {float(EZ)} != {float(target_mean)}")
        if VarZ > Fraction(L * L, 2):
            okB = False
            print(f"  [B] FAIL Var at S={S}: {float(VarZ)} > {L*L/2}")
        if VarZ > worst:
            worst, worstS = VarZ, S
    return okA, okB, worst, worstS


def main():
    ok = True
    allA = allB = True
    print("[A]/[B] exhaustive over all genomes S of length L (full DNA alphabet):")
    for L in range(1, 6):
        a, b, worst, worstS = check_L(L, DNA)
        allA &= a
        allB &= b
        print(f"  L={L}: mean ok={a}, Var<=L^2/2 ok={b}, "
              f"max Var(Z*)={float(worst):.6f} at S={worstS}, L^2/2={L*L/2}")
    print(f"[{'ok' if allA else 'FAIL'}] [A] E[Z*] = 29L/300 for every S, L=1..5")
    print(f"[{'ok' if allB else 'FAIL'}] [B] Var(Z*) <= L^2/2 for every S, L=1..5")

    binA = binB = True
    print("[C] exhaustive over binary genomes S in {A,C}^L:")
    for L in range(1, 7):
        a, b, worst, worstS = check_L(L, "AC")
        binA &= a
        binB &= b
        print(f"  L={L}: mean ok={a}, Var<=L^2/2 ok={b}, "
              f"max Var(Z*)={float(worst):.6f} at S={worstS}")
    print(f"[{'ok' if binA else 'FAIL'}] [C] binary family, L=1..6")
    ok = allA and allB and binA and binB
    if ok:
        print("OK: Var(Z*) checks passed")
    else:
        raise SystemExit("FAIL")


if __name__ == "__main__":
    main()
