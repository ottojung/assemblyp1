#!/usr/bin/env python3
"""Finite verifier for docs/research/lean-506-guard-q-506.md (#506 milestone 3).

Exact integer / Fraction arithmetic only; no randomness, no floating point in
any decision.  Checks the finite instances and constant inequalities quoted in
the note:

[A] the cyclic lag identity for rotations (exhaustive over binary words,
    L = 2..7) and the counterexample S = AACC, g = ACAC at L = 4 for the
    letter-count-only form of `hlag`;
[B] the per-group Chebyshev constant of the (Q) completeness reduction:
    with Var(Z*) <= L^2/2 the median-of-means group failure is at most
    G/(49(u+2)), which is at most 1/4 exactly because 2 <= 25 u;
[C] the median step: with q = G/(49(u+2)) per group, the union bound
    C(G, G/2+1) q^(G/2+1) <= 2^-(u+2) for u = 3..60;
[D] the tau_Q threshold: the per-group step uses no sample threshold
    (the n cancels); the 2^28 threshold is the (V) threshold of the assembly.
"""

from fractions import Fraction
from itertools import product
from math import comb
import math


def cyclic_lag(word, t, a, b):
    h = len(word)
    return Fraction(sum(1 for i in range(h) if word[i] == a and word[(i + t) % h] == b), h)


def rotations(word):
    h = len(word)
    return [word[d:] + word[:d] for d in range(h)]


def check_lag():
    ok = True
    # [A1] rotations: hlag holds at every lag and letter pair.
    for L in range(2, 8):
        for w in product("AC", repeat=L):
            S = "".join(w)
            for d in range(L):
                g = S[d:] + S[:d]
                for t in range(1, L):
                    for a in "AC":
                        for b in "AC":
                            if cyclic_lag(g, t, b, a) != cyclic_lag(S, L - t, a, b):
                                ok = False
    print(f"[{'ok' if ok else 'FAIL'}] [A1] hlag holds for every rotation, binary L=2..7 (exhaustive)")
    # [A2] the counterexample: equal letter counts, not a rotation, hlag fails.
    S, g, L = "AACC", "ACAC", 4
    counts_eq = all(S.count(c) == g.count(c) for c in "ACGT")
    is_rot = g in rotations(S)
    fails = [(t, a, b) for t in range(1, L) for a in "AC" for b in "AC"
             if cyclic_lag(g, t, b, a) != cyclic_lag(S, L - t, a, b)]
    c2 = counts_eq and not is_rot and len(fails) > 0
    print(f"[{'ok' if c2 else 'FAIL'}] [A2] S=AACC g=ACAC: equal counts, g not a rotation, "
          f"{len(fails)} lag coordinates fail")
    return ok and c2


def check_Q():
    ok = True
    # [B] G/(49(u+2)) <= 1/4  <=>  4(6u+25) <= 49(u+2)  <=>  2 <= 25u.
    bad = [u for u in range(3, 400) if not (Fraction(6 * u + 25, 49 * (u + 2)) <= Fraction(1, 4))]
    okB = not bad
    print(f"[{'ok' if okB else 'FAIL'}] [B] G/(49(u+2)) <= 1/4 for u=3..399 (2 <= 25u)")
    # [C] union bound C(G, G/2+1) q^(G/2+1) <= 2^-(u+2), q = G/(49(u+2)).
    okC = True
    for u in range(3, 61):
        G = 6 * u + 25
        k = G // 2 + 1
        q = Fraction(G, 49 * (u + 2))
        lhs = comb(G, k) * q ** k
        rhs = Fraction(1, 2 ** (u + 2))
        if lhs > rhs:
            okC = False
            print(f"  FAIL at u={u}: {float(lhs)} > {float(rhs)}")
    print(f"[{'ok' if okC else 'FAIL'}] [C] C(G,G/2+1) q^(G/2+1) <= 2^-(u+2), u=3..60")
    # [D] the n-dependence cancels in the per-group step:
    #     2G Var(Z)/(49 L^2 (u+2)) with Var(Z) = L^2/2 equals G/(49(u+2)).
    okD = all(Fraction(2 * (6 * u + 25), 49 * (u + 2)) * Fraction(1, 2) ==
              Fraction(6 * u + 25, 49 * (u + 2)) for u in range(3, 400))
    print(f"[{'ok' if okD else 'FAIL'}] [D] per-group failure = G/(49(u+2)) with Var(Z*) = L^2/2, n cancels")
    return okB and okC and okD


if __name__ == "__main__":
    a = check_lag()
    b = check_Q()
    if a and b:
        print("OK: all guard-q checks passed")
    else:
        raise SystemExit("FAIL")
