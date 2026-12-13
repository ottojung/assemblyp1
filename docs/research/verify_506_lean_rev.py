#!/usr/bin/env python3
"""Finite verifier for the reversal facts of Noisy5Reversal (#506, eps = 1/20).

Companion to docs/research/lean-506-reversal-guard.md.  Standard library only;
exact Fraction arithmetic; no randomness; no floating point in any decision.

It checks, for small instances only (the general statements are the Lean
theorems of AssemblyP1/Noisy5Reversal.lean):

  [A] the exactly-5% channel is normalised and symmetric;
  [B] Theorem A by exact enumeration: q_{rev S}(y) = q_S(rev y) for every read
      y, for every circular word S over the 4-letter alphabet in the listed
      ranges, and q_S is a probability law;
  [C] Corollary A1 on a toy branch: for a statistic F that is invariant under
      reversing every read, the distribution of F agrees under S and rev S,
      while for a chiral truth the oriented statistic (the read tuple itself)
      has different laws under S and rev S.

The computations are evidence for the listed finite instances; they do not
replace the kernel-checked general statements.
"""

from fractions import Fraction
from itertools import product

ALPHABET = range(4)


def channel(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def read_channel(x, y):
    p = Fraction(1)
    for a, b in zip(x, y):
        p *= channel(a, b)
    return p


def q(S, L, y):
    h = len(S)
    tot = Fraction(0)
    for s in range(h):
        x = tuple(S[(s + j) % h] for j in range(L))
        tot += read_channel(x, y)
    return tot / h


def rev(w):
    return tuple(reversed(w))


def main():
    checks = 0

    # [A] channel normalisation and symmetry
    for a in ALPHABET:
        assert sum(channel(a, b) for b in ALPHABET) == 1
        for b in ALPHABET:
            assert channel(a, b) == channel(b, a)
    print("[ok] [A] 5% channel rows sum to 1 and K(a,b) = K(b,a) (exact)")

    # [B] Theorem A, exact enumeration.  h = 4 is restricted to L <= 3.
    pairs = 0
    for h in (2, 3, 4):
        for L in range(0, 5):
            if h == 4 and L == 4:
                continue
            for S in product(ALPHABET, repeat=h):
                for y in product(ALPHABET, repeat=L):
                    assert q(rev(S), L, y) == q(S, L, rev(y)), (S, L, y)
                    pairs += 1
                assert sum(q(S, L, y) for y in product(ALPHABET, repeat=L)) == 1
    print(f"[ok] [B] q_rev(S)(y) = q_S(rev y) for {pairs} (S, y) pairs and "
          "q_S is a probability law (exact)")

    # [C] Corollary A1 on a toy branch: n = 2 reads of length L = 2.
    L, n = 2, 2
    universe = list(product(ALPHABET, repeat=L))
    tuples = list(product(universe, repeat=n))

    def tuple_lik(S, r):
        p = Fraction(1)
        for y in r:
            p *= q(S, L, y)
        return p

    def canon(w):
        return min(w, rev(w))

    def F_invariant(r):
        return tuple(sorted(canon(w) for w in r))

    def F_oriented(r):
        return r

    def distribution(S, F):
        d = {}
        for r in tuples:
            d[F(r)] = d.get(F(r), Fraction(0)) + tuple_lik(S, r)
        return d

    for S in product(ALPHABET, repeat=3):
        assert distribution(S, F_invariant) == distribution(rev(S), F_invariant)
    print("[ok] [C] invariant statistic F has the same law under S and rev S "
          "for every S of length 3 (exact, n = 2, L = 2)")

    # a chiral truth: the oriented statistic separates S from rev S
    S = (0, 1, 2, 3)
    assert distribution(S, F_oriented) != distribution(rev(S), F_oriented)
    assert distribution(S, F_invariant) == distribution(rev(S), F_invariant)
    print("[ok] [C] chiral S = ACGT: oriented law differs from rev S, "
          "invariant statistic does not (exact)")

    print(f"OK: all reversal checks passed ({checks + pairs} exact checks)")


if __name__ == "__main__":
    main()
