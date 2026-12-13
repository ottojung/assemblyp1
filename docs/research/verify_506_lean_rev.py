#!/usr/bin/env python3
"""Finite verifier for the reversal facts of Noisy5Reversal and the
deterministic core of the strong guard (#506, eps = 1/20).

Companion to docs/research/lean-506-reversal-guard.md.  Standard library only;
exact Fraction arithmetic; no randomness; no floating point in any decision.

It checks, for small instances only (the general statements are the Lean
theorems of AssemblyP1/Noisy5Reversal.lean and AssemblyP1/Noisy5BLGuardCore.lean):

  [A] the exactly-5% channel is normalised and symmetric;
  [B] Theorem A by exact enumeration: q_{rev S}(y) = q_S(rev y) for every read
      y, for every circular word S over the 4-letter alphabet in the listed
      ranges, and q_S is a probability law;
  [C] Corollary A1 on a toy branch: for a statistic F that is invariant under
      reversing every read, the distribution of F agrees under S and rev S,
      while for a chiral truth the oriented statistic (the read tuple itself)
      has different laws under S and rev S;
  [D] the strong-guard population statistics on binary words: for every
      L = 2..6, h = L+1..2L-1, S of length h and g of length L, either the
      Lemma SPLIT alternatives (BND) or (UM) or (Q) hold, or the pair lies in
      the tiny residual (equal letter frequencies, gamma_Let < 1/(250 sqrt L),
      Dmax < 1/(50 h)); and the tiny residual contains no pair with S
      primitive (the finite instance of (I-TINY)).

The computations are evidence for the listed finite instances; they do not
replace the kernel-checked general statements.
"""

from fractions import Fraction
from itertools import product

ALPHABET = range(4)

LAM = Fraction(14, 15)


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


# ---------------------------------------------------------------- guard core

def letter_freq(X, a):
    return Fraction(sum(1 for x in X if x == a), len(X))


def w_block(S, L, al):
    """sum_a Var_W(count_a(W)) over the uniform-start length-L window W."""
    h = len(S)
    p = [letter_freq(S, a) for a in al]
    tot = Fraction(0)
    for t in range(h):
        cnt = [sum(1 for j in range(L) if S[(t + j) % h] == a) for a in al]
        tot += sum((cnt[a] - L * p[a]) ** 2 for a in al)
    return tot / h


def lag(X, t, a, b):
    n = len(X)
    return Fraction(sum(1 for i in range(n) if X[i] == a and X[(i + t) % n] == b), n)


def stats(S, g, al):
    L = len(g)
    h = len(S)
    W = w_block(S, L, al)
    Wlet = LAM ** 2 * W
    Pdiff = LAM ** 2 * L ** 2 * sum(
        (letter_freq(S, a) - letter_freq(g, a)) ** 2 for a in al)
    gammas = [LAM * abs(letter_freq(S, a) - letter_freq(g, a)) for a in al]
    Dmax = max(abs(lag(S, h - L + s, b, a) - lag(g, s, b, a))
               for s in range(1, L) for a in al for b in al)
    return Wlet, Pdiff, gammas, Dmax


def primitive(X):
    n = len(X)
    for p in range(1, n):
        if n % p == 0 and all(X[i] == X[i % p] for i in range(n)):
            return False
    return True


def guard_checks():
    al = (0, 1)
    pairs = 0
    residual = 0
    for L in range(2, 7):
        for h in range(L + 1, 2 * L):
            for S in product(al, repeat=h):
                for g in product(al, repeat=L):
                    pairs += 1
                    Wlet, Pdiff, gammas, Dmax = stats(S, g, al)
                    bnd = Dmax >= Fraction(1, 50 * h)
                    # sqrt-free comparison for the two UM scales
                    um = any(ga ** 2 >= Fraction(49, 225 * L ** 4) or
                             ga ** 2 >= Fraction(1, 2000 * L ** 3) for ga in gammas)
                    # Wlet >= 1/(500 sqrt L)  <=>  Wlet^2 >= 1/(250000 L)
                    qtest = Wlet >= 0 and Wlet ** 2 >= Fraction(1, 250000 * L)
                    gamma_let = Wlet + Pdiff
                    # gamma_Let < 1/(250 sqrt L), squared (both sides nonnegative)
                    tiny = (all(letter_freq(S, a) == letter_freq(g, a) for a in al)
                            and gamma_let ** 2 < Fraction(1, 62500 * L) and
                            Dmax < Fraction(1, 50 * h))
                    assert bnd or um or qtest or tiny, (L, h, S, g, Wlet, Pdiff, Dmax)
                    if tiny:
                        residual += 1
                        assert not primitive(S), (L, h, S, g)
    print(f"[ok] [D] binary words L=2..6: {pairs} pairs satisfy (BND) or (UM) or (Q) "
          f"or the tiny residual; all {residual} residual S are imprimitive "
          "(finite instance of (I-TINY))")


def main():
    pairs = 0

    # [A] channel normalisation and symmetry
    for a in ALPHABET:
        assert sum(channel(a, b) for b in ALPHABET) == 1
        for b in ALPHABET:
            assert channel(a, b) == channel(b, a)
    print("[ok] [A] 5% channel rows sum to 1 and K(a,b) = K(b,a) (exact)")

    # [B] Theorem A, exact enumeration.  h = 4 is restricted to L <= 3.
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

    S = (0, 1, 2, 3)
    assert distribution(S, F_oriented) != distribution(rev(S), F_oriented)
    assert distribution(S, F_invariant) == distribution(rev(S), F_invariant)
    print("[ok] [C] chiral S = ACGT: oriented law differs from rev S, "
          "invariant statistic does not (exact)")

    # [D] strong-guard deterministic core, finite binary instances
    guard_checks()

    print(f"OK: all reversal and guard-core checks passed ({pairs} read-law checks)")


if __name__ == "__main__":
    main()
