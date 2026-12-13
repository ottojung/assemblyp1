#!/usr/bin/env python3
"""Exact finite verifier for the refutation of Lemma CV of the strong guard.

Lemma CV of docs/research/full-read-bl-guard-strong-506.md claims
`Var_S(X_a) <= (27/100) L` for every letter `a` and every truth length
`h >= L`, where the read is a uniform-start contiguous window of the
circular genome followed by the 5% substitution channel.  This script
recomputes, with exact `Fraction` arithmetic, the window-count variance for
`S = A^13 C^14`, `h = 27`, `L = 18`, `a = A`, and checks

* `[A]` `Var(C_A) = 34/3` and hence `Var(X_A) >= (196/225)(34/3)
  = 6664/675 > 243/50 = (27/100) 18`, so Lemma CV is false;
* `[B]` the variance decomposition used in Lean for a few small instances,
  by brute-force enumeration of every noisy read, so the decomposition is
  not specific to the counterexample;
* `[C]` the hypergeometric formula quoted in the source note is a different
  quantity (uniform L-subset, not contiguous window) on the counterexample.

Only the standard library and `fractions.Fraction` are used; no randomness
and no floating point enters any decision.
"""

from fractions import Fraction as F
from itertools import product

EPS = F(1, 20)


def base(x, y):
    return 1 - EPS if x == y else EPS / 3


def window(S, t, L):
    return [S[(t + j) % len(S)] for j in range(L)]


def window_moments(W, a):
    """Mean and variance of the count of `a` in one noisy read of window W."""
    mean = sum(base(x, a) for x in W)
    var = sum(base(x, a) * (1 - base(x, a)) for x in W)
    return mean, var


def var_x(S, L, a):
    """Exact Var(X_a): law of total variance over the uniform window."""
    h = len(S)
    ms = [window_moments(window(S, t, L), a) for t in range(h)]
    EX = sum(m for m, _ in ms) / h
    EX2 = sum(v + m * m for m, v in ms) / h
    return EX2 - EX * EX


def var_c(S, L, a):
    h = len(S)
    C = [window(S, t, L).count(a) for t in range(h)]
    mu = F(sum(C), h)
    return sum((c - mu) ** 2 for c in C) / h, C


def brute_var_x(S, L, a):
    """Direct enumeration of every noisy read, independent of the window
    decomposition."""
    h = len(S)
    reads = list(product(range(4), repeat=L))
    law = []
    for y in reads:
        p = sum(
            _prod(base(W[j], y[j]) for j in range(L))
            for W in (window(S, t, L) for t in range(h))
        ) / h
        law.append((p, sum(1 for x in y if x == a)))
    EX = sum(p * x for p, x in law)
    EX2 = sum(p * x * x for p, x in law)
    return EX2 - EX * EX


def _prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def main():
    # [A] The counterexample.
    S = [0] * 13 + [1] * 14
    L, a = 18, 0
    vc, C = var_c(S, L, a)
    vx = var_x(S, L, a)
    assert sum(C) == L * 13
    assert vc == F(34, 3), vc
    assert F(196, 225) * vc == F(6664, 675)
    assert F(27, 100) * L == F(243, 50)
    assert F(243, 50) < F(196, 225) * vc <= vx
    print("[ok] [A] S=A^13 C^14, h=27, L=18, a=A: sum_t C(t) = L*13 = 234")
    print(f"[ok] [A] Var(C_A) = {vc} and Var(X_A) = {vx}")
    print(f"[ok] [A] (196/225) Var(C_A) = {F(196,225)*vc} > 243/50 = (27/100) 18")
    print("[ok] [A] so Lemma CV is false")

    # [B] The decomposition on small instances, against full enumeration.
    tested = 0
    for hh, LL, TT in [
        (4, 2, [0, 0, 1, 2]),
        (4, 3, [0, 1, 1, 2]),
        (5, 2, [0, 1, 0, 1, 2]),
        (5, 3, [0, 0, 1, 2, 2]),
        (6, 3, [0, 1, 2, 0, 1, 2]),
    ]:
        for a in range(4):
            bf = brute_var_x(TT, LL, a)
            dec = var_x(TT, LL, a)
            assert bf == dec, (hh, LL, a, bf, dec)
            tested += 1
    print(f"[ok] [B] window decomposition = brute-force noisy variance on {tested} (S,L,a) instances")

    # [D] The counterexample truth is primitive, and the failure is systematic.
    def primitive(T):
        h = len(T)
        return all(any(T[i] != T[i % d] for i in range(h))
                   for d in range(1, h) if h % d == 0)
    assert primitive(S)
    bad = 0
    for LL in range(18, 31):
        hh = LL + LL // 2
        TT = [0] * (hh // 2) + [1] * (hh - hh // 2)
        if var_x(TT, LL, 0) > F(27, 100) * LL:
            bad += 1
    assert bad == 13
    print(f"[ok] [D] S=A^13 C^14 is primitive; all 13 block cases L=18..30, h=L+L/2 violate CV")

    # [C] The hypergeometric formula is a different quantity.
    h = len(S)
    p = F(13, 27)
    hyper = L * p * (1 - p) * F(h - L, h - 1)
    assert hyper != vc
    print(f"[ok] [C] hypergeometric L p (1-p) (h-L)/(h-1) = {hyper} != Var(C_A) = {vc}")

    print("OK: all guard-random checks passed")


if __name__ == "__main__":
    main()
