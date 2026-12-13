#!/usr/bin/env python3
"""Exact finite checks for docs/research/lean-506-k14-inversion.md.

Standard library only (fractions.Fraction).  No randomness, no floating
point in any decision.  The kernel-checked Lean claims are the authority;
this script is an independent finite cross-check of the small instances.

[A] the 4x4 5% channel K(a,a)=19/20, K(a,b)=1/60 is invertible with
    M(a,a)=59/56, M(a,b)=-1/56, and the m-fold tensor powers are inverse
    for m = 1, 2;
[B] exhaustive binary census at L = 15, 16 of the home-class predicate
    H_inv = forced successor map + single L-cycle against "15-windows
    pairwise distinct": the counterexample 0^15 1 at L = 16 is reported.
"""
from fractions import Fraction
from itertools import product

ALPHABET = (0, 1, 2, 3)
N15 = 15
N14 = 14


def windows(s, k):
    L = len(s)
    return [tuple(s[(i + j) % L] for j in range(k)) for i in range(L)]


def is_primitive(s):
    L = len(s)
    for p in range(1, L):
        if L % p == 0 and all(s[i] == s[i % p] for i in range(L)):
            return False
    return True


def counts(s, k):
    d = {}
    for w in windows(s, k):
        d[w] = d.get(w, 0) + 1
    return d


def home_class(s):
    """The note's H_inv at k = 15: forced successor map and one L-cycle."""
    L = len(s)
    d14, d15 = counts(s, N14), counts(s, N15)
    succ = {}
    for e, m in d14.items():
        if m == 0:
            continue
        nxt = {z for z in ALPHABET if d15.get(e + (z,), 0) > 0}
        if len(nxt) != 1:
            return False
        # successor node: drop first, append the unique letter
        succ[e] = e[1:] + (next(iter(nxt)),)
    # single L-cycle over the support, visiting L distinct nodes
    start = next(iter(succ))
    seen, x = set(), start
    for _ in range(L):
        if x in seen:
            return False
        seen.add(x)
        x = succ.get(x, None)
        if x is None:
            return False
    return x == start and len(seen) == L


def tensor(K, m):
    out = {}
    for x in product(range(4), repeat=m):
        for y in product(range(4), repeat=m):
            p = Fraction(1)
            for i in range(m):
                p *= K[(x[i], y[i])]
            out[(x, y)] = p
    return out


def check_channel():
    K = {(a, b): Fraction(19, 20) if a == b else Fraction(1, 60)
         for a in range(4) for b in range(4)}
    M = {(a, b): Fraction(59, 56) if a == b else -Fraction(1, 56)
         for a in range(4) for b in range(4)}
    for X, Y, name in ((K, M, "K*M"), (M, K, "M*K")):
        for a in range(4):
            for b in range(4):
                got = sum(X[(a, y)] * Y[(y, b)] for y in range(4))
                assert got == (1 if a == b else 0), (name, a, b, got)
    # tensor powers are inverse for m = 1, 2 (exact, small)
    for m in (1, 2):
        Km, Mm = tensor(K, m), tensor(M, m)
        base = tuple([0] * m)
        for w in product(range(4), repeat=m):
            got = sum(Km[(base, y)] * Mm[(y, w)] for y in product(range(4), repeat=m))
            assert got == (1 if base == w else 0), (m, w, got)
    print("[ok] [A] 4x4 channel inverse and tensor powers m=1,2")


def check_census():
    first = {}
    agree = {15: 0, 16: 0}
    total = {15: 0, 16: 0}
    for L in (15, 16):
        for s in product(range(2), repeat=L):
            if not is_primitive(s):
                continue
            total[L] += 1
            distinct = len(set(windows(s, N15))) == L
            home = home_class(s)
            if distinct == home:
                agree[L] += 1
            elif L not in first:
                first[L] = s
        print(f"    L={L}: primitive binary words {total[L]}, "
              f"agreements {agree[L]}, first mismatch "
              f"{''.join(map(str, first[L])) if L in first else 'none'}")
    assert first[16] == (0,) * 15 + (1,), first.get(16)
    print("[ok] [B] H_inv vs distinct 15-windows; 0^15 1 is the L=16 counterexample")


def main():
    check_channel()
    check_census()
    print("OK: x10-k14 inversion finite checks passed")


if __name__ == "__main__":
    main()
