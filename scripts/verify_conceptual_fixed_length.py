#!/usr/bin/env python3
"""Exact, exhaustive check of the AAACCACC same-length failure example.

Enumerate every length-eight DNA candidate, then every empirical type for
small n. No Monte Carlo, no floating-point likelihood comparisons. For full
observed support, aggregate the six types into three groups to calculate
the exact conditional failure probability at larger n.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

S = "AAACCACC"
G, L = len(S), 3

def spectrum(s):
    t = s + s[: L - 1]
    return Counter(t[i:i+L] for i in range(G))

p = spectrum(S)
W = sorted(p)
truth = tuple(p[w] for w in W)
assert W == ["AAA", "AAC", "ACC", "CAA", "CAC", "CCA"]
assert truth == (1, 1, 2, 1, 1, 2)

def maximal_vectors():
    vectors = {
        tuple(c[w] for w in W)
        for word in product("ACGT", repeat=G)
        for c in [spectrum("".join(word))]
    }
    # With observed counts nonnegative, a componentwise dominated vector
    # cannot strictly beat the truth unless its dominator also does.
    return sorted(v for v in vectors if not any(
        v != z and all(a <= b for a, b in zip(v, z))
        for z in vectors
    ))

def types(n, k):
    if k == 1:
        yield (n,), 1
        return
    for a in range(n + 1):
        for rest, coefficient in types(n - a, k - 1):
            yield (a,) + rest, comb(n, a) * coefficient

def exact_small(n, maximal):
    powers = [[v**i for i in range(n + 1)] for v in range(G+1)]
    error = full_error = full_mass = mass = 0
    competitors = [v for v in maximal if v != truth]
    for x, coeff in types(n, len(W)):
        truth_score = 1 << (x[2] + x[5])
        weight = coeff * truth_score
        mass += weight
        full = all(x)
        if full:
            full_mass += weight
        if any(prod(powers[v[i]][a] for i, a in enumerate(x)) > truth_score
               for v in competitors):
            error += weight
            if full:
                full_error += weight
    assert mass == G**n
    return Fraction(error, mass), Fraction(full_error, full_mass), full_mass

def full_exact(n):
    """Given all six true types seen, only one projected vector can beat p.

    Group A = AAA (one start), B = ACC, CCA (two starts each), C =
    AAC, CAA, CAC (one each). Full support forces all groups' members
    to occur. The alternative's ratio is 2**(a-b). Count ordered start
    sequences by inclusion-exclusion on B and C.
    """
    total = fail = tie = 0
    for a in range(1, n+1):
        for b in range(2, n-a-2):
            c = n-a-b
            if c < 3:
                continue
            w = comb(n,a)*comb(n-a,b)*(4**b-2*2**b)*(3**c-3*2**c+3)
            total += w
            if a > b:
                fail += w
            elif a == b:
                tie += w
    return Fraction(fail, total), Fraction(tie, total), total

def main():
    maximal = maximal_vectors()
    assert len(maximal) == 14
    assert [v for v in maximal if all(v)] == [truth, (2,1,1,1,1,1)]
    print("n | P(strict defeat) | P(strict defeat | full support) | P(full support)")
    for n in (8,16,32):
        err, cond, mass = exact_small(n, maximal)
        f, _, total = full_exact(n)
        assert f == cond and total == mass
        print(f"{n} | {float(err):.10%} | {float(cond):.10%} | {float(Fraction(mass,G**n)):.10%}", flush=True)
    for n in (64,128,256):
        f,t,m = full_exact(n)
        assert f > 0
        print(f"{n} | not evaluated | {float(f):.12%} | {float(Fraction(m,G**n)):.10%}", flush=True)
    # Repeating the original witness preserves strict defeat and all support.
    for k in (1,2,10):
        x = (3*k,k,k,k,k,k)
        assert sum(x) == 8*k and all(x)
        assert prod(v**a for v,a in zip((2,1,1,1,1,1),x)) == 2**k * prod(v**a for v,a in zip(truth,x))
    print("Exact full-support failure remains positive at all tested larger sample sizes.")

if __name__ == "__main__":
    main()
