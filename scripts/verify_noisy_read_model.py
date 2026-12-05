#!/usr/bin/env python3
"""Independent exact-arithmetic checks of the symmetric sequencing channel.

The Lean theorems provide the universal proof. This script independently
checks small circular genomes, channel composition, and numerical scaling.
No third-party Python packages are required.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import prod


def spectrum(s, length):
    return Counter(tuple(s[(i+j) % len(s)] for j in range(length))
                   for i in range(len(s)))


def channel(e, x, y):
    return 1-e if x == y else e/3


def law_numerators(s, length, e):
    """All read probabilities, with common denominator G*(3*b)^L."""
    a, b = e.numerator, e.denominator
    same, other = 3*(b-a), a
    counts = spectrum(s, length)
    words = tuple(product(range(4), repeat=length))
    nums = tuple(sum(count*prod(same if i == j else other
                               for i, j in zip(x,y))
                     for x,count in counts.items())
                 for y in words)
    den = len(s)*(3*b)**length
    assert sum(nums) == den
    return nums, den


def affinity(s, t, length, e):
    a, d = law_numerators(s, length, e)
    b, f = law_numerators(t, length, e)
    with localcontext() as ctx:
        ctx.prec = 70
        return sum((Decimal(x*y)/Decimal(d*f)).sqrt()
                   for x,y in zip(a,b))



def distinguishing_order(s, t, length):
    """Least joint marginal order distinguishing two equal-length circles."""
    cs, ct = spectrum(s, length), spectrum(t, length)
    for k in range(1, length+1):
        for positions in combinations(range(length), k):
            def marginal(c):
                out = Counter()
                for w, n in c.items():
                    out[tuple(w[i] for i in positions)] += n
                return out
            if marginal(cs) != marginal(ct):
                return k
    return None


def verify_marginal_refinement():
    # Equal one-position frequencies, differing pair frequencies.
    pairs = [
        ((0,0,1,1), (0,1,0,1), range(2,5)),
        ((0,0,0,1,1,0,1,1), (0,0,0,0,1,1,1,1), range(2,6)),
        ((0,0,1,1,2,2,3,3), (0,1,2,3,0,1,2,3), range(2,6)),
    ]
    rates = [Fraction(0), Fraction(1,4), Fraction(3,4),
             Fraction(9,10), Fraction(1)]
    for s,t,lengths in pairs:
        for length in lengths:
            d = distinguishing_order(s,t,length)
            assert d == 2
            for e in rates:
                # Exact integer prefix marginalization, including singular
                # and zero-mass endpoint rates.
                for genome in (s,t):
                    a,den = law_numerators(genome,length,e)
                    b,short_den = law_numerators(genome,length-1,e)
                    assert all(sum(a[4*i:4*i+4])*short_den == n*den
                               for i,n in enumerate(b))
                with localcontext() as ctx:
                    ctx.prec = 60
                    rho = affinity(s,t,length,e)
                    shorter = affinity(s,t,length-1,e)
                    assert rho <= shorter + Decimal("1e-59")
                    bound = abs(1-4*e/3)**(2*d)/Fraction(2*len(s)**2)
                    bound = Decimal(bound.numerator)/Decimal(bound.denominator)
                    assert 1-rho + Decimal("1e-59") >= bound
            # Verify the order of the deficit near the uninformative
            # channel on both sides; constants may change with read length.
            with localcontext() as ctx:
                ctx.prec = 60
                for sign in (-1,1):
                    scaled = []
                    for k in (4,5):
                        e = Fraction(3,4)+sign*Fraction(1,10**k)
                        lam = abs(1-4*e/3)
                        lam = Decimal(lam.numerator)/Decimal(lam.denominator)
                        scaled.append((1-affinity(s,t,length,e))/lam**(2*d))
                    assert scaled[0] > 0
                    assert abs(scaled[1]/scaled[0]-1) < Decimal("0.002")
        print(f"Marginal degree 2, exact prefix law and affinity bounds: "
              f"G={len(s)}, L={list(lengths)} passed.")

def main():
    rates = [Fraction(0), Fraction(3,1000), Fraction(1,4),
             Fraction(3,4), Fraction(9,10), Fraction(1)]
    for e in rates:
        for x in range(4):
            assert sum(channel(e,x,y) for y in range(4)) == 1
            assert all(channel(e,x,y) >= 0 for y in range(4))
        if e != Fraction(3,4):
            eta = -e/(1-4*e/3)
            for x,z in product(range(4), repeat=2):
                assert sum(channel(e,x,y)*channel(eta,y,z)
                           for y in range(4)) == int(x==z)
    checked = 0
    for g in range(2,5):
        for length in range(2,g+1):
            # Only one representative per distinct clean spectrum is needed.
            reps = {}
            for s in product(range(4), repeat=g):
                key = tuple(sorted(spectrum(s,length).items()))
                reps.setdefault(key,s)
            for e in rates:
                seen = set()
                for s in reps.values():
                    nums, den = law_numerators(s,length,e)
                    if e == Fraction(3,4):
                        assert all(v*4**length == den for v in nums)
                    else:
                        assert nums not in seen, (g,length,e,s)
                    seen.add(nums)
                    if e == 0:
                        for y,num in zip(product(range(4),repeat=length),nums):
                            assert num*g == spectrum(s,length)[y]*den
                    checked += 1
    print(f"Exact checks of {checked} genome/rate/length combinations passed.")
    a,b = (0,0,1,1),(0,1,0,1)
    c,d = (0,0,0,0),(1,1,1,1)
    with localcontext() as ctx:
        ctx.prec = 60
        for e in rates:
            if e == Fraction(3,4):
                assert affinity(a,b,2,e) == 1
                continue
            lam = 1-4*e/3
            bound = lam**4/Fraction(2*len(a)**2)
            bound = Decimal(bound.numerator)/Decimal(bound.denominator)
            assert 1-affinity(a,b,2,e) >= bound
            assert 1-affinity(c,d,2,e) >= bound
        for sign in [-1,1]:
            for k in [2,3,4]:
                e = Fraction(3,4)+sign*Fraction(1,10**k)
                lam = abs(1-4*e/3)
                lam = Decimal(lam.numerator)/Decimal(lam.denominator)
                ratio2 = (1-affinity(a,b,2,e))/lam**4
                ratio1 = (1-affinity(c,d,2,e))/lam**2
                assert abs(ratio2-Decimal("0.5")) < Decimal(2)*Decimal(10)**(-k)
                assert abs(ratio1-Decimal("2")) < Decimal(4)*Decimal(10)**(-k)
                print(f"near singular e={float(e):.4f}: "
                      f"pair degree 2 ratio={ratio2:.8f}; "
                      f"pair degree 1 ratio={ratio1:.8f}")
    verify_marginal_refinement()
    print("Noisy-read checks passed.")


if __name__ == "__main__":
    main()

