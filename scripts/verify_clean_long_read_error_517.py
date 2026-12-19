#!/usr/bin/env python3
"""Independent exact-census tests of the clean long-read theorem."""
import sys
from itertools import product
from math import comb
from fractions import Fraction
from pathlib import Path
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
from clean_long_read_error import (coverage_failure_fast, long_gap_pair_bound,
    missing_interval_pair_bound, long_read_bounds, shortest_unique_k, gaps)
from exact_ml_error import coverage_failure, necklaces, spectrum, canonical

def test_probabilities():
    total=0
    for g in range(2,9):
        for L in range(1,g+1):
            for n in range(1,7):
                assert coverage_failure_fast(g,L,n)==coverage_failure(g,L,n)
                total+=1
    print("Coverage formula equals independent occupancy DP:",total)
    total=0
    # Direct ordered-tuple enumeration for small gap-pair moments.
    for g in range(3,7):
        for L in range(2,g+1):
            for k in range(1,L):
                for n in range(1,5):
                    a=b=0
                    for r in product(range(g),repeat=n):
                        h=gaps(g,r)
                        z=sum(x<=L and y<=L and x+y>=2*(L-k+1)
                              for i,x in enumerate(h) for y in h[i+1:])
                        a+=z
                        b+=bool(z)
                    assert long_gap_pair_bound(g,L,k,n)==Fraction(a,g**n)
                    assert Fraction(b,g**n)<=missing_interval_pair_bound(g,L,k,n)
                    total+=1
    print("Exact gap-pair moments and subinterval upper:",total)

def masks(s,L,allwords):
    g=len(s); reads=[(s+s[:L-1])[i:i+L] for i in range(g)]
    assert len(set(reads))==g
    fail=set(); max_shared=0
    for d in allwords:
        if d==s: continue
        sup=spectrum(d,L)
        mask=sum(1<<i for i,r in enumerate(reads) if r in sup)
        max_shared=max(max_shared,mask.bit_count())
        j=mask
        while j:
            if j in fail:
                # All its submasks have already been expanded.
                j=(j-1)&mask
                continue
            fail.add(j); j=(j-1)&mask
    return fail,max_shared

def test_structure():
    total=0; sharp=0; exact=0; genuine_extra=0
    for alpha,gmax in [("AC",8),("ACG",7),("ACGT",5)]:
        for g in range(2,gmax+1):
            allwords=list(necklaces(alpha,g))
            for s in allwords:
                k=shortest_unique_k(s)
                if k is None: continue
                for L in range(k+1,g+1):
                    fail,shared=masks(s,L,allwords)
                    if 2*k<L<g:
                        assert shared==g-L,(s,k,L,shared)
                        sharp+=1
                    for mask in range(1,1<<g):
                        h=gaps(g,[i for i in range(g) if mask>>i&1])
                        a=max(h)>L
                        b=any(x<=L and y<=L and x+y>=2*(L-k+1)
                              for i,x in enumerate(h) for y in h[i+1:])
                        f=mask in fail
                        assert not a or f,(s,k,L,mask,"uncovered")
                        assert not f or a or b,(s,k,L,mask,"gap theorem")
                        assert not f or max(h)>L-k,(s,k,L,mask,"short")
                        if f and not a: genuine_extra+=1
                        total+=1
                    if 2*(L-k)>g-2 or L==g:
                        assert all(max(gaps(g,[i for i in range(g) if mask>>i&1]))>L
                                   for mask in fail)
                        exact+=1
    print("Observed-subset structural tests:",total,
          "sharp exponent instances:",sharp,"exact coverage instances:",exact,
          "genuine covered failures:",genuine_extra)

def benchmark():
    r=Random(517)
    s="".join(r.choice("ACGT") for _ in range(10000))
    k=shortest_unique_k(s)
    print("Synthetic G=10000, unique k=",k)
    for n in [500,750,1000,1250,1500,2000]:
        b=long_read_bounds(s,150,n,k)
        print(n,float(b.lower),float(b.upper),float((b.upper-b.lower)/b.lower))

if __name__=="__main__":
    test_probabilities(); test_structure(); benchmark()
