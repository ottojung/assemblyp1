#!/usr/bin/env python3
"""Bounded exact checks of partial-read cyclic moments (#506)."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from verify_506_full_length_phases import channel, deck, inverse_stat

def placements(h,L,offsets):
    return [j for j in range(h) if all((j+t)%h<L for t in offsets)]

def conditional_mean(s,L,offsets,start):
    h=len(s);V=placements(h,L,offsets)
    return F(sum(prod(s[(start+(j+t)%h)%h] for t in offsets) for j in V),len(V))

def statistic(y,h,offsets,e):
    V=placements(h,len(y),offsets);g=Counter(t%h for t in offsets)
    return sum(prod(inverse_stat(y[(j+t)%h],k,e) for t,k in g.items()) for j in V)/len(V)

def checks():
    rng=Random(506)
    total=0
    for h in (18,19,36,53,72):
        k=h//18;L=h-k
        s=tuple(rng.randrange(1,5) for _ in range(h))
        for r in range(1,10):
            for _ in range(10):
                t=(0,)+tuple(rng.randrange(h) for _ in range(r-1))
                V=placements(h,L,t)
                assert len(V)>=h-r*k>=h/2
                m=F(deck(s,t),h)
                vals=[conditional_mean(s,L,t,start) for start in range(h)]
                assert sum(vals)/h==m
                assert all(abs(x-m)<=F(2*4**r*r*k,h) for x in vals)
                # Each translated summand intersects at most r^2 others.
                sets={j:{(j+x)%h for x in t} for j in V}
                assert all(sum(bool(a&b) for b in sets.values())<=r*r for a in sets.values())
                total+=1
    print('PARTIAL cyclic placements and conditional means',total,'PASS')
    # Exact channel sum on a small incomplete-read case, for which
    # every tested pattern fits (the near-full theorem's size condition
    # is stronger than necessary for these individual patterns).
    s=(1,2,4,3,2);h=len(s);L=4;e=F(1,4)
    Q={y:sum(prod(channel(y[i],s[(i+j)%h],e) for i in range(L)) for j in range(h))/h
       for y in product(range(1,5),repeat=L)}
    assert sum(Q.values())==1
    for t in [(0,), (0,4), (0,2,4), (0,0,1,4), (0,0,1,1,2,2,3,3,4)]:
        if not placements(h,L,t):continue
        mu=sum(p*statistic(y,h,t,e) for y,p in Q.items())
        assert mu==F(deck(s,t),h)
    print('EXACT incomplete noisy moment expectation PASS')
if __name__=='__main__':checks()
