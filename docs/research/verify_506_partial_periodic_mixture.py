#!/usr/bin/env python3
"""Exact partial-cycle filter checks from raw moment oracles (#506)."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from verify_506_periodic_mixture import (
    raw_population,orbit_raw,primitive,rotations,mul,ONE,compressed_singleton,
)

def placed_expectation(p,L,Q,tuples,raw):
    # Evaluate F times a product of cyclic invariant coordinates.
    # Each factor is kept together until a common cut is chosen.
    total=F(0);wrap=0;terms=0
    for anchors in product(range(p),repeat=len(Q)+len(tuples)):
        pairs=[(a,(a+q)%p,q) for a,q in zip(anchors,Q)]
        pos=[(a+t)%p for a,ts in zip(anchors[len(Q):],tuples) for t in ts]
        cuts=[]
        for b in range(p):
            if any((x-b)%p>=L for x in pos):continue
            if any((x-b)%p+q>=L for x,y,q in pairs):continue
            cuts.append(b)
        assert cuts,(p,L,Q,tuples,anchors)
        b=cuts[0]
        wrap+=int(any(x+q>=p for x,y,q in pairs) or b!=0)
        pol={tuple(sorted((x-b)%p for x in pos)):1}
        for x,y,q in pairs:
            j=(x-b)%p;k=(y-b)%p
            assert k-j==q and k<L
            pol=mul(pol,{(j,j):1,(j,k):-2,(k,k):1})
        total+=sum(v*raw(t) for t,v in pol.items())
        terms+=1
    return total,terms,wrap

def expected(orbits,p,Q,ts):
    z=F(0)
    for s,a in orbits:
        if len(s)!=p:continue
        ff=prod(sum((s[i]-s[(i+q)%p])**2 for i in range(p)) for q in Q)
        H=prod(sum(prod(s[(i+t)%p] for t in tt) for i in range(p)) for tt in ts)
        assert ff>0
        z+=a*ff*H
    return z

def spectrum(orbits,L):
    from math import lcm
    G=lcm(*( (a/len(s)).denominator for s,a in orbits))
    c=Counter()
    for s,a in orbits:
        m=G*a/len(s)
        assert m.denominator==1
        for j in range(len(s)):
            w="".join("ACGT"[s[(j+i)%len(s)]-1] for i in range(L))
            c[w]+=int(m)
    return c

def check(orbits,L,p,Q,ts,valid):
    assert all(primitive(s) for s,a in orbits)
    assert sum(a for s,a in orbits)==1
    s=sum(len(w)==p for w,a in orbits)
    r=p-L;R=6*(2*s-1)
    assert (len(Q)+R)*r+sum(Q)<p
    if valid:assert compressed_singleton(spectrum(orbits,L))
    raw=raw_population(orbits)
    terms=wrap=0
    for t in ts:
        a,n,w=placed_expectation(p,L,Q,t,raw)
        assert a==expected(orbits,p,Q,t),(p,t,a,expected(orbits,p,Q,t))
        terms+=n;wrap+=w
    print("PARTIAL",p,L,Q,"orbits",s,"singleton",valid,"terms",terms,"wrapped cuts",wrap,"PASS",flush=True)

if __name__=="__main__":
    # Long cycle and a homopolymer sharing exactly one junction.
    check([((1,)*7+(2,3),F(9,11)),((1,),F(2,11))],8,9,(1,),
          [(),((0,),),((0,4),),((0,2,3,5,7,8),)],True)
    # Long cycle and a period-two component, again a singleton spectrum.
    check([((1,2)*4+(3,4),F(10,14)),((1,2),F(4,14))],9,10,(2,),
          [(),((0,3),),((0,2,4,5,7,9),)],True)
    rng=Random(506)
    p=23;L=22
    x=tuple(rng.randrange(1,5) for _ in range(p))
    y=tuple(rng.randrange(1,5) for _ in range(p))
    check([(x,F(1,3)),(y,F(1,3)),((1,2),F(1,3))],L,p,(2,),
          [(),((0,1,8),),((0,4),(0,13))],False)
