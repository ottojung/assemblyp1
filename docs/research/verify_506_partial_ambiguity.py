#!/usr/bin/env python3
"""Bounded exact checks for the near-full partial-ambiguity note; not a risk proof."""
from itertools import product
from fractions import Fraction as F
from random import Random
from collections import Counter
def rot(w,s):return w[s:]+w[:s]
def pattern(w,P):return tuple(w[x] for x in P)
def reconstruct(w,q):
    h=len(w); d=h//q; orbit=[rot(w,j*d) for j in range(q)]
    A=[]; a=(); c=q; stored=[]
    for x in range(h):
        counts=Counter(pattern(v,A+[x])[-1] for v in orbit if pattern(v,A)==a)
        assert sum(counts.values())==c
        z=min(counts,key=lambda z:(counts[z],z))
        stored.append(z)
        if counts[z]!=c:
            assert 2*counts[z]<=c
            A.append(x);a+=(z,);c=counts[z]
        assert len(A)<=q.bit_length()-1
        remaining=[v for v in orbit if pattern(v,A)==a]
        assert len(remaining)==c and all(v[:x+1]==tuple(stored) for v in remaining)
    assert tuple(stored) in orbit
cases=0
for h in range(2,10):
    for q in range(1,h+1):
        if h%q:continue
        for w in product(range(2),repeat=h):
            reconstruct(w,q);cases+=1
rng=Random(506)
for h in range(2,41):
    for q in range(1,h+1):
        if h%q or q>31:continue
        for _ in range(10):
            reconstruct(tuple(rng.randrange(4) for _ in range(h)),q);cases+=1
def covering(h,L,P):
    return [a for a in range(h) if all((x-a)%h<L for x in P)]
def interval_coverage(h,L,P):
    k=h-L; intervals=[]
    for x in P:
        if not k:continue
        start=(x-(h-1))%h
        if start+k<=h: intervals.append((start,start+k))
        else:intervals.extend(((start,h),(0,start+k-h)))
    last=0; total=0
    for a,b in sorted(intervals):
        if b>last:
            total+=b-max(a,last);last=b
    return h-total
coverage=0
for h in range(2,65):
    for L in range(2,h+1):
        if 5*h>=6*L:continue
        for r in range(1,min(5,h)+1):
            for _ in range(20):
                P=tuple(rng.sample(range(h),r))
                good=covering(h,L,P)
                assert len(good)==interval_coverage(h,L,P)
                assert len(good)>=h-r*(h-L) and 6*len(good)>h
                assert len(covering(h,L,tuple((x+1)%h for x in P)))==len(good)
                coverage+=1
M=lambda a,b:F(59,56) if a==b else -F(1,56)
K=lambda a,b:F(19,20) if a==b else F(1,60)
def prod(xs):
    p=F(1)
    for x in xs:p*=x
    return p
expect=0
for h,L in ((2,2),(3,3),(7,6),(8,7),(9,8)):
    for q in range(1,h+1):
        if h%q:continue
        d=h//q
        for r in range(1,min(3,h)+1):
            for _ in range(10):
                w=tuple(rng.randrange(4) for _ in range(h))
                P=tuple(rng.sample(range(h),r)); c=tuple(rng.randrange(4) for _ in P)
                p=F(len(covering(h,L,P)),h)
                e=F(0)
                for a in range(h):
                    for u in range(0,h,d):
                        shifted=tuple((x+u)%h for x in P)
                        if a not in covering(h,L,shifted):continue
                        e+=sum(prod(K(w[x],y)*M(z,y) for x,z,y in zip(shifted,c,ys))
                               for ys in product(range(4),repeat=r))/(h*q*p)
                truth=F(sum(pattern(rot(w,u),P)==c for u in range(0,h,d)),q)
                assert e==truth
                # Direct invariant check for a concrete observed vector/mask.
                a=rng.randrange(h); observed={(a+i)%h:rng.randrange(4) for i in range(L)}
                def stat(obs):
                    return sum(prod(M(z,obs[(x+u)%h]) for x,z in zip(P,c))
                               for u in range(0,h,d)
                               if all((x+u)%h in obs for x in P))/(q*p)
                assert stat(observed)==stat({(x+d)%h:y for x,y in observed.items()})
                expect+=1
arithmetic=0
for Q in range(1,32):
    r=Q.bit_length();R=6*2**r
    logc=(128*Q*r*4**r-1).bit_length()
    C=8*Q*Q*R*R*(r+10+logc); A=32+C.bit_length()
    for b in range(1,30):
        # use floor exponent for rational 4Ab/3 (slightly stronger check)
        assert 2*C*b*2**b*64*2**(3*b)<=2**(4*A*b//3)
        assert 2*Q*r*4**r*2**(r*b)*64*2**(3*b)<=2**((r+10+logc)*b)
        arithmetic+=1
print(f"greedy orbit recovery={cases}; coverage checks={coverage}; exact masked expectation/invariance={expect}; union constants={arithmetic}")
