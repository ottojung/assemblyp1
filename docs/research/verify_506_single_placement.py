#!/usr/bin/env python3
"""Bounded exact checks for the single-placement moment oracle."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod
def valid_translation(h,L,offsets):
    k=h-L
    intervals=[]
    for u in set(offsets):
        if k==0: continue
        a=(L-u)%h
        if a+k<=h: intervals.append((a,a+k))
        else: intervals.extend(((a,h),(0,a+k-h)))
    p=0
    for a,b in sorted(intervals):
        if p<a:return p
        if a<=p<b:p=b
    return p if p<h else None
def W(e,y):return F(60*y**e-sum(a**e for a in range(1,5)),56)
def K(a,y):return F(19,20) if a==y else F(1,60)
for e,a in product(range(1,7),range(1,5)):
    assert sum(K(a,y)*W(e,y) for y in range(1,5))==a**e
    assert all(abs(W(e,y))<=8**e for y in range(1,5))
rng=Random(506)
cases=0
means=0
for h in range(2,65):
    for L in range(2,h+1):
        if 5*h>=6*L:continue
        for r in range(1,7):
            for _ in range(20):
                offsets=tuple(rng.randrange(h) for _ in range(r))
                j=valid_translation(h,L,offsets)
                brute=next(q for q in range(h) if all((q+u)%h<L for u in offsets))
                assert j==brute
                cases+=1
                if h<=10:
                    w=tuple(rng.randrange(1,5) for _ in range(h))
                    groups={u:offsets.count(u) for u in set(offsets)}
                    # Factorize independent noise coordinates by explicit exact
                    # channel enumeration at each grouped position.
                    expected=sum(prod(sum(K(w[(s+j+u)%h],y)*W(e,y)
                                           for y in range(1,5))
                                      for u,e in groups.items())
                                 for s in range(h))/h
                    truth=F(sum(prod(w[(s+u)%h] for u in offsets) for s in range(h)),h)
                    assert expected==truth
                    means+=1
# Exhaustive placement queries in small admissible lengths.
for h in range(2,7):
    for L in range(2,h+1):
        if 5*h>=6*L:continue
        for r in range(1,5):
            for offsets in product(range(h),repeat=r):
                j=valid_translation(h,L,offsets)
                assert j==next(q for q in range(h) if all((q+u)%h<L for u in offsets))
                cases+=1
# Two-defect singleton check by exhaustive binary circles of same length
# in near-full band (alphabet cannot introduce extra symbols).
def spec(w,L):
    return sorted(tuple(w[(s+i)%len(w)] for i in range(L)) for s in range(len(w)))
def can(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
singletons=0
for h in range(5,11):
    for L in range(2,h+1):
        if 5*h>=6*L:continue
        for d in range(1,(h-1)//2+1):
            w=tuple(int(i in (0,d)) for i in range(h))
            sp=spec(w,L)
            assert all(can(v)==can(w) for v in product((0,1),repeat=h) if spec(v,L)==sp)
            singletons+=1
guards=0
for h in range(2,128):
    b=(h-1).bit_length()
    for t in (3,4,16,32,64):
        assert 12*h**6*2**t<=2**(10*(t+b))
        guards+=1
print(f"placement cases={cases}; exact grouped moment expectations={means}; two-defect singleton cases={singletons}; confidence arithmetic={guards}")
