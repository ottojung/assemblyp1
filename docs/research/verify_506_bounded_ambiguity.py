#!/usr/bin/env python3
"""Bounded checks of cyclic subgroup reconstruction, not a risk proof."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random
from collections import Counter
def rot(w,s):return w[s:]+w[:s]
def cols(w,C,q):
    d=len(w)//q
    return tuple(tuple(w[j+k*d] for k in range(q)) for j in C)
def reconstruct(w,q):
    L=len(w); d=L//q
    orbit=[rot(w,h*d) for h in range(q)]
    A=[]; a=(); K=set(range(q)); stored=[]
    for j in range(d):
        counts=Counter(cols(v,A+[j],q) for v in orbit)
        p=min(p for p in counts if p[:-1]==a)
        pj=p[-1]; stored.append(pj)
        stabilizer={k for k in K if rot(pj,k)==pj}
        if stabilizer!=K:
            A.append(j); a=p; K=stabilizer
        assert len(A)<=q-1
        assert all(rot(pj,k)==pj for pj in stored for k in K)
        assert any(cols(v,list(range(j+1)),q)==tuple(stored) for v in orbit)
    out=tuple(stored[j][k] for k in range(q) for j in range(d))
    assert out in orbit
    return out
cases=0
for L in range(2,11):
    for q in range(1,L+1):
        if L%q:continue
        for w in product(range(2),repeat=L):
            reconstruct(w,q);cases+=1
rng=Random(506)
for L in range(2,31):
    for q in range(1,L+1):
        if L%q:continue
        for _ in range(20):
            reconstruct(tuple(rng.randrange(4) for _ in range(L)),q);cases+=1
# Verify subgroup generation and near-min set from arbitrary bounded
# score errors, without assuming independent score noise.
align_cases=0
lam=F(14,15)
for L in range(2,30):
    for q in range(1,L+1):
        if L%q:continue
        d=L//q; a=5
        for _ in range(20):
            all_sets=[]; actual=[]
            for _ in range(4):
                t=rng.randrange(L)
                means=[lam**2*(rng.randrange(5*a) if (s-t)%d==0 else rng.randrange(5*a,9*a)) for s in range(L)]
                means[t]=0
                scores=[x+rng.randrange(-a,a+1) for x in means]
                u=min(range(L),key=scores.__getitem__)
                N=[v for v in range(L) if scores[v]<=scores[u]+2*a]
                assert t in N
                assert all((v-t)%d==0 for v in N)
                actual.append((t,u)); all_sets.extend((v-u)%L for v in N)
            dd=L
            for v in all_sets:dd=gcd(dd,v)
            assert L//dd<=q and dd%d==0
            assert all((t-u)%dd==0 for t,u in actual)
            align_cases+=1
# Exact invariant conditional expectation, enumerating all noisy
# vectors for small configurations, with repeated orbit patterns.
M=lambda a,b:F(59,56) if a==b else -F(1,56)
K=lambda a,b:F(19,20) if a==b else F(1,60)
def prod(xs):
    p=F(1)
    for x in xs:p*=x
    return p
expect_cases=0
for q in (1,2,3):
    L=q*2; d=L//q;C=[0]
    for w in product(range(2),repeat=L):
        for p in product(range(2),repeat=q):
            vals=[]
            for h in range(q):
                clean=cols(rot(w,h*d),C,q)[0]
                ev=sum(prod(K(a,b)*M(c,b) for a,b,c in zip(clean,y,p))
                       for y in product(range(4),repeat=q))
                vals.append(ev)
            assert sum(vals)/q==F(sum(cols(rot(w,h*d),C,q)[0]==p for h in range(q)),q)
            expect_cases+=1
# Exact powers for both union bounds, no floating point.
arithmetic=0
for Q in range(1,7):
    R=2**(Q*Q)
    logc=(128*Q*Q*4**(Q*Q)-1).bit_length()
    C=8*Q*Q*R*R*(Q+10+logc)
    A=16+C.bit_length()
    for b in range(1,24):
        assert 2*C*b*2**b*64*2**(3*b)<=2**(2*A*b)
        assert 2*Q*Q*4**(Q*Q)*2**(Q*b)*64*2**(3*b)<=2**((Q+10+logc)*b)
        arithmetic+=1
print(f"orbit reconstructions={cases}; subgroup alignment cases={align_cases}; exact channel expectations={expect_cases}; union-bound checks={arithmetic}")
