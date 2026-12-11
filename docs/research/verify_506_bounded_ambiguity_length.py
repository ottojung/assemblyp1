#!/usr/bin/env python3
"""Exact bounded checks of stable mass and denominator recovery.

This is bounded arithmetic evidence for the Q <= 6 length certificate, not a
risk proof and not a substitute for independent review of the analytical
argument.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import isqrt
lam=F(14,15)
rng=Random(506)
pairs=0
arithmetic=0

def ceil_sqrt(x):
    return isqrt(x-1)+1

def ceil_log2(x):
    return (x-1).bit_length()

def A_partial(Q):
    # Near-full A_Q from PR #536 (partial-rotation-ambiguity-506.md).
    r=Q.bit_length()
    R=6*2**r
    C=8*Q*Q*R*R*(r+10+ceil_log2(128*Q*r*4**r))
    return 32+ceil_log2(C+1)

for Q in range(1,7):
    assert 12*(Q+1)*lam**2-lam>8*Q+7
    C=2**28*(Q+1)**2
    assert F(2**17*(Q+1)**2,C)<=F(1,64)
    A=A_partial(Q)
    for L in range(2,180):
        b=(L-1).bit_length()
        e=F(1,256*L*L); eta=F(1,2**(32*b))
        assert eta<=e and eta<=F(1,L) and 4*L*eta<=F(1,64)
        a=ceil_sqrt(16*L*b)
        hlist=[h for h in range(L,2*L) if 5*h<6*L]
        vals=sorted((F(c,h),c,h) for c in range(1,Q+1) for h in hlist)
        assert all(v2-v1>F(1,4*L*L) for (v1,_,_),(v2,_,_) in zip(vals,vals[1:]))
        for h in hlist:
            assert eta<=F(1,h)
            bh=(h-1).bit_length()
            assert ceil_sqrt(A*h*bh)>=a
        for _ in range(10):
            true,c,h=rng.choice(vals)
            z=true+rng.choice((-8,0,8))*e
            out=min(vals,key=lambda x:abs(x[0]-z))
            assert out[1:]==(c,h)
            pairs+=1
        arithmetic+=1
# Q=7: distinct admissible lengths with same rational mass.
assert 5*7<6*6 and F(6,6)==F(7,7)
# Test pigeonhole on actual rational threshold bands, including boundaries,
# and all possible choice positions, using arbitrary synthetic conditional means.
stable=0
for Q in range(1,7):
    for _ in range(2000):
        centers=[8*j+4 for j in range(Q+1)]
        means=[1]+[rng.randrange(0,8*Q+8) for _ in range(rng.randrange(Q))]
        good=[T for T in centers if not any(T-3<=mu<=T+3 for mu in means)]
        assert good
        L=rng.randrange(2,200)
        h=L+rng.randrange((L-1)//5+1)
        assert 5*h<6*L
        e=F(1,256*L*L); eta=F(1,2**(32*(L-1).bit_length()))
        # Every endpoint pair with small gap and the two one-sided
        # constraints is close to the relevant c/h, even when not empty.
        c=rng.randrange(1,Q+1)
        p=F(c,h)
        for pl,ph in product((p-7*e,p-eta,p,p+eta,p+7*e),repeat=2):
            if pl<=ph and ph-pl<=6*e and ph>=p-eta and pl<=p+eta:
                assert abs(pl-p)<=7*e and abs(ph-p)<=7*e
                for z in (pl-e,pl,pl+e):
                    assert abs(z-p)<=8*e
                stable+=1
print(f"rational recovery={pairs}; guard/constants={arithmetic}; stable endpoint implications={stable}; Q=7 collision verified")
