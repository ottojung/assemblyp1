#!/usr/bin/env python3
"""Bounded exact arithmetic and deterministic alignment smoke checks.
The analytical probability and RAM-cost claims are proved in the note,
not by these checks. Synthetic experiments are not statistical evidence
for uniform reconstruction.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import Counter
K=tuple(tuple(F(19,20) if a==y else F(1,60) for y in range(4)) for a in range(4))
lam=F(14,15)
p0=F(29,300)
for a,c in product(range(4),repeat=2):
    p=sum(K[a][y]*K[c][z] for y,z in product(range(4),repeat=2) if y!=z)
    assert p == p0 + (lam**2 if a!=c else 0)
assert 32*lam**4>=24
assert F(81,200)*32>=12
assert F(32,2**20)+F(1,2**9)<F(1,16)

def rot(x,s):return x[s:]+x[:s]
def hd(a,c):return sum(x!=y for x,y in zip(a,c))
def canon(x):return min(rot(x,s) for s in range(len(x)))
def minimum_distance(x):return min(hd(x,rot(x,s)) for s in range(1,len(x)))
def align(anchor,x):return min((hd(anchor,rot(x,s)),s) for s in range(len(x)))[1]
def group(reads):
    anchor=reads[0]
    aligned=[anchor]+[rot(x,align(anchor,x)) for x in reads[1:]]
    return canon(tuple(max(range(4),key=lambda a:(sum(x[i]==a for x in aligned),-a))
                       for i in range(len(anchor))))
def cancel(xs):
    c=None;k=0
    for x in xs:
        if k==0:c=x;k=1
        elif c==x:k+=1
        else:k-=1
    return c
arithmetic=0
for L in range(2,257):
    b=(L-1).bit_length();m=32*b
    assert b<=L and 2**b>=L and 2*L>=2**b
    assert F(32,L**22)+F(1,L**11)<=F(1,16*L*L)
    for t in (3,4,5,10,31,32,63,64,127,256,4096):
        g=(t+b-1)//b
        assert m*g<=32*(t+b) and b*g>=t
        assert m*g*L<=32*L*(t+b)
        arithmetic+=1
cancellation=0
for n in range(1,9):
    for xs in product(range(3),repeat=n):
        c,k=Counter(xs).most_common(1)[0]
        if 2*k>n:
            assert cancel(xs)==c
            cancellation+=1
rotations=0
for L in range(2,8):
    for x in product(range(2),repeat=L):
        if minimum_distance(x)==0:continue
        for a,s in product(range(L),repeat=2):
            z=rot(x,a);y=rot(x,s)
            assert align(z,y)==(a-s)%L
            assert rot(y,align(z,y))==z
            rotations+=1
# A sufficiently large seeded word meets the explicit separation premise.
rng=Random(506)
L=4096
x=tuple(rng.randrange(4) for _ in range(L))
D=minimum_distance(x)
assert D*D>=64*L*(L-1).bit_length()
# Only a small smoke group, not the theoretical confidence group size.
reads=[]
large_shifts=[]
for _ in range(5):
    s=rng.randrange(L);large_shifts.append(s)
    clean=rot(x,s)
    reads.append(tuple(a if rng.randrange(20) else rng.choice([b for b in range(4) if b!=a])
                       for a in clean))
assert all(align(reads[0],y)==(large_shifts[0]-s)%L for y,s in zip(reads,large_shifts))
# Stronger alignment check using the known synthetic latent shift:
rng=Random(507)
small=tuple(rng.randrange(4) for _ in range(128))
shifts=[rng.randrange(len(small)) for _ in range(12)]
noiseless=[rot(small,s) for s in shifts]
assert group(noiseless)==canon(small)
assert all(align(noiseless[0],y)==(shifts[0]-s)%len(small) for y,s in zip(noiseless,shifts))
print(f"arithmetic {arithmetic}; majority cases {cancellation}; exact rotation conventions {rotations}")
print(f"separated seeded L={L}, min rotation distance={D}; noiseless group convention passed")
