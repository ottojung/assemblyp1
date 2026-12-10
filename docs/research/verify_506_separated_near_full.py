#!/usr/bin/env python3
"""Bounded exact placement, coverage and work-guard checks."""
from fractions import Fraction as F
from random import Random
from collections import Counter

def rot(w,s): return w[s:]+w[:s]
def hd(w,z): return sum(a!=b for a,b in zip(w,z))
def placement(read,j,h):
    return {(j+i)%h:a for i,a in enumerate(read)}
def score(anchor,read,j,h):
    x=placement(anchor,0,h); y=placement(read,j,h)
    common=x.keys()&y.keys()
    return F(sum(x[i]!=y[i] for i in common),len(common))
def canon(w): return min(rot(w,j) for j in range(len(w)))
def group(reads,h):
    anchor=reads[0]
    placed=[placement(r,min(range(h),key=lambda j:score(anchor,r,j,h)),h) for r in reads[1:]]
    return canon(tuple(max(range(4),key=lambda a:(sum(p.get(i)==a for p in placed),-a))
                       for i in range(h)))
assert F(5,6)*F(19,20)==F(19,24)
assert 2*(F(19,24)-F(1,2))**2==F(49,288)
assert 96*F(49,288)>=16
assert F(96,2**20)+F(1,2**13)<F(1,16)
rng=Random(506)
placements=0
coverage=0
guards=0
for L in range(2,45):
    H=[h for h in range(L,2*L) if 5*h<6*L]
    b=(L-1).bit_length()
    assert len(H)<=L
    for h in H:
        k=h-L
        bh=(h-1).bit_length()
        assert bh<=2*b
        w=tuple(rng.randrange(4) for _ in range(h))
        for a in (0,h//2,h-1):
            anchor=rot(w,a)[:L]
            aw=rot(w,a)
            for s in range(h):
                read=rot(w,s)[:L]
                true=(s-a)%h
                assert score(anchor,read,true,h)==0
                for j in range(h):
                    p=placement(read,j,h)
                    V=sum(i in p for i in range(L))
                    assert V>=h-2*k and 3*V>2*h
                    # Complete guessed word in the anchor frame has position i
                    # equal to w[s+i-j], hence shift by s-j.
                    shifted=rot(w,(s-j)%h)
                    full=hd(aw,shifted)
                    mismatches=score(anchor,read,j,h)*V
                    assert max(0,full-2*k)<=mismatches<=full
                    placements+=1
        for i in range(h):
            assert sum(i in placement((0,)*L,j,h) for j in range(h))==L
            coverage+=1
    for t in (3,4,7,16,63,4096):
        costs=[]
        for h in H:
            bh=(h-1).bit_length(); m=96*bh; g=(t+bh-1)//bh
            assert (m+1)*g<=97*(t+2*b)
            costs.append((m+1)*g*h*h)
            assert bh*g>=t
        assert sum(costs)<=388*L**3*(t+2*b)<=400*L**3*(t+2*b)
        assert t+2*b<=2*L*t
        guards+=1
# Seeded, noiseless near-full example with full coverage and unique offsets.
h=120;L=110
w=tuple(rng.randrange(4) for _ in range(h))
starts=list(range(h))
reads=[rot(w,s)[:L] for s in starts]
assert all(min(range(h),key=lambda j:score(reads[0],read,j,h))==s for s,read in zip(starts,reads))
assert group(reads,h)==canon(w)
print(f"exact placement inequalities {placements}; coverage identities {coverage}; guard instances {guards}; noiseless consensus passed")
