#!/usr/bin/env python3
"""Exact bounded checks for the genuine-reference adaptive probe bound."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
K=tuple(tuple(F(19,20) if x==y else F(1,60) for y in range(4)) for x in range(4))
R=tuple(K[1][y]/K[0][y] for y in range(4))
Z=tuple(x-1 for x in R)
rho=min(R)
zmax=max(map(abs,Z))
v=sum(K[0][y]*Z[y]**2 for y in range(4))
U=2+2*zmax
C=v/rho*(4*U**2*zmax**4/rho**8+16*zmax**2/rho**4)

def dist(i,j,L): return min((i-j)%L,(j-i)%L)
def prod(xs):
    p=F(1)
    for x in xs: p*=x
    return p
def predictive(T,ys,defects):
    w=[prod(K[int(i in p)][y] for i,y in zip(T,ys)) for p in defects]
    return tuple(sum(weight*K[int(0 in p)][y] for p,weight in zip(defects,w))/sum(w)
                 for y in range(4))

rng=Random(506)
count=0
conds=0
for L in range(5,10):
    ds=range(1,(L-1)//2+1)
    allpairs=list(combinations(range(L),2))
    truth={d: [frozenset((x,(x+d)%L)) for x in range(L)] for d in ds}
    cases=[]
    for s in range(min(2,L-1)+1):
        for T in combinations(range(1,L),s):
            cases.extend((T,ys) for ys in product(range(4),repeat=s))
    # Include every size, particularly > L/2 and the last unread symbol.
    for s in range(3,L):
        for _ in range(20):
            T=tuple(sorted(rng.sample(range(1,L),s)))
            ys=tuple(rng.randrange(4) for _ in T)
            cases.append((T,ys))
        cases.extend((tuple(range(1,s+1)),tuple([y]*s)) for y in range(4))
    for T,ys in cases:
        s=len(T); zz=[Z[y] for y in ys]
        A=1+F(2,L)*sum(zz)
        pairs=list(combinations(range(s),2))
        Fs=F(2,L-1)*sum(zz[i]*zz[j] for i,j in pairs)
        Hs=F(2,L-1)*sum(zz)
        Bs=A+Fs/L
        assert Bs>=rho**2
        pstar=tuple(K[0][y]*(Bs+F(1,L)*(2+Hs)*Z[y])/Bs for y in range(4))
        assert pstar==predictive(T,ys,allpairs)
        fd={d:sum((zz[i]*zz[j] for i,j in pairs if dist(T[i],T[j],L)==d),F(0)) for d in ds}
        hd={d:sum((zz[i] for i in range(s) if dist(0,T[i],L)==d),F(0)) for d in ds}
        assert sum((h-Hs)**2 for h in hd.values())<=8*s*zmax**2
        assert sum((f-Fs)**2 for f in fd.values())<=2*s**3*zmax**4
        chi=F(0)
        for d in ds:
            B=A+fd[d]/L
            assert B>=rho**2
            p=tuple(K[0][y]*(B+F(1,L)*(2+hd[d])*Z[y])/B for y in range(4))
            assert p==predictive(T,ys,truth[d])
            assert all(p[y]>=rho*K[0][y] for y in range(4))
            chi+=sum((a-b)**2/b for a,b in zip(pstar,p))
            conds+=1
        assert chi<=C*s/L**2
        count+=1
print(f"exact full-access checks: {count} local transcripts; {conds} true posterior-predictive laws")
print(f"C_full={C}")
