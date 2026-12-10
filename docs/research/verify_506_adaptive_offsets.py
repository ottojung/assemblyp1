#!/usr/bin/env python3
"""Exact finite conditional-law checks; not a proof or a RAM benchmark."""
from fractions import Fraction as F
from itertools import combinations, product

K=tuple(tuple(F(19,20) if x==y else F(1,60) for y in range(4))
        for x in range(4))
R=tuple(K[1][y]/K[0][y] for y in range(4))
Z=tuple(x-1 for x in R)
rho=min(R)
zmax=max(map(abs,Z))
v=sum(K[0][y]*Z[y]**2 for y in range(4))
C=v/rho*(zmax**4/rho**6+4*zmax**2/rho**4)
assert rho==F(1,57) and zmax==56

def dist(i,j,L):
    return min((i-j)%L,(j-i)%L)

def prod(xs):
    p=F(1)
    for x in xs: p*=x
    return p

prefixes=0
conditionals=0
for L in range(5,10):
    ds=range(1,(L-1)//2+1)
    # By translation fix the next unread coordinate at zero.
    for s in range(min(3,L//2-1)+1):
        for T in combinations(range(1,L),s):
            pairs=tuple(combinations(range(s),2))
            bd={d:tuple((i,j) for i,j in pairs if dist(T[i],T[j],L)==d) for d in ds}
            hd={d:tuple(i for i in range(s) if dist(0,T[i],L)==d) for d in ds}
            for ys in product(range(4),repeat=s):
                A=1+F(2,L)*sum(Z[y] for y in ys)
                assert A>=rho
                pstar=tuple(K[0][y]*(A+F(2,L)*Z[y])/A for y in range(4))
                assert sum(pstar)==1 and min(pstar)>0
                Fs={d:sum(Z[ys[i]]*Z[ys[j]] for i,j in bd[d]) for d in ds}
                Hs={d:sum(Z[ys[i]] for i in hd[d]) for d in ds}
                assert sum(h*h for h in Hs.values())<=2*s*zmax**2
                assert sum(f*f for f in Fs.values())<=zmax**4*F(s**3,2)
                ch=F(0)
                for d in ds:
                    B=A+F(Fs[d],L)
                    assert B>=rho**2
                    p=tuple(K[0][y]*(B+(2+Hs[d])*Z[y]/L)/B for y in range(4))
                    assert sum(p)==1
                    assert all(p[y]>=rho*K[0][y] for y in range(4))
                    # Independent enumeration of the latent shift posterior.
                    weights=[prod(K[int((x+i)%L in (0,d))][y] for i,y in zip(T,ys))
                             for x in range(L)]
                    direct=tuple(sum(weights[x]*K[int(x in (0,d))][y] for x in range(L))
                                 /sum(weights) for y in range(4))
                    assert p==direct
                    ch+=sum((a-b)**2/b for a,b in zip(pstar,p))
                    conditionals+=1
                assert ch<=C*s/L**2
                prefixes+=1
print(f"exact checks: {prefixes} local transcripts; {conditionals} posterior predictive laws")
print(f"C={C}; coefficient 1/(3C)={1/(3*C)}")
