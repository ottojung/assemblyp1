#!/usr/bin/env python3
"""Finite exact checks of split-sample certification algebra, not risk proof."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from random import Random
K=lambda a,b:F(19,20) if a==b else F(1,60)
M=lambda a,b:F(59,56) if a==b else -F(1,56)
V=F(3307,3136); U=F(59,3136); alpha=F(59,56)
assert V-alpha==F(3,3136)
for a,b in product(range(4),repeat=2):
    assert sum(K(a,y)*M(b,y) for y in range(4))==int(a==b)
    assert sum(K(a,y)*M(b,y)**2 for y in range(4))==(V if a==b else U)
def prod(xs):
    p=F(1)
    for x in xs:p*=x
    return p
checks=0
rng=Random(506)
for L in (2,3):
    words=list(product(range(4),repeat=L))
    for G in range(L,L+5):
        w=tuple(rng.randrange(4) for _ in range(G))
        cs=Counter(tuple(w[(j+i)%G] for i in range(L)) for j in range(G))
        if min(cs.values())!=1:continue
        q={y:sum(F(k,G)*prod(K(a,b) for a,b in zip(x,y)) for x,k in cs.items()) for y in words}
        ph={x:sum(q[y]*prod(M(a,b) for a,b in zip(x,y)) for y in words) for x in words}
        assert all(ph[x]==F(cs[x],G) for x in words)
        for x in words:
            s2=sum(q[y]*prod(M(a,b)**2 for a,b in zip(x,y)) for y in words)
            assert s2<=U*V**(L-1)+ph[x]*V**L and s2<=V**L
            checks+=1
        u=F(1,8*G)
        for _ in range(25):
            pert={x:p+u*rng.choice((-1,0,1)) for x,p in ph.items()}
            E=[x for x in words if pert[x]>2*u]
            assert set(E)==set(cs)
            x0=min(E,key=pert.__getitem__)
            assert cs[x0]==1
            m=pert[x0];W=U*V**(L-1)+min(1,max(0,m+u))*V**L
            WG=U*V**(L-1)+V**L/G
            assert WG<=W<=F(5,4)*WG
            for a2 in (-F(1,10*G*G),F(0),F(1,10*G*G)):
                z=ph[x0]+a2
                h=round(1/z)
                assert h==G
                assert all(round(h*pert[x])==cs[x] for x in E)
                checks+=1
for s,v in product((F(0),F(1,100),F(1,2),F(3),F(10)),repeat=2):
    z=2*s+4*v
    assert z*z>=2*s*s+F(4,3)*v*z
print(f"exact channel, tensor, support, selected-count-one, reciprocal and rounding checks: {checks}; Bernstein algebra passed")
