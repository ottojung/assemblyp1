#!/usr/bin/env python3
"""Bounded exact checks of the restricted two-defect oracle identities.
Not a proof of the all-length lower bound, and not a RAM benchmark.
"""
from fractions import Fraction as F
from itertools import combinations, product

K = tuple(tuple(F(19, 20) if x == y else F(1, 60)
                for y in range(4)) for x in range(4))
R = tuple(K[1][y]/K[0][y] for y in range(4))
Z = tuple(x-1 for x in R)
rho = min(R)
v = sum(K[0][y]*Z[y]**2 for y in range(4))
assert rho == F(1,57)
assert v == F(14,15)**2 * F(1160,19)
assert sum(K[0][y]*Z[y] for y in range(4)) == 0

def distance(i, j, L):
    return min((i-j)%L, (j-i)%L)

def pr(A, ys):
    x=F(1)
    for a,y in zip(A,ys):
        x *= K[a][y]
    return x

laws=0
moments=0
for L in range(5,10):
    D=range(1,(L-1)//2+1)
    for r in range(0,min(4,L//2)+1):
        # All sets containing 0 suffice by cyclic invariance; empty allowed.
        subsets=[()] if r==0 else [(0,*s) for s in combinations(range(1,L),r-1)]
        for T in subsets:
            pairs=list(combinations(range(r),2))
            buckets={d:[(i,j) for i,j in pairs if distance(T[i],T[j],L)==d] for d in D}
            assert sum(map(len,buckets.values())) <= len(pairs)
            chi={d:F(0) for d in D}
            totals={d:F(0) for d in D}
            norm={d:F(0) for d in D}
            base_total=F(0)
            for ys in product(range(4),repeat=r):
                pa=pr([0]*r,ys)
                pstar=pa*(1+F(2,L)*sum(Z[y] for y in ys))
                assert pstar>=0
                base_total += pstar
                for d in D:
                    q=sum(pr([int((a+x)%L in (0,d)) for a in T],ys)
                          for x in range(L))/L
                    zsum=sum(Z[ys[i]]*Z[ys[j]] for i,j in buckets[d])
                    assert q==pstar+pa*zsum/L
                    assert q>=rho**2*pa
                    chi[d]+=(pstar-q)**2/q
                    norm[d]+=pa*zsum*zsum
                    totals[d]+=q
            assert base_total==1 and all(x==1 for x in totals.values())
            for d in D:
                assert norm[d]==len(buckets[d])*v**2
                assert chi[d]<=v**2*len(buckets[d])/(rho**2*L**2)
                laws+=1
            assert sum(chi.values())<=v**2*len(pairs)/(rho**2*L**2)

            # Unequal g_i(A),g_i(C) including signs and zero. Expansion
            # check, and common answer for every unrepresented distance.
            aa=[i-2 for i in range(r)]
            bb=[i+1 for i in range(r)]
            def prod(xs):
                ans=1
                for x in xs: ans*=x
                return ans
            generic=L*prod(aa)+2*sum(bb[i]*prod(aa[k] for k in range(r) if k!=i)
                                       for i in range(r))
            for d in D:
                observed=sum(prod(aa[i]+bb[i]*int((x+T[i])%L in (0,d))
                                  for i in range(r)) for x in range(L))
                predicted=generic+sum(bb[i]*bb[j]*prod(aa[k] for k in range(r) if k not in (i,j))
                                      for i,j in buckets[d])
                assert observed==predicted
                if not buckets[d]: assert observed==generic
                moments+=1
print(f"exact bounded checks: {laws} marginal/chi-square identities; {moments} moment identities")
print(f"rho={rho}, v={v}, pair-budget coefficient={F(9,32)*rho**2/v**2}")
