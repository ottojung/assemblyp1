#!/usr/bin/env python3
"""Exact tests for the second competitive noise interval and exclusion endpoint."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
import verify_506_variance_guided_peeling as vp

def high_contrasts(active,e):
    H=sorted(active);k=len(H);p=e/3;lam=1-4*p
    if k==4:return {a:tuple(F(1,4)+(int(y==a)-F(1,4))/lam for y in vp.ALPH) for a in H}
    z=F(1,2) if k==2 else F(1)
    A=1-(4-k)*p;D=(4-k)*p
    U=F(1,k)-D*z;R=F(1,k)+A*z
    return {a:tuple(U+(int(y==a)-F(1,k))/lam if y in H else R for y in vp.ALPH) for a in H}

def check_contrasts():
    maxq=[F(0)]*5
    for i in range(975,1001):
        e=F(i,1000);p=e/3;lam=1-4*p
        for k in (2,3,4):
            for H in combinations(vp.ALPH,k):
                zs=high_contrasts(H,e)
                for a,Z in zs.items():
                    m,s=vp.moments(Z,e)
                    assert all(m[x]==int(x==a) for x in H)
                    if k<4:
                        t=F(1,k)+lam*(F(1,2) if k==2 else 1)
                        assert all(m[x]==t for x in vp.ALPH if x not in H)
                q=max(sum(vp.moments(Z,e)[1][x] for Z in zs.values())/k for x in vp.ALPH)
                assert q<k
                maxq[k]=max(maxq[k],q)
    print("EXACT HIGH NOISE CONDITIONAL MOMENTS",[(k,float(maxq[k])) for k in (2,3,4)],"PASS")
    rng=Random(506);stats=Counter();cases=0
    vp.contrasts=high_contrasts
    for e,alpha in [(F(39,40),F(999,1000)),(F(99,100),F(9,10)),(F(1),F(4,5))]:
        for _ in range(30):
            h=rng.randrange(2,15);l=rng.randrange(2,h+1)
            truth=vp.spec("".join(rng.choices(vp.ALPH,k=h)),l)
            assert vp.recover(h,l,e,alpha,vp.population_mean(truth,e),stats)==truth
            cases+=1
        for _ in range(30):
            h=rng.randrange(2,15);l=rng.randrange(2,min(h,8)+1)
            truth=dict(Counter("".join(rng.choices(vp.ALPH,k=l)) for _ in range(h)))
            assert vp.recover(h,l,e,alpha,vp.population_mean(truth,e),stats)==truth
            cases+=1
    print("EXACT HIGH NOISE RECOVERY",cases,dict(stats),"PASS")
    for s,l in [("AAAC",2),("ACGTAC",3),("AACAAG",4)]:
        truth=vp.spec(s,l)
        e=F(39,40);alpha=F(999,1000)
        q=vp.explicit_law(truth,e)
        assert vp.recover(len(s),l,e,alpha,lambda terms:sum(p*vp.prod(z[vp.ALPH.index(y[i])] for i,z in terms) for y,p in q.items()),stats)==truth
    print("EXPLICIT HIGH NOISE TENSOR LAW",3,"PASS")

def q(y,g,defect):
    L=len(y);a=y.count("A")
    if a>1:return F(0)
    if a==1:return F(1,g*3**L)
    return F(g-y.count(defect),g*3**L)

def check_endpoint():
    for L in range(2,8):
        for g in (L,L+1,2*L):
            ys=["".join(y) for y in product(vp.ALPH,repeat=L)]
            truth=vp.spec("A"*(g-1)+"C",L)
            q0=vp.explicit_law(truth,F(1))
            assert all(q(y,g,"C")==p for y,p in q0.items())
            assert sum(q0.values())==1
            h=g+1
            chi=sum((p-q(y,h,"C"))**2/q(y,h,"C") for y,p in q0.items() if q(y,h,"C")>0)
            expected=F(L,3*g*g*h)+sum(F(comb(L,x)*2**(L-x),3**L)*x*x/F(g*g*h*h)*(1/F(1-F(x,h))) for x in range(L+1))
            assert chi==expected
            assert sum(p for y,p in q0.items() if y.count("A")==1)==F(L,3*g)
            if g==L:
                assert all(q(y,g,"C")==q(y,g,"G") for y in ys if y.count("A")==1)
    print("EXACT EXCLUSION LAWS AND CHI-SQUARE",18,"PASS")
if __name__=="__main__":
    check_contrasts()
    check_endpoint()
