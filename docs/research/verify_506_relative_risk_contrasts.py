#!/usr/bin/env python3
"""Bounded contrast algebra and relative-risk selector checks (#506).

Contrasts use exact rational arithmetic. The selector's risk calculation
is exact finite-support enumeration in its model, with floating arithmetic
for this toy regression; it is not a production Monte Carlo implementation.
"""
from fractions import Fraction as F
from math import comb, log2, ceil
from itertools import combinations

def contrast(e,H):
    p=e/3;lam=1-4*p;k=len(H);A=1-(4-k)*p;D=1-A
    if k<4 and lam<0:
        w=k*p
        coef=w*D**2+(1-w)*A**2
        z=-lam/(k*coef)
    else:z=F(0)
    U=F(1,k)-D*z;R=F(1,k)+A*z
    stats={a:[U+(int(y==a)-F(1,k))/lam if y in H else R
              for y in range(4)] for a in H}
    q=F(0)
    for x in range(4):
        cond=[1-e if y==x else p for y in range(4)]
        for a,zs in stats.items():
            mu=sum(v*t for v,t in zip(cond,zs))
            target=F(int(x==a)) if x in H else F(1,k)+lam*z
            assert mu==target,(e,H,x,a,mu,target)
        q=max(q,sum(sum(v*t*t for v,t in zip(cond,zs))
                    for zs in stats.values())/k)
    if k==4:
        formula=F(1,16)+3/(16*lam**2)
    elif lam>0:
        formula=F(1,k*k)+A*(k-1)/(k*k*lam**2)
    else:
        formula=F(1,k*k)+w*(k-1)/(k*k*lam**2)-lam**2/(k*k*coef)
    assert q==formula,(e,k,q,formula)
    return q

def grid():
    total=0
    for i in range(1,401):
        e=F(i,400)
        if e==F(3,4):continue
        for k in (2,3,4):
            for H in combinations(range(4),k):
                q=contrast(e,H);total+=1
                if e>=F(39,40): assert q<k
    assert [contrast(F(1),tuple(range(k))) for k in (2,3,4)]==[F(5,3),F(2),F(7,4)]
    lo,hi=F(9739,10000),F(974,1000)
    assert contrast(lo,(0,1))>2 and contrast(hi,(0,1))<2
    print("EXACT CONTRAST",total,"checks; epsilon=1 and crossing bracket PASS")

def law(p,m):return [comb(m,j)*p**j*(1-p)**(m-j) for j in range(m+1)]

def relative_mw(ps,m,delta):
    k=len(ps);T=ceil(128*ceil(log2(k+1))/delta)
    P=[law(p,m) for p in ps]
    weights=[1.]*k
    risk_sum=[0.]*k
    votes=[[0]*k for _ in range(m+1)]
    for _ in range(T):
        D=[max(range(k),key=lambda i:weights[i]*P[i][j]) for j in range(m+1)]
        risks=[sum(P[i][j] for j in range(m+1) if D[j]!=i) for i in range(k)]
        # Exact-risk oracle, a special case of the good relative-estimation event.
        for j,i in enumerate(D):votes[j][i]+=1
        for i,r in enumerate(risks):
            risk_sum[i]+=r;weights[i]*=1+r
        mx=max(weights);weights=[w/mx for w in weights]
    mean=[x/T for x in risk_sum]
    D=[max(range(k),key=lambda i:v[i]) for v in votes]
    risk=[sum(P[i][j] for j in range(m+1) if D[j]!=i) for i in range(k)]
    assert all(x<=2*y+1e-12 for x,y in zip(risk,mean))
    return max(mean)<=delta/16,mean,risk

def select():
    ps=[.15,.85,.85001,.98];m=80;delta=1/8
    lo=0;hi=len(ps);queries=0
    while lo<hi:
        mid=(lo+hi+1)//2
        cert,mean,risk=relative_mw(ps[:mid],m,delta)
        print('PREFIX',mid,'certified',cert,'mixture max',max(mean),'plurality max',max(risk))
        if cert:lo=mid
        else:hi=mid-1
        queries+=1
    assert lo==2 and queries<=ceil(log2(len(ps)+1))
    print('RELATIVE RISK / PLURALITY exact-risk toy PASS')
if __name__=='__main__':grid();select()
