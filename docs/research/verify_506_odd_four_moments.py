#!/usr/bin/env python3
"""Bounded odd-length four-moment phase reconstruction checks."""
from math import gcd,prod,sqrt
from cmath import exp,phase
from random import Random
from itertools import product
from verify_506_full_length_phases import oracle,unit,root,rotation

def recover(h,I,tol=1e-7):
    def ph(t):
        assert len(t)<=4 and sum(t)%h==0,t
        return unit(I(tuple(a%h for a in t))) if t else 1
    mags=[]
    for a in range(h):
        q=I((a,(-a)%h))
        assert abs(q.imag)<tol*max(1,abs(q))
        mags.append(sqrt(max(0,q.real)) if abs(q)>tol else 0.)
    A={a for a,m in enumerate(mags) if m>tol}
    assert 0 in A
    orders=sorted({h//gcd(h,a) for a in A if a})
    local={};reps={}
    for d in orders:
        assert d%2
        e=h//d;U=[a for a in range(d) if gcd(a,d)==1]
        assert all(a*e in A for a in U)
        Uset=set(U)
        m=3 if d%3==0 else 1;D=d//m
        pairs={}
        for x in range(0,d,m):
            b=next(b for b in U if (b+x)%d in Uset)
            pairs[x]=((b+x)%d,b)
        def E(x,b):
            x%=d
            a0,b0=pairs[x]
            return ph(tuple(e*u for u in (a0,-b0,-(b+x),b)))
        def cocycle(x,y):
            u=next(u for u in U if (u+x)%d in Uset and (u+x+y)%d in Uset)
            return unit(E(x,u)*E(y,u+x)/E(x+y,u))
        W={0:1}
        if D>1:
            cs=[cocycle(j*m,m) for j in range(D)]
            wm=exp(1j*phase(prod(cs))/D)
            for j in range(D-1):
                W[(j+1)*m]=unit(W[j*m]*wm/cs[j])
            assert abs(W[(D-1)*m]*wm/cs[-1]-1)<tol
        R={a:unit(W[(a-1)%d]/E(a-1,1)) for a in U if (a-1)%m==0}
        J=ph((e,e,-2*e))
        if m==1:
            z1=unit(J*R[-1%d]/R[-2%d])
        else:
            z1=exp(1j*phase(J/R[-2%d])/3)
        z={a:unit(z1*r) for a,r in R.items()}
        for a in U:
            if a not in z:z[a]=1/z[(-a)%d]
        assert all(abs(z[a]*z[(-a)%d]-1)<tol for a in U)
        rr={0:()}
        for a in U:rr[a]=(a,)
        for a,b in product(U,repeat=2):rr.setdefault((a+b)%d,(a,b))
        assert len(rr)==d
        reps[d]={j*e:tuple(a*e for a in t) for j,t in rr.items()}
        local[d]={j*e:prod(z[a] for a in t) for j,t in rr.items()}
    corrections={}
    for d in orders:
        cond=[]
        for e,s in corrections.items():
            r=gcd(d,e)
            if r==1:continue
            x=h//r
            ratio=ph(reps[d][x]+tuple(-a for a in reps[e][x]))
            p=unit(ratio/local[d][x]*local[e][x])
            k=min(range(r),key=lambda j:abs(root(j,r)-p))
            assert abs(root(k,r)-p)<tol
            cond.append((r,(s+k)%r))
        corrections[d]=next(s for s in range(d) if all(s%r==a for r,a in cond))
    z=[0j]*h;z[0]=I((0,)).real
    for a in A-{0}:
        d=h//gcd(h,a);e=h//d
        z[a]=mags[a]*local[d][a]*root(corrections[d]*(a//e),d)
    out=[sum(z[a]*root(-a*j,h) for a in range(h))/h for j in range(h)]
    assert all(abs(x.imag)<tol and abs(x.real-round(x.real))<tol for x in out)
    return tuple(round(x.real) for x in out),orders

if __name__=='__main__':
    rng=Random(506)
    total=missing=overlap=three=0
    for h in (3,5,7,9,11,15,21,25,27,33,35,45,49,63,75,81,105,135):
        sig=[tuple(rng.randrange(1,5) for _ in range(h)) for _ in range(20)]
        sig += [tuple(1+int(j%3==0)+int(j%5==0) for j in range(h)),
                tuple(2 for _ in range(h))]
        if h%45==0:sig.append(tuple(1+int(j%9==0)+int(j%15==0) for j in range(h)))
        for s in sig:
            out,orders=recover(h,oracle(s))
            assert rotation(out,s),(h,s,out)
            total+=1
            missing+=sum(sum(gcd(j,d)==1 for j in range(d)) for d in orders)+1<h
            overlap+=any(gcd(a,b)>1 for i,a in enumerate(orders) for b in orders[:i])
            three+=any(d%3==0 for d in orders)
    print('FOUR MOMENTS',total,'missing frequencies',missing,'overlap',overlap,'3-divisible order',three,'PASS')
