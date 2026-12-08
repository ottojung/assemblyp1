#!/usr/bin/env python3
"""Bounded checks for constructive six-moment cyclic recovery, #506."""
from cmath import exp, phase
from math import gcd, prod, sqrt
from itertools import product
from random import Random
from verify_506_full_length_phases import unit,root,rotation,oracle,deck,moment_dft

def recover6(h, invariant, tol=1e-7):
    def ph(t):
        assert len(t)<=6 and sum(t)%h==0
        return unit(invariant(tuple(a%h for a in t))) if t else 1
    mags=[]
    for a in range(h):
        q=invariant((a,(-a)%h))
        assert abs(q.imag)<tol*max(1,abs(q))
        mags.append(sqrt(max(0,q.real)) if abs(q)>tol else 0.)
    A={a for a,m in enumerate(mags) if m>tol}
    assert 0 in A
    orders=sorted({h//gcd(h,a) for a in A if a})
    reps={}; local={}
    for d in orders:
        e=h//d
        U=sorted(a for a in A if h//gcd(h,a)==d)
        assert U==[e*j for j in range(d) if gcd(j,d)==1]
        even=d%2==0
        step=e*(2 if even else 1)
        D=d//(2 if even else 1)
        R={0:()}
        if not even:
            for a in U:R[a]=(a,)
        for a,b in product(U,repeat=2):
            R.setdefault((a+b)%h,(a,b))
            if len(R)==D:break
        assert set(R)=={j*step for j in range(D)}
        W={0:1}
        if D>1:
            cs=[ph(R[j*step]+R[step]+tuple(-x for x in R[((j+1)%D)*step]))
                for j in range(D)]
            z=exp(1j*phase(prod(cs))/D)
            for j in range(D-1):
                W[(j+1)*step]=unit(W[j*step]*z/cs[j])
            assert abs(W[(D-1)*step]*z/cs[-1]-1)<tol
        if even:
            J=ph((e,e)+tuple(-x for x in R[(2*e)%h]))
            ze=exp(.5j*phase(J*W[(2*e)%h]))
            z0={a:unit(ph((a,-e)+tuple(-x for x in R[(a-e)%h]))*
                       ze*W[(a-e)%h]) for a in U}
        else:
            z0={a:W[a] for a in U}
        # All H_d representations for cross-order alignment.
        fullR=dict(R)
        for a in U:fullR[a]=(a,)
        for j in range(d):
            x=j*e
            if x not in fullR:fullR[x]=(e,)+R[(x-e)%h]
        assert all(len(t)<=3 and sum(t)%h==x for x,t in fullR.items())
        reps[d]=fullR
        local[d]={x:prod(z0[a] for a in t) for x,t in fullR.items()}
    correction={}
    for d in orders:
        cond=[]
        for e,s in correction.items():
            r=gcd(d,e)
            if r==1:continue
            x=h//r
            ratio=ph(reps[d][x]+tuple(-a for a in reps[e][x]))
            rphase=unit(ratio/local[d][x]*local[e][x])
            k=min(range(r),key=lambda j:abs(root(j,r)-rphase))
            assert abs(root(k,r)-rphase)<tol
            cond.append((r,(s+k)%r))
        correction[d]=next(s for s in range(d) if all(s%r==a for r,a in cond))
    z=[0j]*h
    z[0]=invariant((0,)).real
    for a in A-{0}:
        d=h//gcd(h,a);e=h//d
        z[a]=mags[a]*local[d][a]*root(correction[d]*(a//e),d)
    out=[sum(z[a]*root(-a*j,h) for a in range(h))/h for j in range(h)]
    assert all(abs(x.imag)<tol and abs(x.real-round(x.real))<tol for x in out)
    return tuple(round(x.real) for x in out),orders

if __name__=='__main__':
    rng=Random(506)
    total=missing=overlap=even=0
    for h in (2,3,4,5,6,7,8,9,10,11,12,15,16,18,20,21,24,27,30,36,42,48,60,84,90):
        signals=[tuple(rng.randrange(1,5) for _ in range(h)) for _ in range(30)]
        signals += [tuple(1+int(j%2==0)+int(j%3==0) for j in range(h)),
                    tuple(2 for _ in range(h))]
        if h%12==0:signals.append(tuple(1+int(j%4==0)+int(j%6==0) for j in range(h)))
        if h%30==0:signals.append(tuple(1+int(j%6==0)+int(j%10==0)+int(j%15==0) for j in range(h)))
        for s in signals:
            base=oracle(s)
            def I(t):
                assert len(t)<=6
                return base(t)
            out,orders=recover6(h,I)
            assert rotation(out,s),(h,s,out)
            total+=1
            missing+=sum(sum(gcd(j,d)==1 for j in range(d)) for d in orders)+1<h
            overlap+=any(gcd(a,b)>1 for i,a in enumerate(orders) for b in orders[:i])
            even+=any(d%2==0 for d in orders)
    print('SIX MOMENTS',total,'missing frequencies',missing,'overlap',overlap,'even orders',even,'PASS')
    total=0
    for L in range(2,51):
        for h in range(L,(6*L-1)//5+1):
            for _ in range(50):
                t=(0,)+tuple(rng.randrange(h) for _ in range(5))
                V=[j for j in range(h) if all((j+x)%h<L for x in t)]
                assert len(V)>=6*L-5*h>=1
                total+=1
    for m in range(1,15):
        h=6*m;L=5*m;t=tuple(j*m for j in range(6))
        assert not any(all((j+x)%h<L for x in t) for j in range(h))
    print('PLACEMENTS',total,'strict-boundary checks; equality counterexamples PASS')
