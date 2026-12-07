#!/usr/bin/env python3
"""Finite phase-CRT and full-length moment checks, not a precision-certified implementation.

The phase solver receives only zero-sum Fourier products (the DFT of cyclic
moment counts) via an oracle. Tests use complex doubles for bounded sizes;
the proof specifies polynomial bit precision for arbitrary sizes.
"""
from itertools import product
from math import gcd, lcm, pi, prod, sqrt
from cmath import exp, phase
from collections import Counter
from fractions import Fraction as F
from random import Random

def unit(z):
    assert abs(z)>1e-8, z
    return z/abs(z)

def root(j,d):
    return exp(2j*pi*j/d)

def recover(L, invariant, tol=1e-7):
    mags=[]
    for a in range(L):
        q=invariant((a,(-a)%L))
        assert abs(q.imag)<tol*max(1,abs(q))
        mags.append(sqrt(max(0,q.real)) if abs(q)>tol else 0.)
    A={a for a,m in enumerate(mags) if m>tol}
    assert 0 in A
    orders=sorted({L//gcd(L,a) for a in A if a})
    reps={}; local={}
    def ph(tup):
        return unit(invariant(tuple(a%L for a in tup))) if tup else 1
    for d in orders:
        e=L//d
        U=sorted(a for a in A if L//gcd(L,a)==d)
        assert U==[e*j for j in range(d) if gcd(j,d)==1]
        R={0:()}
        for a in U:R[a]=(a,)
        for r in (2,3):
            for tup in product(U,repeat=r):
                R.setdefault(sum(tup)%L,tup)
                if len(R)==d: break
            if len(R)==d:break
        assert len(R)==d
        reps[d]=R
        cs=[]
        for j in range(d):
            a=j*e;b=((j+1)%d)*e
            cs.append(ph(R[a]+R[e]+tuple(-x for x in R[b])))
        wd=exp(1j*phase(prod(cs))/d)
        W={0:1}
        for j in range(d-1):
            W[(j+1)*e]=unit(W[j*e]*wd/cs[j])
        assert abs(W[(d-1)*e]*wd/cs[-1]-1)<tol
        local[d]=W
    corrections={}
    for d in orders:
        cond=[]
        for e,s in corrections.items():
            r=gcd(d,e)
            if r==1:continue
            x=L//r
            true_ratio=ph(reps[d][x]+tuple(-a for a in reps[e][x]))
            correction=unit(true_ratio/local[d][x]*local[e][x])
            k=min(range(r),key=lambda j:abs(root(j,r)-correction))
            assert abs(root(k,r)-correction)<tol
            cond.append((r,(s+k)%r))
        # Enumeration here is polynomial because d<=L; equivalent CRT.
        corrections[d]=next(s for s in range(d) if all(s%r==a for r,a in cond))
    z=[0j]*L
    z[0]=invariant((0,)).real
    for d in orders:
        e=L//d
        for a in A:
            if a and L//gcd(L,a)==d:
                z[a]=mags[a]*local[d][a]*root(corrections[d]*(a//e),d)
    out=[sum(z[a]*root(-a*j,L) for a in range(L))/L for j in range(L)]
    assert all(abs(x.imag)<tol and abs(x.real-round(x.real))<tol for x in out),out
    return tuple(round(x.real) for x in out),orders

def rotation(s,t):
    return any(s==t[i:]+t[:i] for i in range(len(t)))

def oracle(s):
    L=len(s)
    fourier=[sum(x*root(a*j,L) for j,x in enumerate(s)) for a in range(L)]
    def I(tup):
        assert sum(tup)%L==0 and len(tup)<=9
        return prod(fourier[a%L] for a in tup)
    return I

def deck(s,offsets):
    L=len(s)
    return sum(prod(s[(j+t)%L] for t in offsets) for j in range(L))

def moment_dft(s,freqs):
    L=len(s)
    assert sum(freqs)%L==0
    return sum(deck(s,(0,)+ts)*root(sum(a*t for a,t in zip(freqs[1:],ts)),L)
               for ts in product(range(L),repeat=len(freqs)-1))

def inverse_stat(y,k,e):
    vals=(1,2,3,4)
    lam=1-4*e/3
    return sum(F(a**k)*(int(y==a)-e/3)/lam for a in vals)

def moment_stat(y,offsets,e):
    L=len(y)
    grouped=Counter(t%L for t in offsets)
    return sum(prod(inverse_stat(y[(j+t)%L],k,e) for t,k in grouped.items())
               for j in range(L))/L

def channel(y,x,e):
    return 1-e if x==y else e/3

def exact_moment_checks():
    e=F(1,4);s=(1,2,4)
    L=len(s)
    Q={y:sum(prod(channel(y[i],s[(i+j)%L],e) for i in range(L)) for j in range(L))/L
       for y in product(range(1,5),repeat=L)}
    assert sum(Q.values())==1
    for r in range(1,10):
        offsets=(0,)*max(0,r-2)+tuple(range(min(r,2)))
        assert len(offsets)==r
        mu=sum(p*moment_stat(y,offsets,e) for y,p in Q.items())
        assert mu==F(deck(s,offsets),L),(r,mu,deck(s,offsets))
    print('EXACT inverse cyclic moments through degree 9 PASS')

def lower_checks():
    e=F(1,4)
    for L in (5,6,7):
        p0={y:prod(channel(x,1,e) for x in y) for y in product(range(1,5),repeat=L)}
        v=sum((channel(x,2,e)-channel(x,1,e))**2/channel(x,1,e) for x in range(1,5))
        a,b=1,2
        variance=F(0)
        for y,prob in p0.items():
            z=[channel(x,2,e)/channel(x,1,e)-1 for x in y]
            da=sum(z[i]*z[(i+a)%L] for i in range(L))/L
            db=sum(z[i]*z[(i+b)%L] for i in range(L))/L
            variance+=prob*(da-db)**2
        assert variance==2*v*v/L,(L,variance)
        print('EXACT two-defect orthogonality',L,'PASS')

if __name__=='__main__':
    rng=Random(506)
    total=0;nonfull=0;overlap=0
    for L in (2,3,4,5,6,7,8,9,10,11,12,15,16,18,20,21,24,30,36,42):
        ss=[tuple(rng.randrange(1,5) for _ in range(L)) for _ in range(20)]
        ss += [tuple(1+int(j%2==0)+int(j%3==0) for j in range(L))]
        if L%12==0:
            ss += [tuple(1+int(j%4==0)+int(j%6==0) for j in range(L))]
        for s in ss:
            out,orders=recover(L,oracle(s))
            assert rotation(out,s),(L,s,out,orders)
            total+=1
            if sum(sum(gcd(j,d)==1 for j in range(d)) for d in orders)+1<L:
                nonfull+=1
            if any(gcd(a,b)>1 for i,a in enumerate(orders) for b in orders[:i]):
                overlap+=1
        if L<=7:
            s=ss[0];I=oracle(s)
            for r in (2,3,4):
                fs=tuple(rng.randrange(L) for _ in range(r-1))
                fs=((-sum(fs))%L,)+fs
                assert abs(moment_dft(s,fs)-I(fs))<1e-6
    print('PHASE CRT',total,'cases; missing frequencies',nonfull,'overlapping orders',overlap,'PASS')
    exact_moment_checks()
    lower_checks()
