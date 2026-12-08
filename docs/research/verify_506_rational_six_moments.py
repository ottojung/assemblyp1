#!/usr/bin/env python3
"""Exact rational six-moment reconstruction (#506).

Small end-to-end tests use integer raw cyclic moments and expand rational
projections without access to the signal in the solver. Larger tests use a
projected-moment oracle for speed, separately checking the projection identities.
All linear algebra, eigenvalue restrictions and alignment are exact.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, prod
from random import Random

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

@lru_cache(None)
def mobius(n):
    if n==1:return 1
    return -sum(mobius(d) for d in divisors(n) if d<n)

@lru_cache(None)
def ramanujan(d,t):
    return sum(a*mobius(d//a) for a in divisors(gcd(d,t)))

def projection(s,d):
    h=len(s)
    return tuple(sum(ramanujan(d,t)*s[(x+t)%h] for t in range(h)) for x in range(h))

def raw_oracle(s):
    h=len(s)
    @lru_cache(None)
    def raw(offsets):
        return sum(prod(s[(x+t)%h] for t in offsets) for x in range(h))
    return raw

def canonical(factors,h):
    if not factors:return ()
    fs=sorted((d,t%h) for d,t in factors)
    # Translation invariance. Choosing first occurrence of smallest order
    # need not give a unique representative but is always correct.
    t0=fs[0][1]
    return tuple(sorted((d,(t-t0)%h) for d,t in fs))

def expansion_oracle(h,raw):
    @lru_cache(None)
    def rec(fs):
        assert len(fs)<=6
        i=next((i for i,(d,t) in enumerate(fs) if d),None)
        if i is None:
            return raw(tuple(t for d,t in fs))
        d,t=fs[i]
        rest=fs[:i]+fs[i+1:]
        return sum(ramanujan(d,u)*rec(canonical(rest+((0,t+u),),h))
                   for u in range(h) if ramanujan(d,u))
    def moment(fs):
        return rec(canonical(tuple(fs),h))
    return moment

def projected_oracle(s):
    h=len(s);gs={d:projection(s,d) for d in divisors(h)}
    @lru_cache(None)
    def val(fs):
        assert len(fs)<=6
        return sum(prod((gs[d] if d else s)[(x+t)%h] for d,t in fs) for x in range(h))
    return lambda fs:val(canonical(tuple(fs),h))

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def matmul(a,b):
    bt=list(zip(*b))
    return [[dot(row,col) for col in bt] for row in a]
def trace(a):return sum(a[i][i] for i in range(len(a)))
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]

def rank(rows,n):
    # Exact elimination. Recompute from original equations each call.
    a=[list(map(F,row)) for row in rows if any(row)]
    r=0
    for j in range(n):
        p=next((i for i in range(r,len(a)) if a[i][j]),None)
        if p is None:continue
        a[r],a[p]=a[p],a[r]
        v=a[r][j];a[r]=[x/v for x in a[r]]
        for i in range(r+1,len(a)):
            if a[i][j]:
                v=a[i][j];a[i]=[x-v*y for x,y in zip(a[i],a[r])]
        r+=1
        if r==len(a) or r==n:break
    return r

def basis_and_inverse(features,dim,moment):
    basis=[];inv=[]
    for f in features:
        v=F(moment(f+f))
        g=[F(moment(b+f)) for b in basis]
        u=[dot(row,g) for row in inv]
        schur=v-dot(g,u)
        assert schur>=0
        if not schur:continue
        inv=[[x+u[i]*u[j]/schur for j,x in enumerate(row)]+[-u[i]/schur]
             for i,row in enumerate(inv)]+[[-x/schur for x in u]+[1/schur]]
        basis.append(f)
        if len(basis)==dim:break
    assert len(basis)==dim,(dim,len(basis))
    return basis,inv

def feature_list(d,degree):
    return [tuple((d,t) for t in ts) for ts in combinations_with_replacement(range(d),degree)]

def characteristic(a):
    # Newton identities from traces of powers. c[0]=1, descending powers.
    n=len(a);p=eye(n);tr=[]
    for k in range(1,n+1):
        p=matmul(p,a);tr.append(trace(p))
    c=[F(1)]
    for k in range(1,n+1):
        c.append(-sum(c[k-i]*tr[i-1] for i in range(1,k+1))/k)
    return c

def poly(c,x):
    z=F(0)
    for a in c:z=z*x+a
    return z

def component(h,d,moment):
    even=d%2==0
    if even:
        b0,g0=basis_and_inverse([()]+feature_list(d,2),d//2,moment)
        b1,g1=basis_and_inverse(feature_list(d,1)+feature_list(d,3),d//2,moment)
        basis=b0+b1;k=d//2
        inv=[row+[F(0)]*k for row in g0]+[[F(0)]*k+row for row in g1]
    else:
        basis,inv=basis_and_inverse([()]+feature_list(d,1)+feature_list(d,2),d,moment)
        k=0
    def operator(t):
        C=[]
        for i,a in enumerate(basis):
            row=[]
            for j,b in enumerate(basis):
                if even and ((i<k)==(j<k)):row.append(F(0))
                else:
                    fs=a+((d,t),)+b
                    assert len(fs)<=6
                    row.append(F(moment(fs)))
            C.append(row)
        return matmul(inv,C)
    M0=operator(0)
    ch=characteristic(M0)
    # g_d=h*f_d is integer. Tighten grid using sum |Ramanujan|.
    bound=4*sum(abs(ramanujan(d,t)) for t in range(h))
    vals=[v for v in range(-bound,bound+1) if poly(ch,v)==0]
    assert 0<len(vals)<=d
    rows=[];out=[]
    for t in range(d):
        M=M0 if t==0 else operator(t)
        for v in vals:
            new=[[x-(v if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(M)]
            if rank(rows+new,d)<d:
                rows+=new;out.append(v);break
        else:raise AssertionError(("no eigenvalue",h,d,t))
    return tuple(out)

def shift(fs,t):
    return tuple((d,u+t) for d,u in fs)

def feature_values(fs,local,h):
    return tuple(prod(local[d][(x+t)%d] for d,t in fs) for x in range(h))

def recover(h,moment):
    local={}
    for d in divisors(h):
        if d==1:continue
        if moment(((d,0),(d,0))):
            local[d]=component(h,d,moment)
    corrections={}
    for d in sorted(local):
        cond=[]
        for e,s in corrections.items():
            r=gcd(d,e)
            if r==1:continue
            def choose(k):
                for degree in range(1,3 if k%2 else 4):
                    for fs in feature_list(k,degree):
                        v=feature_values(fs,local,h)
                        if any(projection(v,r)):return fs,v
                raise AssertionError(("no feature",k,r))
            A,a=choose(d); B,b=choose(e)
            bproj=projection(b,r)
            R0=[sum(a[x]*bproj[(x+t)%h] for x in range(h)) for t in range(r)]
            # One projection suffices for alignment; both would multiply by h.
            R=[sum(ramanujan(r,u)*moment(A+shift(B,t+u))
                   for u in range(h) if ramanujan(r,u)) for t in range(r)]
            k,=[k for k in range(r) if all(R0[t]==R[(t+k)%r] for t in range(r))]
            cond.append((r,(s+k)%r))
        corrections[d]=next(s for s in range(d) if all(s%r==a for r,a in cond))
    dc=moment(((0,0),))
    out=[F(dc+sum(local[d][(x+corrections[d])%d] for d in local),h) for x in range(h)]
    assert all(x.denominator==1 and 1<=x<=4 for x in out)
    return tuple(map(int,out)),tuple(local)

def rotation(s,t):
    return any(s==t[i:]+t[:i] for i in range(len(t)))

if __name__=="__main__":
    rng=Random(506)
    # End-to-end tests use only raw integer cyclic counts.
    for s in [(1,2),(1,2,4),(1,2,1,4),(1,1,2,4,3),
              (1,2,3,2,3,4),(1,1,2,3,1,4,2,3)]:
        h=len(s); raw=raw_oracle(s);mom=expansion_oracle(h,raw)
        out,orders=recover(h,mom)
        assert rotation(out,s),(s,out,orders)
        print("RAW MOMENT",h,"orders",orders,"PASS",flush=True)
    total=missing=overlap=0
    for h in (6,8,9,10,12,15,18,20,24,30):
        signals=[tuple(rng.randrange(1,5) for _ in range(h)),
                 tuple(1+int(j%2==0)+int(j%3==0) for j in range(h))]
        if h%12==0:signals.append(tuple(1+int(j%4==0)+int(j%6==0) for j in range(h)))
        if h%30==0:signals.append(tuple(1+int(j%6==0)+int(j%10==0)+int(j%15==0) for j in range(h)))
        for s in signals:
            mom=projected_oracle(s)
            out,orders=recover(h,mom)
            assert rotation(out,s),(h,s,out,orders)
            total+=1
            missing+=sum(sum(gcd(j,d)==1 for j in range(d)) for d in orders)+1<h
            overlap+=any(gcd(a,b)>1 for i,a in enumerate(orders) for b in orders[:i])
            print("PROJECTED MOMENT",h,"orders",orders,"PASS",flush=True)
    print("TOTAL",total,"projected cases;",missing,"missing frequencies;",overlap,"overlap PASS",flush=True)
