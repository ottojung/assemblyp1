#!/usr/bin/env python3
"""Exact bounded verification of the periodic-mixture moment generator (#506).

The solver sees only a raw moment oracle and guessed distinct periods.
The population oracle is generated separately from explicit mixtures.
This checks algebra, not finite-sample concentration or general runtime.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod
from verify_506_rational_six_moments import (
    expansion_oracle,recover,matmul,rank,dot,characteristic,poly
)
from verify_506_compressed_cactus import compressed_singleton
from verify_unknown_length_structure import counts

ONE={():1}

def add(a,b):
    c=Counter(a);c.update(b)
    return {k:v for k,v in c.items() if v}

def mul(a,b):
    c=Counter()
    for x,v in a.items():
        for y,w in b.items():c[tuple(sorted(x+y))]+=v*w
    return {k:v for k,v in c.items() if v}

def eval_poly(P,x):
    return sum(v*prod(x[i] for i in t) for t,v in P.items())

def filter_poly(p,smaller):
    P=ONE
    for q in smaller:
        D=Counter()
        for t in range(p-q):
            D[(t,t)]+=1;D[(t+q,t+q)]+=1;D[(t,t+q)]-=2
        P=mul(P,D)
    return P

def invariant_poly(p,t):
    a=Counter()
    for j in range(p):a[tuple(sorted((j+i)%p for i in t))]+=1
    return a

def inv_tuples(p):
    return [(0,)+t for r in range(1,7)
            for t in combinations_with_replacement(range(p),r-1)]

def rotations(s):
    return [s[i:]+s[:i] for i in range(len(s))]

def primitive(s):
    return len(set(rotations(s)))==len(s)

def canonical(s):
    return min(rotations(s))

def orbit_raw(s,t):
    return F(sum(prod(s[(i+j)%len(s)] for j in t) for i in range(len(s))),len(s))

def raw_population(orbits):
    @lru_cache(None)
    def oracle(t):
        return sum(a*orbit_raw(s,t) for s,a in orbits)
    return oracle

def grow_basis(M,ncoords,mom):
    basis=[];inv=[]
    def try_add(f):
        nonlocal inv
        v=F(mom(f+f))
        g=[F(mom(tuple(sorted(b+f)))) for b in basis]
        u=[dot(row,g) for row in inv]
        schur=v-dot(g,u)
        assert schur>=0
        if not schur:return
        inv=[[x+u[i]*u[j]/schur for j,x in enumerate(row)]+[-u[i]/schur]
             for i,row in enumerate(inv)]+[[-x/schur for x in u]+[1/schur]]
        basis.append(f)
    try_add(())
    assert basis
    j=0;seen={()}
    while j<len(basis) and len(basis)<M:
        f=basis[j];j+=1
        for r in range(ncoords):
            new=tuple(sorted(f+(r,)))
            if new in seen:continue
            seen.add(new)
            assert len(new)<=M-1
            try_add(new)
            if len(basis)==M:break
    return basis,inv

def atom_solver(p,M,oracle,Fp):
    ts=inv_tuples(p)
    Vs=[invariant_poly(p,t) for t in ts]
    @lru_cache(None)
    def feature(fs):
        if not fs:return ONE
        return mul(feature(fs[:-1]),Vs[fs[-1]])
    @lru_cache(None)
    def mom(fs):
        assert len(fs)<=2*M-1
        poly0=mul(Fp,feature(fs))
        return sum(a*oracle(t) for t,a in poly0.items())
    basis,inv=grow_basis(M,len(ts),mom);s=len(basis)
    sub=[([],[])]
    for r,t in enumerate(ts):
        C=[[mom(tuple(sorted(a+b+(r,)))) for b in basis] for a in basis]
        A=matmul(inv,C)
        # Exact integer-eigenvalue grid, with characteristic polynomial prefilter.
        ch=characteristic(A)
        vals=[v for v in range(p,p*4**len(t)+1) if poly(ch,v)==0]
        assert vals and len(vals)<=s
        nxt=[]
        for rows,vs in sub:
            for v in vals:
                new=[[x-(v if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(A)]
                if rank(rows+new,s)<s:nxt.append((rows+new,vs+[v]))
        assert 1<=len(nxt)<=s
        sub=nxt
    assert len(sub)==s
    vs=[v for _,v in sub]
    G=[[F(prod(v[i] for i in f)) for v in vs] for f in basis]
    # Exact elimination for beta weights.
    A=[row+[mom(f)] for row,f in zip(G,basis)]
    for i in range(s):
        j=next(j for j in range(i,s) if A[j][i])
        A[i],A[j]=A[j],A[i]
        a=A[i][i];A[i]=[v/a for v in A[i]]
        for j in range(s):
            if j!=i:
                a=A[j][i];A[j]=[x-a*y for x,y in zip(A[j],A[i])]
    betas=[row[-1] for row in A]
    out=[]
    for v,beta in zip(vs,betas):
        table=dict(zip(ts,v))
        def raw(t):
            if not t:return p
            t=tuple(sorted(j%p for j in t));a=t[0]
            return table[tuple(j-a for j in t)]
        if p==1:word=(raw((0,)),)
        else:word,_=recover(p,expansion_oracle(p,raw))
        assert primitive(word)
        assert all(raw(t)==sum(prod(word[(j+i)%p] for i in t) for j in range(p)) for t in ts)
        Fbar=F(sum(eval_poly(Fp,rot) for rot in rotations(word)),p)
        assert Fbar>0 and beta>0
        out.append((canonical(word),beta/Fbar))
    return out

def mixture_solver(periods,L,M,raw):
    recovered=[]
    for p in sorted(periods,reverse=True):
        def residual(t):
            assert len(t)<=14*M-8
            assert all(0<=x<L for x in t)
            return raw(t)-sum(a*orbit_raw(s,t) for s,a in recovered)
        # Freeze the current residual while atom_solver runs.
        Fp=filter_poly(p,[q for q in periods if q<p])
        new=atom_solver(p,M-len(recovered),residual,Fp)
        recovered.extend(new)
        assert len(recovered)<=M
    assert sum(a for s,a in recovered)==1
    return recovered

def test(orbits,L,require_singleton=False):
    assert sum(a for s,a in orbits)==1
    M=len(orbits)
    oracle=raw_population(orbits)
    out=mixture_solver({len(s) for s,a in orbits},L,M,oracle)
    assert sorted(out)==sorted((canonical(s),a) for s,a in orbits),(out,orbits)
    if require_singleton:
        # Choose minimal common denominator of normalized edge counts.
        from math import lcm
        G=lcm(*( (a/len(s)).denominator for s,a in orbits))
        c=Counter()
        for s,a in out:
            m=G*a/len(s);assert m.denominator==1
            for j in range(len(s)):
                w="".join("ACGT"[s[(j+i)%len(s)]-1] for i in range(L))
                c[w]+=int(m)
        assert sum(c.values())==G and compressed_singleton(c),(G,L,c)
    print("MIXTURE",L,"periods",sorted(len(s) for s,a in orbits),"weights",out,"PASS",flush=True)

if __name__=="__main__":
    # Check the unbordered-rotation argument on all primitive binary
    # words through length ten, including nonconstant phase filters.
    n=0;vary=0
    for p in range(1,11):
        for s in product((1,2),repeat=p):
            if not primitive(s) or s!=canonical(s):continue
            v=[prod(sum((x[t]-x[t+q])**2 for t in range(p-q)) for q in range(1,p)) for x in rotations(s)]
            assert v[0]>0 and min(v)>=0
            n+=1;vary+=min(v)!=max(v)
    print("UNBORDERED FILTER",n,"primitive necklaces;",vary,"phase-varying PASS",flush=True)
    test([((1,),F(1,2)),((2,),F(1,2))],2)
    test([((1,2),F(2,6)),((1,),F(2,6)),((2,),F(2,6))],2,True)
    test([((1,2),F(4,7)),((1,2,1),F(3,7))],4,True)
    test([((1,2),F(2,5)),((1,2,3),F(3,5))],3,True)
    test([((1,2,1),F(1,3)),((1,2,3),F(1,3)),((2,),F(1,3))],3)
