#!/usr/bin/env python3
"""Finite checks for fixed-L exact minimax (#506).

The L=2 search is exhaustive under the analytical ray-representative
bound, modulo alphabet permutations. Other tests are bounded evidence,
not a proof of the Gaussian limit.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,permutations,combinations
from functools import reduce
from math import gcd,isqrt,lcm
from decimal import Decimal,localcontext
from verify_unknown_length_structure import rotations,primitive,counts,cycles
from verify_506_compressed_cactus import compressed_singleton
from verify_506_clean_sharp import spelling

ALPH="ACGT"
def ray_w(c,k):
    g=sum(c.values());D=sum(k.values())
    return {e:g*k.get(e,0)-D*c.get(e,0) for e in c.keys()|k.keys()
            if g*k.get(e,0)!=D*c.get(e,0)}

def clean_M(c,k):return sum(v for e,v in c.items() if e not in k)

def marginal_order(w,L):
    for r in range(1,L+1):
        for rest in combinations(range(1,L),r-1):
            inds=(0,)+rest;m=Counter()
            for x,v in w.items():m[tuple(x[i] for i in inds)]+=v
            if any(m.values()):return r
    raise AssertionError("nonzero signed vector with zero full marginal")

def tensor(L,e):
    words=["".join(x) for x in product(ALPH,repeat=L)]
    p=e/3
    den=lcm(p.denominator,(1-e).denominator)
    diag=int((1-e)*den);off=int(p*den)
    mat=[[reduce(lambda z,ab:z*(diag if ab[0]==ab[1] else off),zip(x,y),1)
          for y in words] for x in words]
    return words,mat,den**L

def transform(c,words,M):
    return [sum(c.get(w,0)*M[i][j] for i,w in enumerate(words))
            for j in range(len(words))]

def info(c,k,words,M,den):
    D=sum(k.values());w=ray_w(c,k)
    W=transform(w,words,M);U=transform(k,words,M)
    if any(a and not b for a,b in zip(W,U)):return None
    return F(D,den)*sum(F(a*a,b) for a,b in zip(W,U) if b)

def asymptotic_checks():
    for L in (2,3,4,5):
        c=counts("A"*(L+2)+"C",L);k=Counter({"A"*L:1})
        assert compressed_singleton(c)
        for e in (F(1,4),F(1,2)):
            words,M,den=tensor(L,e);I=info(c,k,words,M,den)
            lam=1-4*e/3;v=lam*lam*(1/(1-e)+3/e)
            assert I==L*v
            for m in (0,7,100):
                d=c+Counter({x:m*a for x,a in k.items()})
                assert ray_w(d,k)==ray_w(c,k) and info(d,k,words,M,den)==I
            with localcontext() as ctx:
                ctx.prec=60
                g=100000
                d=c+Counter({x:(g-sum(c.values()))*a for x,a in k.items()})
                d1=d+k;G=sum(d.values());H=sum(d1.values())
                q=transform(d,words,M);r=transform(d1,words,M)
                h2=sum((Decimal(a)/Decimal(G*den)).sqrt().__sub__(
                       (Decimal(b)/Decimal(H*den)).sqrt())**2 for a,b in zip(q,r))/2
                scaled=Decimal(G)**4*h2
                expected=Decimal(I.numerator)/Decimal(I.denominator)/8
                assert abs(scaled/expected-1)<Decimal("0.002"),(L,e,scaled,expected)
        # clean limit for one-defect ray
        g=100000
        with localcontext() as ctx:
            ctx.prec=60
            p=Decimal(L)/g;q=Decimal(L)/(g+1)
            h2=((p.sqrt()-q.sqrt())**2+((1-p).sqrt()-(1-q).sqrt())**2)/2
            assert abs(Decimal(g)**3*h2/(Decimal(L)/8)-1)<Decimal("0.002")
        print("RAY INFORMATION AND HELLINGER LIMIT",L,"PASS",flush=True)
    # Endpoint full-support ray on a ternary Hamilton cycle, L=2.
    c=Counter({"AC":2,"CG":2,"GA":2,"AA":1})
    k=Counter({"AC":1,"CG":1,"GA":1})
    words,M,den=tensor(2,F(1))
    assert compressed_singleton(c)
    I=info(c,k,words,M,den)
    assert I is not None and I>0
    assert info(c+Counter({x:123*a for x,a in k.items()}),k,words,M,den)==I
    print("EXCLUSION ELIGIBLE RAY",I,"PASS",flush=True)

def census(alphabet,max_g):
    total=0;best={};ex={}
    for G in range(2,max_g+1):
        necklaces=[]
        for w in product(alphabet,repeat=G):
            s="".join(w)
            if s==min(rotations(s)):necklaces.append(s)
        for L in range(2,G+1):
            fibres=defaultdict(list)
            for s in necklaces:fibres[tuple(sorted(counts(s,L).items()))].append(s)
            for key,ss in fibres.items():
                if len(ss)!=1 or not primitive(ss[0]):continue
                c=Counter(dict(key));cs=cycles(c)
                for subset in ([(v,) for v in cs]+list(combinations(cs,2))+
                               ([tuple(cs)] if len(cs)>2 else [])):
                    for scale in (1,2):
                        k=Counter({x:scale for cyc in subset for x in cyc})
                        D=sum(k.values());M=clean_M(c,k)
                        assert D*D*M>=L,(ss[0],L,c,k)
                        if len(subset)==1:
                            assert M>=L-len(subset[0])+1,(ss[0],L,k,M)
                        else:assert M>=len(subset)*L-2*sum(map(len,subset))
                        total+=1
                        if L<=7:
                            r=marginal_order(ray_w(c,k),L)
                            if r>best.get(L,0):
                                best[L]=r;ex[L]=(ss[0],dict(k))
        print("CENSUS",alphabet,G,"rays",total,"degree",best,flush=True)
    print("CENSUS FINAL",alphabet,total,"max degree examples",ex,flush=True)

def support_configs():
    # Each support of a primitive singleton is characterized by branch
    # compression. Assign every compressed arc once to obtain base c0.
    W=["".join(x) for x in product(ALPH,repeat=2)]
    maps=[]
    for p in permutations(ALPH):
        mp=dict(zip(ALPH,p));maps.append([W.index(mp[w[0]]+mp[w[1]]) for w in W])
    out=[]
    for mask in range(1,1<<16):
        E=[w for i,w in enumerate(W) if mask>>i&1]
        adj=defaultdict(list)
        for w in E:adj[w[0]].append(w)
        vs=set("".join(E))
        if any(not adj[v] or len(adj[v])>2 for v in vs):continue
        B={v for v in vs if len(adj[v])==2}
        if not B:continue
        # discard supports not connected by checking forced paths
        base=Counter();loops=[];ok=True
        for v in sorted(B):
            for w in adj[v]:
                path=[w];u=w[1]
                while u not in B:
                    z=adj[u][0]
                    if z in path:ok=False;break
                    path.append(z);u=z[1]
                if not ok:break
                base.update(path)
                if u==v:loops.append(tuple(path))
            if not ok:break
        if not ok or set(base)!=set(E) or not compressed_singleton(base) or not loops:continue
        # Symmetry: choose one support per alphabet permutation orbit.
        inds=[i for i in range(16) if mask>>i&1]
        if any(sum(1<<mp[i] for i in inds)<mask for mp in maps):continue
        # Only at a sole branch can there be two compressed loops;
        # they cannot both be heavy, so split this configuration.
        if len(B)==1 and len(loops)==2:
            out.extend((base,[loop]) for loop in loops)
        else:out.append((base,loops))
    return out

def weighted_vectors(periods,cap):
    def rec(i,left,a):
        if i==len(periods):
            if any(a) and reduce(gcd,a)==1:yield tuple(a)
            return
        for v in range(left//periods[i]+1):
            yield from rec(i+1,left-v*periods[i],a+[v])
    yield from rec(0,cap,[])

def bounded_r_values(base,periods,ks,g,R):
    D=sum(a*b for a,b in zip(periods,ks));g0=sum(base.values())
    ranges=[]
    for k in ks:
        # branch initial edge count is exactly 1+r_i.
        lo=max(int(k>0),-(-(g*k-R)//D)-1)
        hi=(g*k+R)//D-1
        if hi<lo:return
        ranges.append((lo,hi))
    mins=[0]*(len(ks)+1);maxs=mins.copy()
    for i in range(len(ks)-1,-1,-1):
        mins[i]=mins[i+1]+periods[i]*ranges[i][0]
        maxs[i]=maxs[i+1]+periods[i]*ranges[i][1]
    def rec(i,left,r):
        if i==len(ks):
            if left==0 and any(k>0 and v<=k for k,v in zip(ks,r)):
                yield tuple(r)
            return
        p=periods[i];lo,hi=ranges[i]
        lo=max(lo,-(-(left-maxs[i+1])//p))
        hi=min(hi,(left-mins[i+1])//p)
        for v in range(lo,hi+1):
            yield from rec(i+1,left-v*p,r+[v])
    yield from rec(0,g-g0,[])

def exact_L2(e,configs):
    words,M,den=tensor(2,e)
    c0=counts("AAAC",2);k0=Counter({"AA":1})
    best=info(c0,k0,words,M,den)
    assert best is not None
    c2=counts("AAACCC",2);k2=Counter({"AA":1,"CC":1})
    i2=info(c2,k2,words,M,den)
    assert i2 is not None
    if i2<best:c0,k0,best=c2,k2,i2
    # ||K^{-1}||_infty for tensor symmetric channel.
    p=e/3;lam=1-4*p
    C=((1+2*p)/abs(lam))**2
    bound=C*C*best
    R=isqrt(-(-bound.numerator//bound.denominator))+1
    visited=0;survivors=0;record=(c0,k0)
    for base,loops in configs:
        periods=list(map(len,loops))
        for ks in weighted_vectors(periods,R):
            k=Counter({w:a for cyc,a in zip(loops,ks) if a for w in cyc})
            D=sum(k.values())
            # loops in different vertices are disjoint (two loops at
            # same sole vertex were split above).
            assert D==sum(a*b for a,b in zip(ks,periods))
            if any(D*v>R for w,v in base.items() if w not in k):continue
            gmin=sum(base.values())+sum(p for p,a in zip(periods,ks) if a)
            for g in range(gmin,3*R+1):
                for rs in bounded_r_values(base,periods,ks,g,R):
                    c=base.copy()
                    for cyc,a in zip(loops,rs):
                        for w in cyc:c[w]+=a
                    assert sum(c.values())==g
                    w=ray_w(c,k);visited+=1
                    if any(abs(a)>R for a in w.values()):continue
                    survivors+=1
                    # Cheap exact lower bound from inverse norm.
                    if F(max(map(abs,w.values()))**2,C*C)>best:continue
                    I=info(c,k,words,M,den)
                    if I is not None and I<best:
                        assert compressed_singleton(c)
                        best=I;record=(c,k)
                        print("NEW MIN",e,I,dict(c),dict(k),flush=True)
    assert compressed_singleton(record[0])
    print("EXACT L2 OPTIMUM",e,"R",R,"configs",len(configs),"checked",visited,
          "bounded",survivors,"I",best,"decimal",float(best),"ray",record,"PASS",flush=True)

if __name__=="__main__":
    import sys
    if "--census" in sys.argv:
        census("AC",14);census("ACGT",7)
    elif "--l2" in sys.argv:
        cs=support_configs()
        print("CONFIGS",len(cs),flush=True)
        for e in ([F(x) for x in sys.argv[sys.argv.index("--l2")+1:]] or [F(1,4),F(1,2)]):
            exact_L2(e,cs)
    else:asymptotic_checks()
