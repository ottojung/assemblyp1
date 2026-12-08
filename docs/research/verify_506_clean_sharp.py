#!/usr/bin/env python3
"""Reference implementation and bounded checks for clean-sharp-all-lengths-506.

All scoring and validation use integer/rational arithmetic. The reference
implementation deliberately favors clarity over speed; it is not a word-RAM
linear-time implementation. The analytic theorem supplies the sample constants.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, prod
from functools import reduce
from random import Random

from verify_unknown_length_structure import rotations, primitive, counts

def canonical(s):
    return min(rotations(s))

def support_graph(E):
    ins, outs = defaultdict(list), defaultdict(list)
    vertices = set()
    for w in sorted(E):
        u,v=w[:-1],w[1:]
        outs[u].append(w); ins[v].append(w)
        vertices.update((u,v))
    if not vertices or any(not ins[v] or not outs[v] for v in vertices):
        return None
    root=min(vertices)
    for adj, target in [(outs,lambda w:w[1:]),(ins,lambda w:w[:-1])]:
        seen={root}; todo=[root]
        while todo:
            for w in adj[todo.pop()]:
                v=target(w)
                if v not in seen:
                    seen.add(v);todo.append(v)
        if seen!=vertices:
            return None
    return ins,outs,vertices

def chains(E):
    graph=support_graph(E)
    if graph is None:
        return None
    ins,outs,vertices=graph
    J={v for v in vertices if len(ins[v])!=1 or len(outs[v])!=1}
    if not J:
        return [tuple(sorted(E))],False
    paths=[]
    for v in sorted(J):
        for w in outs[v]:
            path=[w]
            while path[-1][1:] not in J:
                path.append(outs[path[-1][1:]][0])
                assert len(path)<=len(E)
            paths.append(tuple(path))
    assert Counter(w for path in paths for w in path)==Counter(set(E))
    return paths,True

def determinant(M):
    a=[list(map(F,row)) for row in M]
    result=F(1)
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[j],a[i]=a[i],a[j];result=-result
        pivot=a[j][j];result*=pivot
        for i in range(j+1,len(a)):
            x=a[i][j]/pivot
            for k in range(j+1,len(a)):
                a[i][k]-=x*a[j][k]
            a[i][j]=0
    assert result.denominator==1
    return int(result)

def primitive_singleton(c):
    if not c or min(c.values())<1 or reduce(gcd,c.values())!=1:
        return False
    graph=support_graph(c)
    if graph is None:
        return False
    ins,outs,vertices=graph
    degrees={v:sum(c[w] for w in outs[v]) for v in vertices}
    if any(degrees[v]!=sum(c[w] for w in ins[v]) for v in vertices):
        return False
    vs=sorted(vertices)[1:]
    index={v:i for i,v in enumerate(vs)}
    M=[[0]*len(vs) for _ in vs]
    for w,k in c.items():
        u,v=w[:-1],w[1:]
        if u in index and u!=v:
            M[index[u]][index[u]]+=k
            if v in index:
                M[index[u]][index[v]]-=k
    tau=determinant(M)
    return tau*prod(factorial(d-1) for d in degrees.values())==prod(factorial(k) for k in c.values())

def spelling(c):
    adj=defaultdict(list)
    for w,k in sorted(c.items()):
        adj[w[:-1]].extend([w[1:]]*k)
    stack=[min(adj)]; path=[]
    while stack:
        v=stack[-1]
        if adj[v]:
            stack.append(adj[v].pop())
        else:
            path.append(stack.pop())
    s="".join(v[0] for v in reversed(path[1:]))
    assert len(s)==sum(c.values())
    assert counts(s,len(next(iter(c))))==c
    return s

def placed(u,v,h,d):
    a=[None]*h
    for read,start in ((u,0),(v,d)):
        for j,x in enumerate(read):
            k=(start+j)%h
            if a[k] not in (None,x):
                return None
            a[k]=x
    if None in a:
        return None
    return "".join(a)

def supports(R,L,add_observed):
    common=R[0]
    result={}
    for u,v in sorted(set(zip(R[::2],R[1::2]))):
        for h in range(L,2*L+1):
            for d in range(h):
                s=placed(u,v,h,d)
                if s is not None:
                    E=frozenset(counts(s,L))
                    if common in E:
                        result[E]=2*L
    if add_observed:
        result[frozenset(R)]=None
    return result

def generate(E,cap,H,L):
    info=chains(E)
    if info is None:
        return
    paths,branching=info
    if not branching:
        if len(E)>=L and (cap is None or len(E)<=cap):
            yield Counter({w:1 for w in E})
        return
    n=sum(H.values())
    p=[F(H[path[0]],n) for path in paths]
    m=min(p)
    if not m:
        return
    lo=F(9,10)/m
    hi=F(11,10)/m
    lower=max(L,-(-lo.numerator//lo.denominator))
    upper=hi.numerator//hi.denominator
    if cap is not None:
        upper=min(upper,cap)
    for h in range(lower,upper+1):
        a=[round(h*x) for x in p]
        if min(a)<1 or any(abs(F(k,h)-x)>m/20 for k,x in zip(a,p)):
            continue
        if sum(k*len(path) for k,path in zip(a,paths))!=h:
            continue
        c=Counter({w:k for k,path in zip(a,paths) for w in path})
        if primitive_singleton(c):
            yield c

def estimate(R,L,t=3,guardK=64):
    """t is the dyadic confidence exponent. The theorem permits a large K."""
    if not R:
        return "A"*L,{}
    if all(x in R[0]+R[0] for x in R):
        return R[0],{"shortcut":True}
    n=len(R);m=n//3
    if m<2 or t>n:
        return "A"*L,{}
    S=supports(R[:m],L,min(m,m)>=guardK*L*L*(t+4))
    H=Counter(R[m:2*m]);Y=Counter(R[2*m:])
    candidates={}
    for E,cap in S.items():
        for c in generate(E,cap,H,L):
            candidates[tuple(sorted(c.items()))]=c
    best=None;best_score=F(-1)
    for c in candidates.values():
        h=sum(c.values())
        if any(w not in c for w in Y):
            score=F(0)
        else:
            score=F(prod(c[w]**k for w,k in Y.items()),
                    h**sum(Y.values()) * 64**(h-L))
        if score>best_score:
            best=c;best_score=score
    return (spelling(best) if best is not None and best_score>0 else "A"*L,
            {"supports":len(S),"candidates":len(candidates)})

def census():
    total=0;branch=0
    for g in range(2,13):
        words=["".join(x) for x in product("AC",repeat=g)]
        necklaces=[s for s in words if s==canonical(s)]
        for l in range(2,g+1):
            fibres=defaultdict(list)
            for s in necklaces:
                c=counts(s,l)
                fibres[tuple(sorted(c.items()))].append(s)
            for data,ss in fibres.items():
                c=Counter(dict(data))
                truth=len(ss)==1 and primitive(ss[0])
                assert primitive_singleton(c)==truth,(g,l,c,ss)
                if not truth:
                    continue
                total+=1
                ins,outs,verts=support_graph(c)
                assert all(len(ins[v])<=2 and len(outs[v])<=2 for v in verts)
                assert all(len(outs[v])!=2 or min(c[w] for w in outs[v])==1 for v in verts)
                assert all(len(ins[v])!=2 or min(c[w] for w in ins[v])==1 for v in verts)
                r=g-l
                paths,b=chains(c)
                if r:
                    assert len(c)>=l+1
                    assert len({w[:-1] for w in c})>=l
                    assert sum(k for k in c.values() if k>=2)<=2*r
                if b:
                    branch+=1
                    assert r>0
                    assert len(paths)<=8*r
                    assert all(len({c[w] for w in p})==1 for p in paths)
                    assert sum(c[p[0]] for p in paths)<=9*r
                    assert min(c[p[0]] for p in paths)==1
                if g<=2*l:
                    s=ss[0];u=(s+s)[:l]
                    d=g-l
                    v=(s+s)[d:d+l]
                    assert placed(u,v,g,d)==s
    print("CENSUS",total,"primitive-singleton spectra",branch,"branching",flush=True)

def cases():
    rng=Random(506)
    for s,l,n in [("AACGT",5,1),("AAAAAC",5,60000),
                    ("AACAAG",4,60000),("AAACCACC",3,100000),
                    ("A"*11+"C",11,120000),
                    ("AAAC",2,60000)]:
        c=counts(s,l)
        assert primitive_singleton(c),(s,l,c)
        pool=[(s+s)[i:i+l] for i in range(len(s))]
        R=rng.choices(pool,k=n)
        out,stats=estimate(R,l)
        assert canonical(out)==canonical(s),(s,l,n,out,stats)
        print("ASSEMBLY",s,l,n,stats,"PASS",flush=True)
def incomplete_support_case():
    s="A"*11+"C"; l=11; g=len(s)
    pool=[(s+s)[i:i+l] for i in range(g)]
    m=2400
    first=[pool[0],pool[g-l]]*(m//2)
    second=pool*(m//g)
    third=pool*(m//g)
    assert set(first)!=set(pool)
    out,stats=estimate(first+second+third,l)
    assert canonical(out)==canonical(s),(out,stats)
    print("INCOMPLETE FIRST SUPPORT deterministic check",stats,"PASS",flush=True)
if __name__=="__main__":
    census()
    cases()
    incomplete_support_case()
