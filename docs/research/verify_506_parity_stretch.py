#!/usr/bin/env python3
"""Bounded checks for parity-padding-stretch-506 and maximal-noise endpoint."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd
from fractions import Fraction as F
from verify_506_clean_sharp import primitive_singleton, spelling
from verify_unknown_length_structure import counts, primitive

def debruijn(alphabet,k):
    a=[0]*(2*k+1)
    out=[]
    def rec(t,p):
        if t>k:
            if k%p==0: out.extend(a[1:p+1])
        else:
            a[t]=a[t-p]; rec(t+1,p)
            for j in range(a[t-p]+1,len(alphabet)):
                a[t]=j; rec(t+1,t)
    rec(1,1)
    return ''.join(alphabet[i] for i in out)

def parity_cycles(d,p):
    owner={}; cycles=[]
    for x in product('AC',repeat=d-1):
        v=''.join(x)
        if v in owner: continue
        path=[]; w=v
        while w not in owner:
            owner[w]=len(cycles); path.append(w)
            w=w[1:]+'AC'[(p+w.count('C'))%2]
        assert w==v
        cycles.append(path)
    return owner,cycles

def construct(d,pad):
    assert d>=3 and d%2==1
    k=d-1
    left,lc=parity_cycles(d,0); right,rc=parity_cycles(d,1)
    assert len(lc)==len(rc)
    adj=defaultdict(dict)
    for v,i in left.items(): adj[i][right[v]]=v
    match={}
    def aug(start):
        # BFS alternating paths; avoids recursion limits at composite d.
        from collections import deque
        q=deque([start]); seen={start}; pred={}
        while q:
            i=q.popleft()
            for j,v in adj[i].items():
                if j in pred: continue
                pred[j]=(i,v)
                if j not in match:
                    while True:
                        i,v=pred[j]
                        old=leftmatch.get(i)
                        match[j]=(i,v); leftmatch[i]=j
                        if old is None: return True
                        j=old
                ni=match[j][0]
                if ni not in seen: seen.add(ni);q.append(ni)
        return False
    leftmatch={}
    assert all(aug(i) for i in range(len(lc)))
    anchors={v for _,v in match.values()}
    assert len(anchors)==len(lc)
    assert len({left[v] for v in anchors})==len(lc)
    assert len({right[v] for v in anchors})==len(rc)
    comp=str.maketrans('AC','CA')
    mask=next(v for v in left if v not in anchors and v.translate(comp) not in anchors)
    def marker(v):
        return ''.join('GT'[a!=b] for a,b in zip(v,mask))
    assert all(marker(v) not in ('G'*k,'T'*k) for v in anchors)
    marker_seq=debruijn('GT',k)
    common=Counter(counts(marker_seq,d))
    marker_vertices=set(counts(marker_seq,k))
    assert len(marker_vertices)==2**k
    assert 'T'*d not in common
    # Disjointness and exact tree-of-cycles certificate.
    mixed=set()
    for v in sorted(anchors):
        path=marker(v)+v+marker(v)
        vv=[path[i:i+k] for i in range(2*k)]
        assert len(vv)==len(set(vv))==2*k
        assert vv[0]==marker(v) and vv[k]==v
        internal=set(vv)-{v,marker(v)}
        assert not internal & mixed
        assert not internal & marker_vertices
        assert not internal & set(left)
        mixed.update(internal)
        common.update(path[i:i+d] for i in range(2*k))
    assert all(c==1 for c in common.values())
    if pad: common['T'*d]=pad
    cs=[]
    for p in (0,1):
        c=common+Counter({''.join(x):1 for x in product('AC',repeat=d) if x.count('C')%2==p})
        assert min(c.values())==1 and len(c)>0
        assert sum(c.values())==2**d+2*k*len(lc)+pad
        s=spelling(c)
        assert primitive(s) if len(s)<500 else True
        if d<=5: assert primitive_singleton(c)
        cs.append((s,c))
    diff=cs[0][1].copy(); diff.subtract(cs[1][1]); diff={w:x for w,x in diff.items() if x}
    assert diff=={''.join(x):(-1)**x.count('C') for x in product('AC',repeat=d)}
    for j in range(d):
        marg=Counter()
        for w,x in diff.items():marg[w[:j]+w[j+1:]]+=x
        assert not any(marg.values())
    return cs,diff

def encode(s,a):
    return ''.join(x+'G'*(a-2)+'T' for x in s)
def stretch(cs,d,diff,a):
    L=a*(d-1)+1
    expanded=[]
    for s,c in cs:
        ss=encode(s,a)
        cc=Counter(counts(ss,L))
        # Each phase has its uniquely identifiable marker constraints.
        def phase(w):
            phases=[]
            for r in range(a):
                if all((i+r)%a==0 or x==('T' if (i+r)%a==a-1 else 'G')
                       for i,x in enumerate(w)): phases.append(r)
            assert len(phases)==1,(a,w,phases)
            return phases[0]
        for w in cc:
            r=phase(w[:-1])
            assert phase(w[1:])==(r+1)%a
            if r==0:
                assert cc[w]==c[w[::a]]
            else:
                v=w[a-r::a]
                assert len(v)==d-1
                assert cc[w]==sum(c.get(v+x,0) for x in 'ACGT')
        assert min(cc.values())==1
        assert sum(cc.values())==len(ss)==a*len(s)
        assert Counter(counts(spelling(cc),L))==cc
        if d==3 and a==3: assert primitive_singleton(cc)
        expanded.append(cc)
    ed=expanded[0].copy();ed.subtract(expanded[1]);ed={w:x for w,x in ed.items() if x}
    target={encode(w,a)[:L]:x for w,x in diff.items()}
    assert ed==target
    for j in range(d):
        marg=Counter()
        for w,x in ed.items():
            v=w[::a];marg[v[:j]+v[j+1:]]+=x
        assert not any(marg.values())
    print('STRETCH',d,a,'L',L,'G',sum(expanded[0].values()),'PASS',flush=True)

def endpoint(L):
    s=debruijn('ACG',L-1)
    c=Counter(counts(s,L));P=3**(L-1)
    assert len(c)==P and 'A'*L not in c
    mincomp=P
    for y in product('ACGT',repeat=L):
        q=sum(all(a!=b for a,b in zip(w,y)) for w in c)
        mincomp=min(mincomp,q)
        assert q>=2**(L-2)
    for m in (1,2,5):
        cs=Counter({w:m for w in c});cs['A'*L]=1
        assert primitive_singleton(cs)
        assert len(spelling(cs))==m*P+1
    print('MAXIMAL NOISE',L,'P',P,'minimum compatible edges',mincomp,'PASS',flush=True)

if __name__=='__main__':
    for d,pad in [(3,0),(3,11),(5,7),(7,2),(9,37),(11,3),(15,5)]:
        cs,diff=construct(d,pad)
        print('PARITY',d,'padding',pad,'G',len(cs[0][0]),'PASS',flush=True)
        if d<=9: stretch(cs,d,diff,3 if d<=5 else 7)
    for L in (2,3,4,5): endpoint(L)
