#!/usr/bin/env python3
"""Exact bounded checks of fixed-L pointwise accumulation and detours.

Uses exclusion-channel support masks, not numerical noisy probabilities.
Enumerates nonbranching cycles in bounded genome censuses, constructs
allowed detours when possible, and independently validates edited spectra.
"""
from collections import Counter, defaultdict, deque
from itertools import product
from functools import lru_cache
from verify_unknown_length_structure import counts, primitive, rotations
from verify_506_compressed_cactus import compressed_singleton
from verify_506_clean_sharp import primitive_singleton, spelling

ALPH = "ACGT"

@lru_cache(None)
def exclusion_data(L):
    W = tuple("".join(x) for x in product(ALPH, repeat=L))
    index = {w:i for i,w in enumerate(W)}
    masks = {}
    for w in W:
        mask = 0
        for y in product(*(tuple(c for c in ALPH if c != a) for a in w)):
            mask |= 1 << index["".join(y)]
        masks[w] = mask
    return W,masks

def allowed_exclusion(c,L):
    W,masks = exclusion_data(L)
    mask=0
    for w in c:mask |= masks[w]
    return {w for w in W if masks[w] & ~mask == 0},mask

def detour(c,allowed):
    vertices={w[:-1] for w in c}
    O=defaultdict(list)
    for w in sorted(allowed):O[w[:-1]].append(w)
    for v in sorted(vertices):
        for w in O[v]:
            if w in c:continue
            u=w[1:]
            if u in vertices:return [w]
            q=deque([u]);pred={u:None};hit=None
            while q and hit is None:
                a=q.popleft()
                for e in O[a]:
                    b=e[1:]
                    if b in vertices:hit=(a,e);break
                    if b not in pred:pred[b]=(a,e);q.append(b)
            if hit:
                a,e=hit;path=[e]
                while a!=u:
                    a,e=pred[a];path.append(e)
                return [w]+path[::-1]
    return None

def repeat_with_detour(c,P,m):
    assert P and P[0] not in c
    v=P[0][:-1];w=P[-1][1:]
    successor={e[:-1]:e for e in c}
    assert len(successor)==len(c)
    D=Counter({e:m*x for e,x in c.items()})
    D.update(P)
    while w!=v:
        e=successor[w]
        D[e]+=1
        w=e[1:]
    assert D[P[0]]==1
    assert len({e[:-1] for e in D if e!=P[0]})==len(D)-1
    return D

def check(s,L,stats,examples):
    c=counts(s,L)
    if len({w[:-1] for w in c})!=len(c):return
    assert all(x==1 for x in c.values()) and compressed_singleton(c)
    W,masks=exclusion_data(L)
    A,qmask=allowed_exclusion(c,L)
    assert set(c)<=A
    for name,allowed in (("clean",set(c)),("interior",set(W)),("exclusion",A)):
        P=detour(c,allowed)
        if name=="clean":assert P is None
        if name=="interior":assert P is not None
        stats[name+("_accum" if P else "_isolated")]+=1
        if name=="exclusion":
            examples.setdefault((L,bool(P)),s)
        if not P:continue
        for m in (1,2,5):
            D=repeat_with_detour(c,P,m)
            assert compressed_singleton(D)
            assert set(D)<=allowed
            if name=="exclusion":
                mm=0
                for e in D:mm |= masks[e]
                assert mm==qmask
            stats["constructed"]+=1
            if stats["constructed"]%97==0:
                assert primitive_singleton(D) and primitive(spelling(D))
                stats["independent_BEST"]+=1
    stats["nonbranching"]+=1

def census():
    examples={};totals=Counter()
    for L in (2,3,4,5):
        stats=Counter()
        for alphabet,N in (("AC",13),("ACGT",7)):
            for G in range(L,N+1):
                for x in product(alphabet,repeat=G):
                    s="".join(x)
                    if s!=min(rotations(s)) or not primitive(s):continue
                    check(s,L,stats,examples)
        print("FIXED L",L,dict(stats),flush=True)
        totals.update(stats)
    print("TOTAL",dict(totals),"exclusion examples",examples,"PASS",flush=True)
    # Explicit L=2 contrast.
    for s,expected in (("AC",False),("ACG",True)):
        c=counts(s,2)
        A,mask=allowed_exclusion(c,2)
        assert bool(detour(c,A))==expected
        print("L2",s,"allowed",sorted(A),"detour",detour(c,A),flush=True)

if __name__=="__main__":
    census()
