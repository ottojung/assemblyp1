"""Exact bounded checks of the pair-only length-certificate counterexample."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd
import sys

def windows(w,L):
    assert 1<=L<=len(w)
    return [(w+w)[i:i+L] for i in range(len(w))]

def canonical(w):
    return min(w[i:]+w[:i] for i in range(len(w)))

def primitive(w):
    return len(set(w[i:]+w[:i] for i in range(len(w))))==len(w)

def stretch(w,k):
    return ''.join(a*k for a in w)

def count_pair(w,a,b,d):
    return sum(w[i]==a and w[(i+d)%len(w)]==b for i in range(len(w)))

def max_run(w):
    assert len(set(w))>1
    return max(next(j for j in range(1,len(w)) if w[(i+j)%len(w)]!=w[i])
               for i in range(len(w)))

def necklace_fibres(h,L):
    out=defaultdict(set)
    for chars in product('01',repeat=h):
        w=''.join(chars)
        if canonical(w)==w:
            out[tuple(sorted(windows(w,L)))].add(w)
    return out

def singleton_euler(w,L,cap=1_000_000):
    """Enumerate edge-type Euler circuits starting with a unique edge."""
    counts=Counter(windows(w,L))
    edge=next(x for x,c in counts.items() if c==1)
    root=edge[:-1]
    adj=defaultdict(list)
    for x in counts: adj[x[:-1]].append(x)
    counts[edge]-=1
    trail=[edge]
    outputs=set(); states=0
    def walk(v):
        nonlocal states
        states+=1
        assert states<=cap
        if len(trail)==len(w):
            if v==root:
                spelling=''.join(x[0] for x in trail)
                assert Counter(windows(spelling,L))==Counter(windows(w,L))
                outputs.add(canonical(spelling))
            return
        for x in adj[v]:
            if counts[x]:
                counts[x]-=1; trail.append(x)
                walk(x[1:])
                trail.pop(); counts[x]+=1
    walk(edge[1:])
    assert outputs=={canonical(w)},(w,L,outputs)
    return states

def check_base():
    S,T='0001011','00001100101011'
    for w,expected in ((S,[3,1,1,1,1]),(T,[6,2,2,2,2])):
        assert primitive(w) and max_run(w)<=4
        assert [count_pair(w,'1','1',d) for d in range(5)]==expected
        fibres=necklace_fibres(len(w),5)
        assert fibres[tuple(sorted(windows(w,5)))]=={canonical(w)}
    return S,T

def check_stretched(S,T):
    identities=0; pairs=0; states=0; triples=0
    for k in range(1,81):
        A,B=stretch(S,k),stretch(T,k)
        L=4*k+1
        assert primitive(A) and primitive(B)
        for a,b in product('01',repeat=2):
            for t in range(L):
                d,r=divmod(t,k)
                for w,v in ((S,A),(T,B)):
                    assert count_pair(v,a,b,t)==(k-r)*count_pair(w,a,b,d)+r*count_pair(w,a,b,d+1)
                    identities+=1
                assert count_pair(B,a,b,t)==2*count_pair(A,a,b,t)
                pairs+=1
        p,q=[Fraction(sum(w[i]==w[(i+k)%len(w)]==w[(i+4*k)%len(w)]=='0'
                          for i in range(len(w))),len(w)) for w in (A,B)]
        assert (p,q)==(Fraction(1,7),Fraction(1,14))
        triples+=1
        if k<=24:
            states+=singleton_euler(A,L)+singleton_euler(B,L)
    return identities,pairs,triples,states

def check_lemma_small():
    cases=0; states=0
    for h in range(2,9):
        for ell in range(2,h+1):
            for fibre in necklace_fibres(h,ell).values():
                if len(fibre)!=1:continue
                w,=fibre
                if not primitive(w) or max_run(w)>ell-1:continue
                for k in (2,3):
                    v=stretch(w,k)
                    assert primitive(v)
                    states+=singleton_euler(v,k*(ell-1)+1)
                    cases+=1
    return cases,states

if __name__=='__main__':
    S,T=check_base()
    print('base singleton fibres and exact pair counts: OK',flush=True)
    print('stretch identities, pair equalities, triple differences, Euler states:',check_stretched(S,T),flush=True)
    print('small stretch-lemma cases and Euler states:',check_lemma_small(),flush=True)
