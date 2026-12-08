#!/usr/bin/env python3
"""Bounded independent falsification of issue #506 structural/separation lemmas."""
from collections import Counter, defaultdict
from itertools import product
from math import sqrt
import argparse

def rotations(s):
    return (s[i:]+s[:i] for i in range(len(s)))

def primitive(s):
    return all(s != s[:k]*(len(s)//k) for k in range(1,len(s)) if len(s)%k==0)

def counts(s,l):
    return Counter((s+s)[i:i+l] for i in range(len(s)))

def cycles(c):
    outgoing=defaultdict(list)
    incoming=defaultdict(list)
    for w,n in c.items():
        if n>=2:
            outgoing[w[:-1]].append(w)
            incoming[w[1:]].append(w)
    assert all(len(v)<=1 for v in outgoing.values())
    assert all(len(v)<=1 for v in incoming.values())
    done=set()
    result=[]
    for v in outgoing:
        seen={}
        walk=[]
        while v in outgoing and v not in done and v not in seen:
            seen[v]=len(walk)
            w=outgoing[v][0]
            walk.append(w)
            v=w[1:]
        if v in seen:
            result.append(walk[seen[v]:])
        done.update(seen)
    return result

def test_increment(c,k,l):
    g=sum(c.values())
    delta=sum(k.values())
    h=g+delta
    d=c+k
    assert all(c[w]>=2 for w in k)
    assert set(c)==set(d)
    m=sum(n for w,n in c.items() if not k[w])
    assert m>=1, (c,k)
    assert m>=l-2*delta, (c,k,l,m)
    # Numerical sanity only; exact M inequality above is the relevant proof input.
    h2=sum((sqrt(c[w]/g)-sqrt(d[w]/h))**2 for w in c)/2
    assert h2+1e-15>=l*delta/(32*h**3), (c,k,l,h2)

def census(alphabet,max_g):
    totals=Counter()
    examples=[]
    for g in range(2,max_g+1):
        words=[''.join(s) for s in product(alphabet,repeat=g)]
        necklaces=[s for s in words if s==min(rotations(s))]
        for l in range(2,g+1):
            # Include nonprimitive competitors: singleton is in the FULL fibre.
            fibres=defaultdict(list)
            for s in necklaces:
                c=counts(s,l)
                fibres[tuple(sorted(c.items()))].append(s)
            for data,ss in fibres.items():
                if len(ss)!=1 or not primitive(ss[0]):
                    continue
                c=Counter(dict(data))
                assert min(c.values())==1, (ss[0],l,c)
                totals['primitive_singletons']+=1
                cs=cycles(c)
                totals['heavy_cycles']+=len(cs)
                if cs:
                    totals['heavy_cycle_spectra']+=1
                    if len(examples)<5:
                        examples.append((ss[0],l,cs))
                for cyc in cs:
                    for m in (1,2,3):
                        k=Counter({w:m for w in cyc})
                        test_increment(c,k,l)
                        totals['separations']+=1
                # Also test all pairs of heavy cycles and their sums.
                for i,a in enumerate(cs):
                    for b in cs[i+1:]:
                        k=Counter(a+b)
                        test_increment(c,k,l)
                        totals['separations']+=1
        print('alphabet',alphabet,'G',g,'totals',dict(totals),flush=True)
    print('examples',examples)
    return totals

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--binary-max',type=int,default=16)
    ap.add_argument('--dna-max',type=int,default=7)
    a=ap.parse_args()
    print('FINAL',census('AC',a.binary_max)+census('ACGT',a.dna_max))
