#!/usr/bin/env python3
"""Independent exact small-instance certificates for issue #517."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod

DNA = "ACGT"

def necklaces(g):
    for chars in product(DNA, repeat=g):
        s = "".join(chars)
        if all(s <= s[i:]+s[:i] for i in range(g)):
            yield s

def spectrum(s, L):
    return Counter("".join(s[(i+j)%len(s)] for j in range(L))
                   for i in range(len(s)))

def law(s,L,e,words):
    return tuple(sum((prod(1-e if s[(i+j)%len(s)]==b else e/3
                     for j,b in enumerate(w)) for i in range(len(s))),F(0))/len(s)
                 for w in words)

def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):
                yield (i,)+rest

def risk(p,qs,n):
    result=F(0)
    for x in compositions(n,len(p)):
        c,r=1,n
        for i in x:
            c*=comb(r,i); r-=i
        a=prod(v**i for v,i in zip(p,x))
        if any(prod(v**i for v,i in zip(q,x))>=a for q in qs):
            result+=c*a
    return result

def clean_problem(s,L):
    c=spectrum(s,L)
    words=sorted(c)
    p=tuple(F(c[w],len(s)) for w in words)
    qs=set(tuple(F(spectrum(t,L)[w],len(s)) for w in words)
           for t in necklaces(len(s)) if t!=s)
    return p,qs

def polynomial(s,w):
    m=[sum(x==y for x,y in zip(t,w)) for t in (s,s[::-1])]
    return tuple(sum(comb(i,k) for i in m if i>=k) for k in range(3))

def mul(a,b):
    return tuple(sum(a[i]*b[k-i] for i in range(len(a)) if 0<=k-i<len(b))
                 for k in range(len(a)+len(b)-1))

def dominates(a,b,strict=False):
    d=[x-y for x,y in zip(a,b)]
    return min(d)>=0 and (not strict or max(d)>0)

def main():
    p,qs=clean_problem("ACGT",2)
    for n in range(1,13):
        assert risk(p,qs,n)==4*F(1,2)**n-4*F(1,4)**n
    p,qs=clean_problem("AAAAC",2)
    for n in range(1,41):
        z=F(3,5)**n+sum(comb(n,k)*F(3,5)**k*F(2,5)**(n-k)
                        for k in range(n+1) if 6**k<=2**n)
        assert risk(p,qs,n)==z
    assert risk(p,qs,2)==F(13,25) and risk(p,qs,3)==F(71,125)
    print("Clean exact-risk examples PASS")
    words=["".join(w) for w in product(DNA,repeat=2)]
    Q=[s for s in necklaces(2) if s!="AC"]
    good={"AC","CA"}
    for w in words:
        a=polynomial("AC",w)
        if w in good:
            assert all(dominates(a,polynomial(d,w),True) for d in Q)
        else:
            assert any(dominates(polynomial(d,w),a) for d in Q)
    bad=0
    for y,z in product(words,repeat=2):
        a=mul(polynomial("AC",y),polynomial("AC",z))
        bs=[mul(polynomial(d,y),polynomial(d,z)) for d in Q]
        if y in good and z in good:
            assert all(dominates(a,b,True) for b in bs)
        else:
            assert any(dominates(b,a) for b in bs)
            bad+=1
    assert bad==252
    for e in [F(1,1000),F(1,10),F(2,5),F(749,1000)]:
        p=law("AC",2,e,words)
        qs=[law(d,2,e,words) for d in Q]
        f=2*e-F(10,9)*e*e
        assert risk(p,qs,1)==f
        assert risk(p,qs,2)==1-(1-f)**2>f
    print("Noisy polynomial certificate and rational examples PASS")

if __name__=="__main__":
    main()
