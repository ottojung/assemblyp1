#!/usr/bin/env python3
"""Exhaustive small-L exclusion-law check for the two-marker background."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

def spectrum(s,L):
    return Counter((s+s)[i:i+L] for i in range(len(s)))
def compatible(w,y):
    return all(a!=b for a,b in zip(w,y))
def word(L,m):
    W='C'+'A'*(L-1)+'G'+'A'*(L-2)
    return W[:L]+'A'+W[L:]+W*(m-1)
checked=0
for L in range(2,10):
    W='C'+'A'*(L-1)+'G'+'A'*(L-2)
    P=len(W)
    assert P==2*L-1
    assert len(spectrum(W,L-1))==P
    c=spectrum(W,L)
    assert len(c)==P and 'A'*L not in c
    for m in (1,2,5):
        S=word(L,m)
        assert spectrum(S,L)==Counter({w:m for w in c})+Counter({'A'*L:1})
        assert len(S)==m*P+1
        assert gcd(*spectrum(S,L).values())==1
    # q0(y)=a/(P*3^L), q1(y)=b/3^L.
    chi=F(0)
    mingap=P
    for y in map(''.join,product('ACGT',repeat=L)):
        a=sum(compatible(w,y) for w in c)
        b=int('A' not in y)
        assert P*b<=5*a,(L,y,a,b)
        if b: mingap=min(mingap,a)
        if a: chi+=F((P*b-a)**2,P*a*3**L)
        for m in (1,2):
            g=m*P+1
            S=word(L,m)
            cg=spectrum(S,L)
            exact=sum(k*compatible(w,y) for w,k in cg.items())
            assert exact==m*a+b
        checked+=1
    assert chi<=4
    print('L',L,'P',P,'min compatible background',mingap,'chi-square',float(chi),flush=True)
print('PASS',checked,'output laws, domination and exact mixture')
