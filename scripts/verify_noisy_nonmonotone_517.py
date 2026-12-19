#!/usr/bin/env python3
"""Exact finite polynomial certificate for a nonmonotone noisy ML example."""
from itertools import product
from math import comb
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from algorithms.exact_ml_error import DNA,necklaces,genome_problem,strict_error_bounds


def poly(s,w):
    # r=1+z=a/b, divide each noisy read probability by b^2/2.
    matches=[sum(a==b for a,b in zip(t,w)) for t in (s,s[::-1])]
    return tuple(sum(comb(m,k) for m in matches if m>=k) for k in range(3))


def mul(a,b):
    return tuple(sum(a[i]*b[k-i] for i in range(len(a)) if 0<=k-i<len(b))
                 for k in range(len(a)+len(b)-1))


def sub(a,b):return tuple(x-y for x,y in zip(a,b))


def main():
    p='AC';true_words={'AC','CA'};W=[''.join(w) for w in product(DNA,repeat=2)]
    Q=[s for s in necklaces(DNA,2) if s!=p]
    for w in W:
        if w in true_words:
            for d in Q:
                diff=sub(poly(p,w),poly(d,w))
                assert min(diff)>=0 and max(diff)>0,(w,d,diff)
        else:
            assert any(min(sub(poly(d,w),poly(p,w)))>=0 for d in Q),w
    count=0
    for y,z in product(W,repeat=2):
        a=mul(poly(p,y),poly(p,z))
        if y in true_words and z in true_words:
            assert all(min(sub(a,mul(poly(d,y),poly(d,z))))>=0 and
                       max(sub(a,mul(poly(d,y),poly(d,z))))>0 for d in Q)
        else:
            assert any(min(sub(mul(poly(d,y),poly(d,z)),a))>=0 for d in Q),(y,z)
            count+=1
    assert count==252
    print('nonmonotone noisy ML: all',count,'bad ordered pairs certified for every 0<epsilon<3/4')
    for e in [F(1,1000),F(1,10),F(2,5),F(749,1000)]:
        prob=genome_problem(p,2,e);f=2*e-F(10,9)*e*e
        assert strict_error_bounds(prob.p,prob.q,1).lower==f
        assert strict_error_bounds(prob.p,prob.q,2).lower==1-(1-f)**2>f
    prob=genome_problem('AAAAC',2)
    for n in range(1,41):
        k=max(k for k in range(n+1) if 6**k<=2**n)
        exact=F(3,5)**n+sum(comb(n,i)*F(3,5)**i*F(2,5)**(n-i) for i in range(k+1))
        assert strict_error_bounds(prob.p,prob.q,n).lower==exact
    assert strict_error_bounds(prob.p,prob.q,2).lower==F(13,25)
    assert strict_error_bounds(prob.p,prob.q,3).lower==F(71,125)
    print('clean nonmonotone all-n formula checked n=1..40; noisy rational grid PASS')

if __name__=='__main__':main()
