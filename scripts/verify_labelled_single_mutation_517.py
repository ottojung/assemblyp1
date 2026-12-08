#!/usr/bin/env python3
"""Exact small-case census and synthetic large-genome certificate."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
from labelled_single_mutation_risk import (site_given_coverage,site_probability,
    single_family_bounds,alignment_error_bound)
from noisy_separated_read_exponent import channel_affinity

def main():
    count=0
    for e in [F(1,100),F(1,10),F(2,5)]:
        s,t=site_given_coverage(6,e)
        for c in range(7):
            lo=hi=F(0)
            for y in product(range(4),repeat=c):
                a=[y.count(i) for i in range(4)]
                p=(1-e)**a[0]*(e/3)**(c-a[0])
                if max(a[1:])>a[0]: lo+=p
                if max(a[1:])>=a[0]: hi+=p
            assert (lo,hi)==(s[c],t[c])
            count+=1
    print("Exact site census",count,"PASS")
    # Independently convolve the exact two-site score law to check the
    # strict-intersection factor 1/(4K), including overlapping reads.
    checks=0
    for e in [F(1,100),F(1,10),F(2,5)]:
        K=3*(1-e)/e
        rho=channel_affinity(e,bits=48)[1]
        score={-1:1-e,0:2*e/3,1:e/3}
        for G in range(3,8):
            for L in range(1,G):
                for v in range(max(0,2*L-G),L):
                    step=defaultdict(F)
                    step[0,0]+=F(G-2*L+v,G)
                    for x,px in score.items():
                        step[x,0]+=F(L-v,G)*px
                        step[0,x]+=F(L-v,G)*px
                        for y,py in score.items():
                            step[x,y]+=F(v,G)*px*py
                    law={(0,0):F(1)}
                    b=1-F(2*L,G)*(1-rho)+F(v,G)*(1-rho)**2
                    for n in range(1,6):
                        nxt=defaultdict(F)
                        for (x,y),p in law.items():
                            for (a,c),q in step.items():
                                nxt[x+a,y+c]+=p*q
                        law=nxt
                        assert sum(law.values())==1
                        strict=sum(p for (x,y),p in law.items() if x>0 and y>0)
                        ties=sum(p for (x,y),p in law.items() if x>=0 and y>=0)
                        assert strict<=b**n/(4*K)
                        assert ties<=b**n
                        checks+=1
    print("Exact two-site intersection census",checks,"PASS",flush=True)
    checks=0
    for e in [F(1,100),F(1,10),F(2,5)]:
        for G,L in [(4,1),(4,3),(4,4)]:
            for n in range(1,9):
                exact=site_probability(G,L,n,e,cap=n)
                for c in range(n):
                    b=site_probability(G,L,n,e,cap=c)
                    assert b.strict_lower<=exact.strict_lower<=b.strict_upper
                    assert b.tie_lower<=exact.tie_lower<=b.tie_upper
                    checks+=1
    print("Certified coverage truncation census",checks,"PASS",flush=True)
    for n in [500,1000,1500,2000,5000]:
        b=single_family_bounds(10000,150,n,83,F(1,100),cap=120)
        print("n",n,"marginal single-mutation family",
              float(b.lower),float(b.upper),"one-site",
              float(b.site.strict_lower),float(b.site.tie_upper),
              "intersection bound",float(b.pair_intersection_upper),
              "radius",b.alignment_radius,"bad",float(b.alignment_error))

if __name__=="__main__":
    main()
