#!/usr/bin/env python3
"""Exact small-case census and synthetic large-genome certificate."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
from labelled_single_mutation_risk import (site_given_coverage,site_probability,
    single_family_bounds,alignment_error_bound)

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
    for n in [500,1000,1500,2000,5000]:
        b=single_family_bounds(10000,150,n,83,F(1,100),cap=120)
        print("n",n,"marginal single-mutation family",
              float(b.lower),float(b.upper),"one-site",
              float(b.site.strict_lower),float(b.site.tie_upper),
              "intersection bound",float(b.pair_intersection_upper),
              "radius",b.alignment_radius,"bad",float(b.alignment_error))

if __name__=="__main__":
    main()
