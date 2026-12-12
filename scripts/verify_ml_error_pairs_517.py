#!/usr/bin/env python3
"""Check exact rational score grids, moment rounding and product convolutions."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from algorithms.exact_ml_error import (quantized_pair_bounds, exact_product_pair_probability,
    exact_lattice_pair_probability, certified_moment_upper, pair_chernoff_upper,
    _packed_score_tail, _floor_log)


def brute(p,q,n):
    num=tie=0
    for t in product(range(len(p)),repeat=n):
        a,b=prod(p[i] for i in t),prod(q[i] for i in t)
        num+=a*(b>=a);tie+=a*(b==a)
    return F(num,sum(p)**n),F(tie,sum(p)**n)


def check_pack():
    rng=Random(42)
    for _ in range(600):
        w=Counter({i:rng.randrange(1,9) for i in rng.sample(range(-8,9),rng.randrange(1,7))})
        n=rng.randrange(1,6);d=sum(w.values())+rng.randrange(0,5)
        k=rng.randrange(-10,11)
        z=sum(prod(w[i] for i in t) for t in product(w,repeat=n) if sum(t)>=k)
        assert _packed_score_tail(w,n,k,d,1_000_000)==z
    for base in [F(2),F(3,2),F(6,5)]:
        for a in range(1,12):
            for b in range(1,12):
                k,eq=_floor_log(F(a,b),base)
                assert base**k<=F(a,b)<base**(k+1)
                assert eq==(base**k==F(a,b))
    print('packed convolution and exact rational log checks PASS',flush=True)


def check_pairs():
    rng=Random(517);cases=aligned=0
    for _ in range(300):
        m=rng.randrange(1,5);p=tuple(rng.randrange(1,6) for _ in range(m))
        q=[0]*m
        for _ in range(rng.randrange(sum(p)+1)):q[rng.randrange(m)]+=1
        n=rng.randrange(0,7)
        z,tie=brute(p,q,n)
        assert exact_product_pair_probability(p,q,n)==z
        assert exact_product_pair_probability(p,q,n,tie_only=True)==tie
        got=exact_lattice_pair_probability(p,q,n)
        if got is not None:
            aligned+=1;assert got==z
        prev=F(0),F(1)
        for res in [1,2,4,8,16,32]:
            lo,hi=quantized_pair_bounds(p,q,n,resolution=res)
            assert prev[0]<=lo<=z<=hi<=prev[1],(p,q,n,res,prev,lo,hi,z)
            prev=lo,hi
        for t in [F(0),F(1,2),F(1),F(3,2),F(2)]:
            assert z<=certified_moment_upper(p,q,n,t,bits=24)
        assert z<=pair_chernoff_upper(p,q,n,bits=24,tilt_denominator=8)
        cases+=1
    print('pairwise exact and certified bounds',cases,'recognized lattice',aligned,'PASS',flush=True)
    # Non-grid-aligned ties require explicit handling.
    p=(3,2);q=(2,3);n=2
    z,tie=brute(p,q,n)
    assert z==F(16,25) and tie==F(12,25)
    lo,hi=quantized_pair_bounds(p,q,n,resolution=128)
    assert lo==F(4,25) and hi==z
    assert exact_lattice_pair_probability(p,q,n)==z
    print('nonaligned tie regression PASS',flush=True)

if __name__=='__main__':check_pack();check_pairs()
