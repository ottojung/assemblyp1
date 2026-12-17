#!/usr/bin/env python3
"""Independent rational-channel and overlap-aware risk checks for #517."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from algorithms.exact_ml_error import (necklaces,genome_problem,strict_error_bounds,
    pairwise_family_bounds,joint_moment_upper,quantized_pair_bounds)
from verify_exact_ml_error_517 import brute_ordered,brute_hist,comps


def independent_law(s,l,e):
    # Sum independently over starts, using exact Fraction channel entries.
    return {''.join(y):sum((prod(1-e if s[(i+j)%len(s)]==b else e/3
                        for j,b in enumerate(y)) for i in range(len(s))),F(0))/len(s)
            for y in product('ACGT',repeat=l)}


def check_noisy():
    cases=0
    for g in [2,3]:
        for s in necklaces('ACGT',g):
            for l in range(2,g+1):
                for e in [F(0),F(1,100),F(1,4),F(3,4),F(1)]:
                    p=genome_problem(s,l,e)
                    d=sum(p.p)
                    law=independent_law(s,l,e)
                    assert p.words==tuple(sorted(w for w,v in law.items() if v))
                    assert tuple(F(w,d) for w in p.p)==tuple(law[w] for w in p.words)
                    for q,t in zip(p.q,p.candidates):
                        qlaw=independent_law(t,l,e)
                        assert tuple(F(w,d) for w in q)==tuple(qlaw[w] for w in p.words)
                    for n in [1,2]:
                        z=brute_hist(p.p,p.q,n)
                        got=strict_error_bounds(p.p,p.q,n)
                        assert got.exact and got.lower==z,(s,l,e,n,got,z)
                        if e==0 and g==l:assert z==0
                        if e==F(3,4):assert z==1
                        if 0<e<1:assert z>0
                        cases+=1
        print('noisy length',g,'cumulative',cases,'PASS',flush=True)
    print('all exact noisy channel/risk cases',cases,'PASS',flush=True)


def check_overlap():
    rng=Random(517);cases=0;improved_lo=improved_hi=0
    for _ in range(100):
        p=tuple(rng.randrange(1,6) for _ in range(rng.randrange(2,5)))
        qq=list(comps(sum(p),len(p)+1))
        qs=[rng.choice(qq)[:-1] for _ in range(rng.randrange(2,7))]
        n=rng.randrange(1,7);z=brute_hist(p,qs,n)
        b=pairwise_family_bounds(p,qs,n,refine_pairs=6,pair_budget=10,
                      intersection_candidates=6,intersection_budget=10,resolution=4,bits=24)
        assert b.pairwise_lower<=b.lower<=z<=b.upper<=b.pairwise_upper
        improved_lo+=b.lower>b.pairwise_lower;improved_hi+=b.upper<b.pairwise_upper
        both=qs[:2]
        exact=brute_ordered(p,both,n,True)
        for ts in [[F(0),F(0)],[F(1,2),F(1,2)],[F(1,3),F(2,3)],[F(1),F(0)]]:
            assert exact<=joint_moment_upper(p,both,n,ts,bits=24)
        cases+=1
    print('overlap-aware bounds',cases,'strict lower improvements',improved_lo,'strict upper improvements',improved_hi,'PASS',flush=True)


def noisy_examples():
    for e in [F(1,100),F(1,10),F(1,4),F(1,2),F(3,4),F(1)]:
        p=genome_problem('AC',2,e)
        for n in [1,2,4,8]:
            z=strict_error_bounds(p.p,p.q,n,node_budget=25_000)
            b=pairwise_family_bounds(p.p,p.q,n,refine_pairs=16,pair_budget=100,
                    intersection_candidates=6,intersection_budget=100,resolution=8)
            lo=max(z.lower,b.lower);hi=min(z.upper,b.upper)
            assert lo<=hi
            print('AC L=2 eps',e,'n',n,'exact',z.exact,'interval',float(lo),float(hi),
                  'pair',float(b.lower),float(b.upper),'nodes',z.expanded,flush=True)
    p=genome_problem('AACCGG',2,F(1,100))
    for n in [8,16,32,64]:
        z=pairwise_family_bounds(p.p,p.q,n,refine_pairs=8,pair_budget=40,
                      intersection_candidates=4,intersection_budget=40,resolution=8,dominance=False)
        print('AACCGG L2 noise=1% n',n,'interval',float(z.lower),float(z.upper),
              'pairwise',float(z.pairwise_lower),float(z.pairwise_upper),flush=True)

if __name__=='__main__':check_noisy();check_overlap();noisy_examples()
