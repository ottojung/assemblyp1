#!/usr/bin/env python3
"""Independent bounded checks for the #517 exact error research reference."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod, factorial
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from algorithms.exact_ml_error import (
    canonical, necklaces, spectrum, genome_problem, strict_error_bounds,
    support_union_probability, clean_unit_spectrum_error, coupon_failure,
    coverage_failure, clean_exchange_relaxation, clean_exchange_pair_probability)


def brute_ordered(p,qs,n,intersection=False):
    total=0
    for t in product(range(len(p)),repeat=n):
        a=prod(p[i] for i in t)
        predicates=(prod(q[i] for i in t)>=a for q in qs)
        if (all if intersection else any)(predicates):
            total+=a
    return F(total,sum(p)**n)


def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for x in range(n+1):
            for xs in comps(n-x,k-1):
                yield (x,)+xs


def brute_hist(p,qs,n):
    total=0
    for x in comps(n,len(p)):
        a=prod(v**i for v,i in zip(p,x))
        if any(prod(v**i for v,i in zip(q,x))>=a for q in qs):
            total+=a*(factorial(n)//prod(factorial(i) for i in x))
    return F(total,sum(p)**n)


def check_bounds(p,qs,n,oracle,intersection=False):
    prev=(F(0),F(1))
    for budget in (0,1,4,20,None):
        z=strict_error_bounds(p,qs,n,node_budget=budget,intersection=intersection)
        assert prev[0]<=z.lower<=oracle<=z.upper<=prev[1], (p,qs,n,z,oracle,prev)
        prev=z.lower,z.upper
    assert z.exact and z.lower==oracle
    assert strict_error_bounds(p,qs,n,dominance=False,intersection=intersection).lower==oracle


def check_generic():
    rng=Random(517); cases=0
    for _ in range(180):
        p=tuple(rng.randrange(1,5) for _ in range(rng.randrange(1,5)))
        possible=list(comps(sum(p),len(p)+1))
        qs=[tuple(rng.choice(possible)[:-1]) for _ in range(rng.randrange(0,5))]
        n=rng.randrange(0,6)
        for inter in [False,True]:
            z=brute_ordered(p,qs,n,inter)
            check_bounds(p,qs,n,z,inter)
            cases+=1
    print('generic rational finite family',cases,'PASS',flush=True)


def check_necklaces():
    cases=0
    for alpha,max_g in [('AC',8),('ACG',6),('ACGT',5)]:
        for g in range(1,max_g+1):
            got=list(necklaces(alpha,g))
            exp={canonical(''.join(s)) for s in product(alpha,repeat=g)}
            assert set(got)==exp and len(got)==len(exp)
            cases+=1
    print('necklace enumerator',cases,'PASS',flush=True)


def check_clean():
    cases=unit=ident=0
    for alpha,max_g in [('AC',6),('ACGT',4)]:
        for g in range(2,max_g+1):
            for s in necklaces(alpha,g):
                for l in range(2,g+1):
                    p=genome_problem(s,l,alphabet=alpha)
                    for n in range(1,5):
                        z=brute_ordered(p.p,p.q,n)
                        got=strict_error_bounds(p.p,p.q,n)
                        assert got.exact and got.lower==z,(s,l,n,got,z)
                        if p.p not in p.q:
                            ident+=1
                            rel=strict_error_bounds(p.p,clean_exchange_relaxation(p.p),n)
                            assert z<=rel.lower and rel.exact,(s,l,n,z,rel)
                        if all(x==1 for x in p.p):
                            unit+=1
                            assert clean_unit_spectrum_error(p.p,p.q,n)==z
                            assert coverage_failure(g,l,n)<=z
                            if p.p not in p.q:
                                assert z<=coupon_failure(g,n)
                        if l==g:
                            assert z==0
                        cases+=1
    print('clean all-necklace cases',cases,'unit',unit,'identifiable',ident,'PASS',flush=True)


def check_coverage():
    cases=0
    for g in range(1,8):
        for l in range(1,g+1):
            for n in range(0,6):
                num=0
                for starts in product(range(g),repeat=n):
                    covered={(i+j)%g for i in starts for j in range(l)}
                    num+=len(covered)<g
                assert coverage_failure(g,l,n)==F(num,g**n)
                if l==1:
                    assert coverage_failure(g,l,n)==coupon_failure(g,n)
                cases+=1
    print('coverage exact enumeration',cases,'PASS',flush=True)


def check_exchange():
    cases=0
    for g in range(1,8):
        for m in range(1,min(4,g)+1):
            for p in comps(g,m):
                if min(p)==0: continue
                for outside in [False,True]:
                    full=[c[:m] for c in comps(g,m+int(outside)) if c[:m]!=p]
                    moves=list(clean_exchange_relaxation(p,outside=outside))
                    for n in range(0,6):
                        z=brute_hist(p,full,n)
                        assert strict_error_bounds(p,moves,n).lower==z,(g,p,outside,n,z)
                        for i in range(m):
                            for j in [k for k in range(m) if k!=i]+([None] if outside else []):
                                q=list(p);q[i]-=1
                                if j is not None:q[j]+=1
                                assert clean_exchange_pair_probability(p,i,j,n)==brute_hist(p,[q],n)
                        cases+=1
    print('integer-simplex exchange equivalence',cases,'PASS',flush=True)


def clean_examples():
    p=genome_problem('ACGT',2)
    for n in [1,2,3,4,8,16,64,1000]:
        z=clean_unit_spectrum_error(p.p,p.q,n)
        assert z==4*F(1,2)**n-4*F(1,4)**n
        assert z==coverage_failure(4,2,n)
    p=genome_problem('ACAC',2)
    for n in (1,2,4,8,20):
        assert strict_error_bounds(p.p,p.q,n).lower==0
    p=genome_problem('AACCGG',2)
    print('clean AACCGG L=2 complete:',len(p.q),'candidates',flush=True)
    for n in [1,2,4,8,16,32]:
        z=strict_error_bounds(p.p,p.q,n,node_budget=10_000)
        print('  n',n,'interval',float(z.lower),float(z.upper),'expanded',z.expanded,'exact',z.exact,flush=True)
    p=genome_problem('AAACCACC',3)
    print('clean AAACCACC L=3 complete:',len(p.q),'candidates',flush=True)
    for n in [1,2,4,8,12,20]:
        z=strict_error_bounds(p.p,p.q,n,node_budget=5_000)
        print('  n',n,'interval',float(z.lower),float(z.upper),'expanded',z.expanded,'exact',z.exact,flush=True)


if __name__=='__main__':
    check_generic();check_necklaces();check_clean();check_coverage();check_exchange();clean_examples()
