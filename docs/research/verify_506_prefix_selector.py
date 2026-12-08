#!/usr/bin/env python3
"""Toy exact-risk check for #506 finite-list selector (not production estimator).

Replace Monte Carlo risk and Hellinger estimation by exhaustive Bernoulli
calculations so the decision logic can be checked cheaply. Floating arithmetic
is used only in this bounded demonstration. The research theorem specifies
exact/controlled rational arithmetic and simulation rather than enumeration.
"""
from math import comb, log, sqrt, exp

def law(p,m):
    return [comb(m,j)*p**j*(1-p)**(m-j) for j in range(m+1)]

def approximate_minimax(ps,m,alpha=.02,rounds=1500):
    k=len(ps)
    table=[law(p,m) for p in ps]
    weights=[1.]*k
    sums=[0.]*k
    for _ in range(rounds):
        decisions=[max(range(k),key=lambda i:weights[i]*table[i][j])
                   for j in range(m+1)]
        risk=[sum(table[i][j] for j in range(m+1) if decisions[j]!=i)
              for i in range(k)]
        for i in range(k):
            sums[i]+=risk[i]
            weights[i]*=1+alpha*risk[i]
        mx=max(weights)
        weights=[w/mx for w in weights]
    return [s/rounds for s in sums]

def hellinger(p,q):
    return 1-sqrt(p*q)-sqrt((1-p)*(1-q))

if __name__=='__main__':
    # Length-ordered hypotheses. First two easy; third nearly duplicates second.
    ps=[.15,.85,.85001,.98]
    delta=1/8
    m=80
    selected=0
    for k in range(1,len(ps)+1):
        risks=approximate_minimax(ps[:k],m)
        print('moderate confidence prefix',k,'risks',risks)
        if max(risks)<=delta/2:
            selected=k
    assert selected==2
    # No real upper-bound input: longest certified prefix excludes near duplicate.
    print('moderate selected',selected)
    t=20
    m=100000
    tau=4*t/m
    selected=0
    for k in range(1,len(ps)+1):
        distances=[hellinger(ps[i],ps[j]) for j in range(k) for i in range(j)]
        if all(v>=2*tau for v in distances):
            selected=k
    assert selected==2
    print('high confidence selected',selected,'threshold',2*tau)
    assert selected*exp(-1.5*m*tau)<=2**(-t)/8
    print('ALL TOY CHECKS PASS')
