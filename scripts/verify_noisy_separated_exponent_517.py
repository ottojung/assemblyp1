#!/usr/bin/env python3
"""Exact rational checks of the separated-read affinity certificate."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log, log1p
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
from noisy_separated_read_exponent import (cluster_affinity_upper,
    minimum_circular_read_distance,sqrt_interval,channel_affinity,
    separated_genome_base_bounds)
from exact_ml_error import spectrum

def distance(x,y):
    return sum(a!=b for a,b in zip(x,y))

def channel(w,words,e):
    return {y:(1-e)**(len(w)-distance(w,y))*(e/3)**distance(w,y) for y in words}

def mix(xs,K,words):
    return {y:sum((K[x][y] for x in xs),F(0))/len(xs) for y in words}

def check():
    rng=Random(517); checks=0
    for L in range(1,5):
        words=["".join(x) for x in product("ACGT",repeat=L)]
        for e in [F(1,100),F(1,10),F(1,2),F(3,4),F(9,10),F(1)]:
            # Precompute only used channel rows.
            K={}
            for _ in range(25):
                g=rng.randint(2,min(7,len(words)))
                p=rng.sample(words,g)
                q=[rng.choice(words) for _ in range(g)]
                h=len(set(p)-set(q))
                if not h: continue
                d=min(distance(x,y) for i,x in enumerate(p) for y in p[:i])
                for x in set(p+q):
                    if x not in K: K[x]=channel(x,words,e)
                P=mix(p,K,words); Q=mix(q,K,words)
                lo=sum(sqrt_interval(P[y]*Q[y])[0] for y in words)
                for b in range((d-1)//2+1):
                    for a in range(b+1):
                        u,*_=cluster_affinity_upper(g,L,h,d,e,a=a,b=b)
                        assert lo<=u
                        checks+=1
    print("Exact rational lower affinity vs certified upper:",checks)
    count=0
    for g in range(2,50):
        for _ in range(3):
            s="".join(rng.choice("ACGT") for _ in range(g))
            L=rng.randint(1,g)
            reads=[(s+s[:L-1])[i:i+L] for i in range(g)]
            assert minimum_circular_read_distance(s,L)==min(
                distance(x,y) for i,x in enumerate(reads) for y in reads[:i])
            count+=1
    print("Packed Hamming distance tests:",count)

def benchmark():
    rng=Random(517)
    s="".join(rng.choice("ACGT") for _ in range(10000))
    for e in [F(1,100),F(1,20),F(1,10)]:
        b=separated_genome_base_bounds(s,150,e)
        print("Synthetic G=10000 L=150 eps=",str(e),
            "k=",b.k,"dmin=",b.minimum_distance,
            "radii=",b.cluster_radius,b.assignment_radius,
            "leakage",float(b.leakage),
            "base bracket",float(b.lower),float(b.upper),
            "exponent bracket",-log(float(b.upper)),-log(float(b.lower)))

if __name__=="__main__":
    check(); benchmark()
