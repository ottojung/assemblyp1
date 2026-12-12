#!/usr/bin/env python3
"""Verify the C++ deleted-interval oracle, then evaluate a synthetic genome."""
from fractions import Fraction as F
from itertools import product
from math import log
from pathlib import Path
from random import Random
import subprocess
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
from noisy_separated_read_exponent import localized_cluster_base_bounds, single_mutation_certificate
from clean_long_read_error import shortest_unique_k

def run(exe,s,L,w):
    out=subprocess.check_output([exe,str(L),str(w)],input=s+"\n",text=True)
    return tuple(int(row.split()[1]) for row in out.splitlines())

def brute(s,L,w):
    reads=[(s+s[:L-1])[i:i+L] for i in range(len(s))]
    d=L; z=L-w
    for i,x in enumerate(reads):
        for y in reads[:i]:
            a=[int(u!=v) for u,v in zip(x,y)]
            d=min(d,sum(a))
            z=min(z,min(sum(a[:j])+sum(a[j+w:]) for j in range(L-w+1)))
    return d,z

def main(exe):
    rng=Random(517)
    total=0
    for G in range(2,25):
        for _ in range(10):
            s="".join(rng.choice("ACGT") for _ in range(G))
            L=rng.randint(1,G); w=rng.randint(0,L)
            assert run(exe,s,L,w)==brute(s,L,w)
            total+=1
    print("Deleted-interval distance vs brute force",total,"PASS")
    rng=Random(517)
    s="".join(rng.choice("ACGT") for _ in range(10000))
    L=150; k=shortest_unique_k(s)
    for w in [50,60,70,75,80]:
        d,z=run(exe,s,L,w)
        if w==75:
            c=single_mutation_certificate(len(s),L,k,d,z,w,F(1,100))
            assert c.dominant_only and c.exclusion_margin>F(24,10**7)
            assert c.base_upper-c.base_lower<F(24,10**24)
            print("Single mutation dominance and base width <2.4e-23 PASS")
        for e in [F(1,100),F(1,20),F(1,10)]:
            b=localized_cluster_base_bounds(len(s),L,k,d,z,w,e)
            elo=-log(float(b.upper)); ehi=-log(float(b.lower))
            print("w",w,"dmin",d,"deleted",z,"e",e,"radii",
              b.cluster_radius,b.assignment_radius,"leak",float(b.leakage),
              "E bracket",elo,ehi,"relative width",(ehi-elo)/ehi)

if __name__=="__main__":
    main(sys.argv[1])
