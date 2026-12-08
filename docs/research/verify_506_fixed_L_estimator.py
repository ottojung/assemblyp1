#!/usr/bin/env python3
"""Exact population-histogram checks; not a finite-sample Monte Carlo guarantee."""
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"algorithms"))
from length_blind_fixed_L import (
    words, compressed_singleton, spelling_from_counts, integer_kernel,
    candidate_numerators, apply_channel, apply_inverse_tensor,
    assemble_histogram, assemble, score_bounds
)

def spectrum(s,L):
    c=Counter((s+s)[j:j+L] for j in range(len(s)))
    return tuple(c[w] for w in words(L))

def rotation(a,b):
    return len(a)==len(b) and a in b+b

def check():
    cases=0
    for L in (2,3):
        for e in (F(0),F(1,4),F(1,2),F(1),F(9,10)):
            K=integer_kernel(L,e)
            den=(3*e.denominator)**L
            assert all(sum(row)==den for row in K)
            for s in ("ACG","AAAC","ACACG","ACGT","AACG","ACGACG"):
                c=spectrum(s,L)
                h=sum(c)
                nums=candidate_numerators(c,L,e)
                q=[F(x,h*den) for x in nums]
                assert sum(nums)==h*den
                p=[F(x,h) for x in c]
                assert q==apply_channel(L,e,p)
                assert p==apply_inverse_tensor(L,e,q)
                if not compressed_singleton(c,L):
                    continue
                assert rotation(spelling_from_counts(c,L),s)
                # Exact expected counts, not random observations.
                scale=max(1,250000//sum(nums))
                m=tuple(x*scale for x in nums)
                assert rotation(assemble_histogram(m,L,e),s),(L,e,s,"free")
                # A larger exact histogram avoids a vacuous confidence threshold.
                scale=max(1,10000000000//sum(nums))
                m=tuple(x*scale for x in nums)
                assert rotation(assemble_histogram(m,L,e,4),s),(L,e,s,"aware")
                cases+=1
    for s in ("AC","ACG","AACG"):
        assert rotation(assemble([s],len(s),0),s)
    print(f"PASS: channel normalization, exact inverse, {cases} singleton population-histogram cases in both modes, clean one-read boundary")
if __name__=="__main__":
    check()
