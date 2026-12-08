#!/usr/bin/env python3
"""Finite exact tensor and population-histogram checks, not a proof of risk."""
import sys
from pathlib import Path
from fractions import Fraction as F
from random import Random
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"algorithms"))
from length_blind_fixed_L import words, candidate_numerators, apply_inverse_tensor, compressed_singleton
from length_blind_budgeted_tensor import numerators, inverse_histogram, balanced_connected, spell, assemble_histograms, assemble, assemble_block_histograms, block_count, variance_base
rng=Random(506)
def spectrum(s,L):
    c=Counter((s+s)[j:j+L] for j in range(len(s)))
    return [c[w] for w in words(L)]
def rot(a,b):
    return len(a)==len(b) and a in b+b
checks=cases=0
for L in (2,3,4):
    D=4**L
    for e in (F(1,10),F(1,2),F(7,10),F(9,10),F(1)):
        for _ in range(4):
            c=[rng.randrange(3) for _ in range(D)]
            ns=numerators(c,L,e)
            assert ns==list(candidate_numerators(tuple(c),L,e))
            assert sum(ns)==sum(c)*(3*e.denominator)**L
            assert inverse_histogram(ns,L,e)==[F(x,sum(c)) for x in c]
            checks+=1
        for s in ("AAAC","ACG","ACACG","AACG","AAAACG","ACGT","ACGACG"):
            if len(s)<L: continue
            c=spectrum(s,L)
            assert balanced_connected(c,L)
            assert spectrum(spell(c,L),L)==c
            if not compressed_singleton(tuple(c),L): continue
            ns=numerators(c,L,e)
            # Very large exact expected histograms; no sampling claim.
            scale=max(1,10**18//sum(ns))
            m=[scale*k for k in ns]
            out=assemble_histograms(m,m,L,e,4)
            assert rot(out,s),(L,e,s,out)
            assert rot(assemble_block_histograms([m]*block_count(4,L),m,L,e,4),s)
            cases+=1
assert variance_base(F(1))==2 and variance_base(F(1,2))==F(13,4)
assert assemble(["A"*150]*4,150,F(1,4),3)=="A"*150
assert assemble(["A"*200000],200000,F(1,4),3)=="A"*200000
print(f"PASS: {checks} exact tensor/inverse checks, {cases} primitive singleton population-histogram recoveries, long-read budget guards")

# Direct certification must bypass a scoring budget that cannot pay
# even for a single candidate. This is an exact-estimate unit test.
from length_blind_budgeted_tensor import select_from_estimate
s="AACCGGTT"; L=len(s); D=4**L; n=2*D
p=[F(c,L) for c in spectrum(s,L)]
assert D*(L+(n+1).bit_length())>n*L
assert rot(select_from_estimate(p,F(1,10000),[0]*D,L,F(1,4),n),s)
print("PASS: direct-length fast path bypasses scoring guard")
