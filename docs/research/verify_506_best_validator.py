#!/usr/bin/env python3
"""Cross-check factorial-free validation against the full circular fibre."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"algorithms"))
from length_blind_fixed_L import best_singleton, compressed_singleton, words
from verify_unknown_length_structure import primitive, rotations, counts

def check():
    tested=0
    for alphabet,limit in (("AC",13),("ACG",8),("ACGT",6)):
        for G in range(2,limit+1):
            necklaces=[]
            for a in product(alphabet,repeat=G):
                s="".join(a)
                if s==min(rotations(s)):
                    necklaces.append(s)
            for L in range(2,min(G,5)+1):
                fibres=defaultdict(list)
                for s in necklaces:
                    c=counts(s,L)
                    fibres[tuple(sorted(c.items()))].append(s)
                W=words(L)
                for k,f in fibres.items():
                    c=dict(k)
                    v=tuple(c.get(w,0) for w in W)
                    expect=len(f)==1 and primitive(f[0])
                    assert best_singleton(v,L)==expect,(G,L,f,k)
                    assert compressed_singleton(v,L)==expect,(G,L,f,k)
                    tested+=1
    print("PASS:",tested,"full fibres, direct BEST and compressed validator agree")
    for L in (2,3,4):
        for n in (10**6,10**20,10**100):
            c=counts("A"*(L+1)+"C",L)
            c["A"*L]+=n
            assert best_singleton(tuple(c[w] for w in words(L)),L)
    print("PASS: nine huge count tests without factorial arithmetic")
if __name__=="__main__":check()
