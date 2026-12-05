#!/usr/bin/env python3
"""Reproducible independent fixtures for uniform complexity results (#483)."""
from fractions import Fraction
from itertools import product
from collections import Counter
from math import prod
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
import uniform as u
import hardness_reduction as h


def window(s,i,L):
    return "".join(s[(i+j)%len(s)] for j in range(L))


def spec(s,L):
    return Counter(window(s,i,L) for i in range(len(s)))


def canon(s):
    return min(s[i:]+s[:i] for i in range(len(s)))


def overlap_checks():
    # Check every pair/offset for small encodings, including partial
    # overlaps, coincident starts, and the near-block boundary cases.
    B,t=9,1
    cases=0
    for L in (2,3):
        words=["".join(x) for x in product("ACT",repeat=L)]
        encoded={x:h.encode(x,B) for x in words}
        R=2*B*L
        for a,b in product(words,repeat=2):
            x,y=encoded[a],encoded[b]
            for d in range(R):
                if sum(p!=q for p,q in zip(x[d:],y))>2*t:
                    continue
                g=(d+B)//(2*B)
                assert abs(d-2*B*g)<=2*t
                assert g>=L or a[g:]==b[:L-g]
                cases+=1
    # Construct approximate occurrences by small shifts and global errors,
    # including wrapping, then check all decoded words independently.
    rng=random.Random(483)
    circles=0
    for _ in range(250):
        L=rng.randint(2,7)
        K=rng.randint(L,3*L)
        linear="".join(rng.choice("AC") for _ in range(K))
        original=linear+"T"*L
        ss=[rng.randrange(K-L+1) for _ in range(rng.randint(1,6))]+[K]
        ww=[original[s:s+L] for s in ss]
        tol=2*L+2
        B=max(5,len(ww)+1)*tol+1
        physical=list(h.encode(original,B))
        for i in rng.sample(range(len(physical)),2):
            physical[i]=rng.choice("ACGT")
        s="".join(physical)
        starts=[(2*B*j+rng.choice([-1,0,1]))%len(s) for j in ss]
        out=h.decode_approximate(s,ww,starts,B,tol)
        assert len(out)<=K+L
        assert all(w in spec(out,L) for w in ww)
        linear2=h.cut_marker(out,L)
        assert len(linear2)<=K and all(w in linear2 for w in ww[:-1])
        circles+=1
    # Exact likelihood gap parameter checks, with rational inequalities.
    for e in map(Fraction,["0.003","1/4","7/10","749/1000"]):
        n,G0=3,5
        tol,B=h.parameters(n,G0,e)
        N=2*B*G0
        assert B>4*tol and B>n*tol
        r=e/(3*(1-e))
        # Use the same rational block argument without expanding millions
        # of bits for the very near-singular case.
        c=1
        while r**c>Fraction(1,2):
            c+=1
        M=16*c*n*n*G0
        assert N==M*M and tol==c*n*M
        assert M>2*M.bit_length()
    return cases,circles


def clean_checks():
    rng=random.Random(2005)
    cases=0
    for G,L in [(2,2),(5,2),(8,3),(20,12),(180,150),(360,300)]:
        for _ in range(10):
            s="".join(rng.choice("ACGT") for _ in range(G))
            reads=[window(s,i,L) for i in range(G)]*3
            rng.shuffle(reads)
            out=u.assemble(reads,G,L)
            assert spec(out,L)==spec(s,L)
            cases+=1
    assert u.assemble([],4,2)=="AAAA"
    assert u.assemble(["AC"],4,2)=="AAAA"
    # Exact ML dominates the reference fallback at every sample size on
    # alternating truth, even at G>=4L: every distinct circle has fewer
    # AC and CA occurrences than the alternating one.
    for G in (4,6,8):
        s="AC"*(G//2)
        truth=spec(s,2)
        for a in product("ACGT",repeat=G):
            d="".join(a)
            if canon(d)==canon(s):
                continue
            counts=spec(d,2)
            assert counts["AC"]<truth["AC"] and counts["CA"]<truth["CA"]
        assert u.assemble(["AC"]*11,G,2)=="A"*G
    # Check uniform clean ML sufficient margin on unconstrained count vectors.
    def comp(G,k):
        if k==1:
            yield (G,)
        else:
            for a in range(G+1):
                for t in comp(G-a,k-1):
                    yield (a,*t)
    margins=0
    for G in range(2,8):
        k=3
        vs=list(comp(G,k))
        for c in vs:
            # n=8G and perturb observed counts by at most one.
            for ds in product((-1,0,1),repeat=k):
                if sum(ds):
                    continue
                m=tuple(8*a+d for a,d in zip(c,ds))
                if any(v<0 or (a==0 and v!=0) for a,v in zip(c,m)):
                    continue
                assert all(abs(Fraction(G*v,8*G)-a)<Fraction(1,4) for a,v in zip(c,m))
                score=lambda a:prod(x**y for x,y in zip(a,m))
                assert all(score(c)>score(a) for a in vs if a!=c)
                margins+=1
    return cases,margins


def signed_checks():
    # Exact rational conditional sampling probabilities with signed weights
    # compose with the forward substitution channel to identity.
    total=0
    for e in map(Fraction,["0","0.003","1/4","4/5","1"]):
        lam=1-4*e/3
        scale=(1+2*e/3)/abs(lam)
        for z,x in product("ACGT",repeat=2):
            value=0
            for y in "ACGT":
                forward=1-e if z==y else e/3
                sample=(1-e/3 if x==y else e/3)/(1+2*e/3)
                sign=(1 if x==y else -1)*(1 if lam>0 else -1)
                value+=forward*sample*sign*scale
            assert value==int(x==z)
            total+=1
    rng=random.Random(142)
    simulations=0
    for e,n in [(Fraction(3,1000),12000),(Fraction(1,4),50000),
                (Fraction(4,5),300000),(Fraction(1),200000)]:
        # L=2, G=2 so even strong noise can be tested at manageable n.
        a,b=e.numerator,e.denominator
        reads=[]
        for _ in range(n):
            w=rng.choice(("AC","CA"))
            z=[]
            for c in w:
                t=rng.randrange(3*b)
                if t<3*(b-a):
                    z.append(c)
                else:
                    z.append(rng.choice([x for x in "ACGT" if x!=c]))
            reads.append("".join(z))
        out=u.assemble(reads,2,2,e,rng)
        # Near the singularity the sufficient n is enormous. This is a
        # smoke test only, not an empirical verification of the tail bound.
        assert len(out)==2
        if e!=Fraction(4,5):
            assert canon(out)=="AC",(e,out)
        simulations+=1
    # Guard must avoid massive powers even for long input reads.
    assert u.assemble(["C"*200],200,200,Fraction(1,2),rng)=="A"*200
    # An adversarial bit source can force rejection; capped budget handles it.
    class Reject:
        def getrandbits(self,bits):
            return (1<<bits)-1
    assert u.assemble(["AC"]*100,2,2,Fraction(1,4),Reject())=="AA"
    return total,simulations


if __name__=="__main__":
    print("Overlap and circular decoding:",overlap_checks(),flush=True)
    print("Clean variable-L and exact-score margins:",clean_checks(),flush=True)
    print("Signed sampler identities and smoke tests:",signed_checks(),flush=True)
    print("All uniform assembly checks passed.",flush=True)
