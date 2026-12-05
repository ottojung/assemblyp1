#!/usr/bin/env python3
"""Independent small-instance and arithmetic verification for issue #483."""
import random
from fractions import Fraction
from itertools import product
from math import prod
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"algorithms"))
import fixed_length as f


def canonical(s):
    return min(s[i:]+s[:i] for i in range(len(s)))


def independent_spectrum(s,L):
    return Counter("".join(s[(i+j)%len(s)] for j in range(L)) for i in range(len(s)))


def independent_score(s,reads,L,e):
    # Integer numerator over (3*b)^L*G, using each latent genomic start.
    a,b=e.numerator,e.denominator
    counts=independent_spectrum(s,L)
    q={}
    for y in set(reads):
        q[y]=sum(c*prod(3*(b-a) if u==v else a for u,v in zip(x,y))
                 for x,c in counts.items())
    return prod(q[y] for y in reads)


def exact_oracle_cases():
    rng=random.Random(483)
    rates=list(map(Fraction,["0","0.003","1/4","3/4","4/5","1"]))
    cases=0
    for L,G in [(2,2),(2,3),(2,4),(2,5),(3,3),(3,4)]:
        all_words=["".join(w) for w in product(f.DNA,repeat=G)]
        reps=sorted(set(map(canonical,all_words)))
        reads_list=f.words(L)
        spectra={tuple(independent_spectrum(s,L)[w] for w in reads_list) for s in reps}
        for c in spectra:
            result=f.spelling(c,G,L)
            assert result is not None and f.spectrum(result,L)==c
        seeds=f.support_seeds(G,L)
        mask=lambda c:tuple(i for i,a in enumerate(c) if a)
        assert {mask(c) for c in seeds}=={mask(c) for c in spectra}
        for e in rates:
            samples=[[],[reads_list[0]],[reads_list[-1]],
                     [reads_list[0],reads_list[-1]],
                     [reads_list[0]]*5+[reads_list[1]]]
            samples += [[rng.choice(reads_list) for _ in range(rng.randrange(1,10))]
                        for _ in range(4)]
            for reads in samples:
                out=f.exact_assemble(iter(reads),G,L,e)
                score=independent_score(out,reads,L,e)
                want=max(independent_score(s,reads,L,e) for s in reps)
                assert score==want,(G,L,e,reads,out,score,want)
                cases+=1
            if e!=Fraction(3,4):
                # For each law construct an exact empirical histogram; no sampling.
                # Avoid expanding enormous denominators: use integer-count fixtures
                # with small denominator, plus synthetic inverse-coordinate tests.
                H,M=f.channel(L,e)
                for c in spectra:
                    z=f.matvec(M,c)
                    assert sum(z)==G*H
                    a,b=e.numerator,e.denominator
                    for i,x in enumerate(reads_list):
                        observed=sum(v*(3*b-a)**(L-sum(p!=q for p,q in zip(y,x)))*
                                     (-a)**sum(p!=q for p,q in zip(y,x))
                                     for y,v in zip(reads_list,z) if v)
                        assert observed==H*(3*b-4*a)**L*c[i]
                if e in (0,1,Fraction(1,3),Fraction(4,5)) and G<=4:
                    for c in list(spectra)[:3]:
                        z=f.matvec(M,c)
                        reads=(y for y,num in zip(reads_list,z) for _ in range(num))
                        out=f.direct_assemble(reads,G,L,e)
                        assert f.spectrum(out,L)==c
    return cases


def comparison_cases():
    rng=random.Random(12345)
    cases=0
    for _ in range(1500):
        terms=[(rng.randrange(1,500),rng.randrange(-80,81))
               for _ in range(rng.randrange(1,9))]
        p=prod(a**e for a,e in terms if e>0)
        q=prod(a**(-e) for a,e in terms if e<0)
        assert f.compare_powers(terms,small_bits=0)==f.sgn(p-q),terms
        cases+=1
    for terms in [[(4,10**100),(2,-2*10**100)],[(12,10**50),(6,-10**50),(2,-10**50)],
                  [(2,10**30),(4,-(10**30//2-1))],
                  [(10**80+1,10**40),(10**80,-10**40)],
                  [(10**80,10**40),(10**80+1,-10**40)]]:
        want=0 if len(terms)>2 or terms[0][0]==4 else (1 if terms[0][0]==2 or terms[0][0]>terms[1][0] else -1)
        assert f.compare_powers(terms,small_bits=0)==want,(terms,want)
        cases+=1
    return cases


def lower_bound_fixtures():
    cases=0
    for L in range(2,9):
        for G in [2*L+2,2*L+3,10*L,10*L+1]:
            m=G//2
            s="A"*m+"C"*(G-m)
            t="A"*(m+1)+"C"*(G-m-1)
            a=independent_spectrum(s,L);b=independent_spectrum(t,L)
            assert a.keys()==b.keys()
            diff={w:a[w]-b[w] for w in a if a[w]!=b[w]}
            assert diff=={"A"*L:-1,"C"*L:1}
            # chi-square upper bound on KL(p||q), exact arithmetic
            chi=sum(Fraction((a[w]-b[w])**2,G*b[w]) for w in a)
            assert chi<=Fraction(8,G*G) if G>=4*L else True
            cases+=1
    return cases


def main():
    print("Certified arithmetic comparisons:",comparison_cases(),flush=True)
    print("Exhaustive exact ML comparisons:",exact_oracle_cases(),flush=True)
    print("Lower-bound fixtures:",lower_bound_fixtures(),flush=True)
    # Explicit invalid/empty/singular handling.
    assert f.direct_assemble([],4,2)== "AAAA"
    assert f.direct_assemble(["AC"],4,2,Fraction(3,4))=="AAAA"
    assert f.spelling((2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0),4,2) is None
    # Exercise true multi-step optimization with arbitrary initial support seed.
    c=f.spectrum("AAAACC",2);G=6;L=2;e=Fraction(1,4)
    m=f.histogram(["CC"]*10+["AA"]*2+["AC"]+["CA"],L)
    opt,z=f.optimize_support(c,G,L,e,m)
    assert opt!=c
    reps=["".join(w) for w in product(f.DNA,repeat=G)]
    active={i for i,v in enumerate(c) if v}
    for s in reps:
        cs=f.spectrum(s,L)
        if {i for i,v in enumerate(cs) if v}==active:
            assert f.compare_scores(z,f.matvec(f.channel(L,e)[1],cs),m)>=0
    print("All algorithm checks passed.",flush=True)

if __name__=="__main__":
    main()
