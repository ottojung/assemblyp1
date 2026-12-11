"""Bounded exact checks of the bounded-defect all-length candidate."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd
from random import Random

def windows(w,L): return [(w[i:]+w[:i])[:L] for i in range(len(w))]
def count(w,P): return sum(all(w[(i+d)%len(w)]==a for d,a in P) for i in range(len(w)))
def normalize(P):
    d=P[0][0]
    return tuple((i-d,a) for i,a in P)
def subsets(P):
    for r in range(1,len(P)+1):
        yield from combinations(P,r)

def candidates(w,L,b,D):
    pairs=[(d,a,c) for d in range(1,L) for a in range(4) if a!=b
           for c in range(4) if c!=b and count(w,((0,a),(d,c)))]
    assert len(pairs)<=D*(D-1)
    shapes=set()
    for a in range(4):
        if a==b: continue
        tail=[(d,c) for d,x,c in pairs if x==a]
        for r in range(min(D-1,len(tail))+1):
            for sub in combinations(tail,r):
                if len({i for i,_ in sub})==r:
                    shapes.add(((0,a),)+tuple(sorted(sub)))
    return shapes

def invert(counts,L,h,b):
    partial={}
    for P,c in counts.items():
        if c==0: continue
        assert 0<c<=h
        for j in range(L-P[-1][0]):
            partial[tuple((i+j,a) for i,a in P)]=c
    exact={}
    for P in sorted(partial,key=lambda p:-len(p)):
        e=partial[P]-sum(c for other,c in exact.items() if set(P)<set(other))
        assert e>=0
        if e: exact[P]=e
    empty=h-sum(exact.values())
    assert empty>=0
    out={}
    if empty: out[(b,)*L]=empty
    for P,c in exact.items():
        w=[b]*L
        for i,a in P: w[i]=a
        out[tuple(w)]=c
    assert sum(out.values())==h
    return out

def euler(spectrum):
    adj=defaultdict(list)
    for w,c in spectrum.items():
        adj[w[:-1]].extend([w[1:]]*c)
    stack=[next(iter(adj))]
    tour=[]
    while stack:
        u=stack[-1]
        if adj[u]: stack.append(adj[u].pop())
        else: tour.append(stack.pop())
    tour.reverse()
    word=tuple(v[0] for v in tour[:-1])
    assert Counter(windows(word,len(next(iter(spectrum)))))==spectrum
    return word

def check_word(w,L,b,D,rng):
    h=len(w); U=3*h
    actual=Counter(windows(w,L))
    shapes=candidates(w,L,b,D)
    truth_shapes=set()
    for x in actual:
        defect=tuple((i,a) for i,a in enumerate(x) if a!=b)
        for P in subsets(defect): truth_shapes.add(normalize(P))
    counts={P:count(w,P) for P in shapes}
    assert {P for P,c in counts.items() if c}==truth_shapes
    reconstructed=invert(counts,L,h,b)
    assert reconstructed==dict(actual)
    euler(reconstructed)
    single=next(P for P in shapes if len(P)==1 and counts[P])
    p0=F(counts[single],h)
    estimates={P:F(c,h)+F(rng.choice((-1,0,1)),32*D*U)
               for P,c in counts.items()}
    feasible=[]
    gcd_counts=0
    for c in actual.values(): gcd_counts=gcd(gcd_counts,c)
    for H in range(L,U+1):
        if (H*p0).denominator!=1 or not 1<=H*p0<=D: continue
        rounded={P:round(H*p) for P,p in estimates.items()}
        passes=all(abs(H*p-rounded[P])<=F(1,4*D) and 0<=rounded[P]<=D
                   for P,p in estimates.items())
        exact_test=all((F(H*c,h)).denominator==1 and 0<=F(H*c,h)<=D
                       for c in counts.values())
        assert passes==exact_test
        if passes:
            feasible.append(H)
            assert all((F(H*c,h)).denominator==1 for c in actual.values())
            if gcd_counts==1: assert H%h==0
    assert h in feasible
    if gcd_counts==1: assert min(feasible)==h
    return len(shapes),gcd_counts==1

def check_words():
    rng=Random(506)
    cases=shapes=primitive_gcd=0
    for h in range(2,10):
        words=set()
        for r in range(1,min(3,h)+1):
            for pos in combinations(range(h),r):
                for letters in product((1,2),repeat=r):
                    w=[0]*h
                    for i,a in zip(pos,letters): w[i]=a
                    if len(set(w))>1: words.add(tuple(w))
        # Keep runtime bounded but include deterministic diverse sparse examples.
        words=sorted(words)
        if len(words)>240: words=rng.sample(words,240)
        for w in words:
            for L in range(2,h+1):
                q,g=check_word(w,L,0,3,rng)
                cases+=1; shapes+=q; primitive_gcd+=g
    # Explicit count-one background window, no count-one nonbackground moment.
    for L in range(2,15):
        w=(1,)+(0,)*(L-1)+(1,)+(0,)*L
        counts=Counter(windows(w,L))
        assert counts[(0,)*L]==1
        assert set(c for x,c in counts.items() if x!=(0,)*L)=={2}
        q,g=check_word(w,L,0,3,rng)
        cases+=1; shapes+=q; primitive_gcd+=g
    return cases,shapes,primitive_gcd

def check_guards():
    cases=0
    for D in range(2,13,2):
        R=2**D; V=D*D+4; K=3*2**(D*(D-1))
        k=(K-1).bit_length(); f=512*D*D*R*R
        C=f*(k+20)+3*(2**14*V+1)+1
        for U in range(2,151):
            for L in {2,max(2,U//2),U}:
                b=(L-1).bit_length()
                for t in (3,7,23,1000):
                    m0=f*U*U*(t+b+8)
                    m1=f*U*U*(t+k+8)
                    mf=(2**14*V*U**4+L-1)//L
                    assert L*(m0+m1+(t+4)*mf)<=C*U**4*t
                    assert F(256*V*U**4,L*mf)<=F(1,64)
                    assert F(1,16*D)<F(1,4*D)<F(1,D)-F(1,16*D)
                    cases+=1
    return cases

if __name__=="__main__":
    print("word/length, candidate, gcd-one cases:",check_words(),flush=True)
    print("sample guards and rational margins:",check_guards(),flush=True)
