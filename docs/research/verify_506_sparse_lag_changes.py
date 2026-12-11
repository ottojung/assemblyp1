"""Finite exact checks of sparse lag-change reconstruction."""
from collections import Counter
from itertools import product, combinations
from fractions import Fraction as F
from math import gcd
from random import Random

def windows(w,L): return [(w[i:]+w[:i])[:L] for i in range(len(w))]
def marks(w,p): return tuple((j,w[j+p]) for j in range(len(w)-p) if w[j]!=w[j+p])
def decode(v,E,L,p):
    out=list(v); d=dict(E)
    for i in range(p,L):
        a=out[i-p]
        b=d.get(i-p,a)
        assert (i-p in d)==(a!=b)
        out.append(b)
    return tuple(out)
def normalize(E): return tuple((i-E[0][0],a) for i,a in E)
def subsets(E):
    for r in range(1,len(E)+1): yield from combinations(E,r)

def check(w,L,p,rng):
    h=len(w); U=3*h
    Q=sum(a!=w[(i+p)%h] for i,a in enumerate(w))
    assert Q>=1
    ws=windows(w,L)
    enc=[(x[:p],marks(x,p)) for x in ws]
    for x,(v,E) in zip(ws,enc):
        assert decode(v,E,L,p)==x
        assert len(E)<=Q
    truth=Counter(enc)
    shape_counts=Counter()
    for _,E in enc:
        for E0 in subsets(E):
            # Only need a normalized pattern from starts at its leftmost mark.
            if E0[0][0]==0: shape_counts[E0]+=1
    pairs=[(E[0][1],E[1]) for E,c in shape_counts.items() if len(E)==2]
    assert len(pairs)<=Q*(Q-1)
    normalized=set()
    for a in range(4):
        tail=[x for aa,x in pairs if aa==a]
        for r in range(min(Q-1,len(tail))+1):
            for sub in combinations(tail,r):
                if len(set(i for i,_ in sub))==r:
                    normalized.add(((0,a),)+tuple(sorted(sub)))
    assert set(shape_counts)<=normalized
    translated={()}
    for E in normalized:
        for j in range(L-p-E[-1][0]):
            translated.add(tuple((i+j,a) for i,a in E))
    # Restrict prefixes to observed ones for finite test; unobserved are zero.
    partial={}
    for v in set(v for v,_ in enc):
        for E in translated:
            c=sum(vv==v and set(E)<=set(EE) for vv,EE in enc)
            if c: partial[v,E]=c
    # All positive joint partial events must be in list.
    all_positive=Counter()
    for v,E in enc:
        all_positive[v,()]+=1
        for E0 in subsets(E): all_positive[v,E0]+=1
    assert partial==dict(all_positive)
    exact={}
    for v,E in sorted(partial,key=lambda x:-len(x[1])):
        e=partial[v,E]-sum(c for (vv,EE),c in exact.items()
                           if v==vv and set(E)<set(EE))
        assert e>=0
        if e: exact[v,E]=e
    assert exact==dict(truth)
    assert Counter({decode(v,E,L,p):c for (v,E),c in exact.items()})==Counter(ws)
    first=next(E for E in shape_counts if len(E)==1)
    p0=F(shape_counts[first],h)
    estimates={key:F(c,h)+F(rng.choice((-1,0,1)),32*Q*U)
               for key,c in partial.items()}
    gcd_counts=0
    for c in truth.values(): gcd_counts=gcd(gcd_counts,c)
    feasible=[]
    for H in range(L,U+1):
        if (H*p0).denominator!=1 or not 1<=H*p0<=Q: continue
        passes=all(abs(H*z-round(H*z))<=F(1,4*Q)
                   and 0<=round(H*z)<=H for z in estimates.values())
        expected=all(F(H*c,h).denominator==1 for c in partial.values())
        assert passes==expected
        if passes:
            assert all(F(H*c,h).denominator==1 for c in truth.values())
            feasible.append(H)
    assert h in feasible
    if gcd_counts==1: assert min(feasible)==h
    return len(partial)

def check_words():
    rng=Random(506)
    cases=joint=0
    for h in range(2,10):
        words=list(product(range(2),repeat=h))
        if len(words)>100: words=rng.sample(words,100)
        for w in words:
            for p in range(1,min(3,h)):
                Q=sum(a!=w[(i+p)%h] for i,a in enumerate(w))
                if not 1<=Q<=4: continue
                for L in range(p+1,h+1):
                    joint+=check(w,L,p,rng)
                    cases+=1
    return cases,joint

def K(a,y): return F(19,20) if a==y else F(1,60)
def M(a,y): return F(59,56) if a==y else F(-1,56)
def check_overlap():
    # p=1, marks at 0 and 1 share coordinate 1; prefix also shares 0.
    # Exact inversion of conjunction on distinct coordinates.
    cases=0
    for a,b,v in product(range(2),repeat=3):
        I=range(3)
        good=[z for z in product(range(4),repeat=3)
              if z[0]==v and z[1]==a and z[0]!=a and z[2]==b and z[1]!=b]
        for clean in product(range(4),repeat=3):
            mu=F(0)
            for y in product(range(4),repeat=3):
                w=K(clean[0],y[0])*K(clean[1],y[1])*K(clean[2],y[2])
                mu+=w*sum((M(z[0],y[0])*M(z[1],y[1])*M(z[2],y[2]) for z in good),F(0))
            assert mu==int(clean in good)
            cases+=1
    return cases

def check_guards():
    cases=0
    for P in range(1,6):
        for Q in range(1,6):
            R=8**(P+2*Q+4); V=3*R*R*(P+1)+Q*Q*(P+1)**2
            K0=4*2**(Q*(Q-1)); f=512*Q*Q*R*R
            c0=(32*P-1).bit_length()
            c1=(4**P*(1+K0)-1).bit_length()
            C=f*(c0+c1+30)+3*(2**14*V+1)+1
            for L in range(2,31):
                for p in range(1,min(P,L-1)+1):
                    q=L-p
                    assert F(q,L)>=F(1,P+1)
                    assert F(3*R*R,q)+F(Q*Q,q*q)<=F(V,L)
                for U in (L,2*L,10*L):
                    for t in (3,9,100):
                        b0=(32*P*L-1).bit_length()
                        b1=(4**P*(1+K0*L)-1).bit_length()
                        m0=f*U*U*(t+b0+8)
                        m1=f*U*U*(t+b1+8)
                        mf=(2**14*V*U**4+L-1)//L
                        assert L*(m0+m1+(t+4)*mf)<=C*U**4*t
                        assert F(256*V*U**4,L*mf)<=F(1,64)
                        cases+=1
    return cases

if __name__=="__main__":
    print("word/lag/length and positive joint cases:",check_words(),flush=True)
    print("overlapping inverse-channel cases:",check_overlap(),flush=True)
    print("budget and variance cases:",check_guards(),flush=True)
