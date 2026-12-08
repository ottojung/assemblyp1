#!/usr/bin/env python3
"""Reference tests for clean-linear-all-lengths-506.

Uses explicit strings/dictionaries for bounded clarity rather than a suffix
tree or Aho-Corasick. Scores use exact Fraction likelihoods; a separate
fixed-point test checks the log approximation algorithm. This is not a
linear-time performance witness.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod,log,ceil
from random import Random
from itertools import product
from verify_506_clean_sharp import (canonical, counts, chains, placed,
                                    primitive_singleton, spelling, support_graph)

def reps(c):
    z=chains(c)
    if z is None:return None
    paths,b=z
    return [(min(path),path) for path in paths]

def filter_ok(c,H,n2,L):
    z=reps(c)
    if z is None:return False
    h=sum(c.values())
    m=min(H[e] for e,_ in z)
    if not m:return False
    # h in [.9 n2/m,1.1 n2/m] and |a_e/h-H[e]/n2|<=m/(20 n2).
    return (9*n2<=10*h*m<=11*n2 and
            all(20*abs(n2*c[e]-h*H[e])<=h*m for e,_ in z))

def balanced(c):
    I=Counter();O=Counter()
    for w,k in c.items():O[w[:-1]]+=k;I[w[1:]]+=k
    return I==O

def estimate(R,L,s=3,guardK=64,workK=64,mode='both'):
    n=len(R);t=s+4
    if not R:return 'A'*L,{}
    if all(x in R[0]+R[0] for x in R):return R[0],{'shortcut':True}
    if n<16*L*t or s>n:return 'A'*L,{'fallback':True}
    m=n//3
    R1,R2,R3=R[:m],R[m:2*m],R[2*m:]
    H,Y=Counter(R2),Counter(R3)
    u=R1[0];rmax=min(L//2,n//(L*t));q=32*t
    best=None;best_score=F(0)
    stats=Counter()
    seen=set()
    def submit(c,word=None):
        nonlocal best,best_score
        h=sum(c.values())
        assert h>=L
        if u not in c or not filter_ok(c,H,len(R2),L):return
        key=tuple(sorted(c.items()))
        if key in seen:return
        seen.add(key);stats['passing_laws']+=1
        if any(w not in c for w in Y):return
        score=F(prod(c[w]**k for w,k in Y.items()),
                h**len(R3)*64**(h-L))
        if score>best_score:
            best_score=score;best=(c,word)
    if mode!='large' and rmax and 2*q<=len(R1):
        for a,b in zip(R1[:2*q:2],R1[1:2*q:2]):
            for h in range(L+1,L+rmax+1):
                for d in range(h-L,L+1):
                    stats['placements']+=1
                    stats['near_work']+=h
                    w=placed(a,b,h,d)
                    if w is not None:submit(counts(w,L),w)
    if mode!='near' and m>=guardK*L*L*t:
        E=set(R1)
        z=reps(E)
        if z:
            mi=min(H[e] for e,_ in z)
            if mi:
                lo=max(L,-(-(9*len(R2))//(10*mi)))
                hi=11*len(R2)//(10*mi)
                logn=(n+L+1).bit_length()
                if hi*(len(E)+logn)<=workK*n*L:
                    for h in range(lo,hi+1):
                        stats['large_lengths']+=1
                        c=Counter({w:round(F(h*H[e],len(R2)))
                                   for e,path in z for w in path})
                        if min(c.values())>=1 and sum(c.values())==h and balanced(c):
                            submit(c)
    assert stats['near_work']<=100*n*L
    if best is None:return 'A'*L,dict(stats)
    return best[1] or spelling(best[0]),dict(stats)

def log_fixed(j,N):
    b=40*(N+1).bit_length();D=1<<b
    k=j.bit_length()-1
    def series(z):
        z2=z*z//D
        term=z
        out=0
        for i in range(4*(N+1).bit_length()):
            out+=2*term//(2*i+1)
            term=term*z2//D
        return out
    # z=(j/2^k-1)/(j/2^k+1).
    z=D*(j-(1<<k))//(j+(1<<k))
    return F(series(z)+k*series(D//3),D)

def check_logs():
    rng=Random(506)
    total=0
    for N in [10,100,1000,10**6,10**9]:
        for j in set([1,2,3,N]+[rng.randrange(1,N+1) for _ in range(40)]):
            a=log_fixed(j,N)
            # Double precision adequate for this finite range only.
            assert abs(float(a)-log(j))<=1/(1024*(N+2)),(N,j,a)
            total+=1
    print('FIXED-POINT LOG',total,'checks PASS')

def check_cases():
    rng=Random(506)
    for S,L,n,mode in [
        ('AACGT',5,1,'both'),
        ('AAAAAC',5,60000,'near'),
        ('AACAAG',4,60000,'near'),
        ('AAACCACC',3,100000,'large'),
        ('A'*11+'C',11,120000,'near'),
        ('AAAC',2,60000,'large'),
        ('ACGTACT',4,100000,'both'),
        ('A'*49+'C',49,1200000,'near')]:
        assert primitive_singleton(counts(S,L)),(S,L)
        pool=[(S+S)[i:i+L] for i in range(len(S))]
        R=rng.choices(pool,k=n)
        out,stats=estimate(R,L,mode=mode)
        assert canonical(out)==canonical(S),(S,L,n,out,stats)
        print('CLEAN',len(S),L,n,mode,stats,'PASS',flush=True)
    # Force a near branch with a true pair but incomplete first support.
    S='A'*23+'C';g=len(S);L=g-1
    pool=[(S+S)[i:i+L] for i in range(g)]
    m=6000
    R1=[pool[0],pool[g-L]]*(m//2)
    assert set(R1)!=set(pool)
    R2=pool*(m//g);R3=pool*(m//g)
    out,stats=estimate(R1+R2+R3,L,mode='near')
    assert canonical(out)==canonical(S),(out,stats)
    print('INCOMPLETE OBSERVED SUPPORT',stats,'PASS')
    # Same support, same length: even without membership checking the
    # frequency filter allows at most one integer spectrum.
    for g in range(3,12):
        for L in range(2,g+1):
            S='A'*(g-1)+'C';c=counts(S,L)
            H=Counter({w:100*k for w,k in c.items()})
            assert filter_ok(c,H,100*g,L)
            for d in range(L,g+3):
                for w in product('AC',repeat=min(d,8)):
                    if d>8:break
                    x=counts(''.join(w),L)
                    if d==g and set(x)==set(c) and filter_ok(x,H,100*g,L):
                        assert x==c
    print('FILTER UNIQUE COUNT sanity PASS')

if __name__=='__main__':
    check_logs()
    check_cases()
