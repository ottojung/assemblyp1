"""Finite checks of the dense comparable-law prefix candidate."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt,log,log2
from random import Random
from verify_506_monotone_laps import (spectrum,canonical,primitive,counts,
                                      eligible_direct,cycles,rounded)

def fibre_count(c,limit=2):
    # Anchor a count-one edge. Enumerate cyclic edge-type trails.
    c=Counter(c); h=sum(c.values())
    f=next(w for w,v in c.items() if v==1)
    adj=defaultdict(list)
    for w in c:adj[w[:-1]].append(w)
    c[f]-=1; found=0
    def dfs(v,k):
        nonlocal found
        if found>=limit:return
        if k==h:
            if v==f[:-1]:found+=1
            return
        for w in adj[v]:
            if c[w]:
                c[w]-=1;dfs(w[1:],k+1);c[w]+=1
    dfs(f[1:],1)
    return found

def eligible(z,L,U,K):
    return [H for H in eligible_direct(z,L,U)
            if abs(H*min(z.values())-1)<=F(K,U)]

def check_small():
    rng=Random(506); cases=alternatives=0
    for h in range(2,12):
        ws={canonical(w) for w in map(''.join,product('01',repeat=h))}
        for L in range(2,h+1):
            fs=defaultdict(list)
            for w in sorted(ws):fs[tuple(sorted(spectrum(w,L).items()))].append(w)
            for words in fs.values():
                if len(words)!=1 or not primitive(words[0]):continue
                c=spectrum(words[0],L); U=h+3
                z={w:F(v,h)+F(rng.choice((-1,0,1)),128*U) for w,v in c.items()}
                hs=eligible_direct(z,L,U)
                assert h in hs
                for H in hs:
                    cc=counts(z,H)
                    assert min(cc.values())==1
                    assert fibre_count(cc)==1
                    for w in cc:
                        assert F(1,4)<=F(cc[w],H)/F(c[w],h)<=4
                    alternatives+=H!=h
                cases+=1
    return cases,alternatives

def forward(c,L):
    h=sum(c.values())
    return [F(sum(v*prod57(w,y) for w,v in c.items()),h*60**L)
            for y in map(''.join,product('0123',repeat=L))]
def prod57(w,y):
    return 57**sum(a==b for a,b in zip(w,y))
def check_laps():
    cases=pairs=0
    for b in (20,30,60):
        # Long runs and two distinct heavy periods; exact rounded chain.
        w='0'*(b+3)+'12'*b;L=5;h=len(w);U=h+20
        c=spectrum(w,L);z={x:F(v,h) for x,v in c.items()}
        hs=eligible_direct(z,L,U)
        assert len(hs)>1
        laws=[]
        for H in hs:
            cc=counts(z,H)
            assert fibre_count(cc)==1
            laws.append(forward(cc,L));cases+=1
        for a in laws:
            assert sum(a)==1
            for q in laws:
                assert all(F(1,4)<=x/y<=4 for x,y in zip(a,q))
                pairs+=1
    return cases,pairs

def check_dense_band():
    rng = Random(551)
    accepted = alternatives = 0
    for word, L in (("01" * 120 + "1", 2), ("0" * 299 + "1", 3), ("0" * 399 + "1", 4)):
        h = len(word)
        square = L**2 * F(3307, 3136)**L
        root = isqrt(floor(square))
        K = root if root**2 == square else root + 1
        assert h >= 64 * K and h**4 >= 4**L * K**2
        true_counts = spectrum(word, L)
        assert min(true_counts.values()) == 1 and fibre_count(true_counts) == 1
        if L == 2:
            assert true_counts["11"] == 1 and true_counts["01"] == true_counts["10"] >= 2
        noisy_laws = {}
        for U in (h, h + 10, h + 30):
            u = F(K, U**2)
            for _ in range(30):
                z = {w: F(c, h) + rng.choice((-1, 0, 1)) * u / 4 for w, c in true_counts.items()}
                lengths = eligible(z, L, U, K)
                assert h in lengths and counts(z, h) == true_counts
                assert len(lengths) <= 5 * K
                candidate_laws = []
                for H in lengths:
                    assert abs(H - h) <= 2 * K
                    rounded_counts = counts(z, H)
                    assert min(rounded_counts.values()) == 1 and fibre_count(rounded_counts) == 1
                    assert all(F(3, 7) * z[w] <= F(c, H) <= F(11, 7) * z[w]
                               for w, c in rounded_counts.items())
                    key = tuple(sorted(rounded_counts.items()))
                    if key not in noisy_laws:
                        noisy_laws[key] = forward(rounded_counts, L)
                    candidate_laws.append(noisy_laws[key])
                    accepted += 1
                    alternatives += H != h
                assert all(max(masses) <= 4 * min(masses) for masses in zip(*candidate_laws))
    assert alternatives > 0
    return accepted, alternatives

def bits(x):return max(0,(x-1).bit_length())
def floor(x):return x.numerator//x.denominator
def toward(x,scale):
    if x<0:return -toward(-x,scale)
    return F(floor(x*scale),scale)
def log_approx(r,m):
    J=bits(64*m)+1
    scale=1<<bits(1024*m*J)
    x=toward((r-1)/(r+1),scale)
    power=x;total=F(0)
    for j in range(J):
        total+=toward(power/(2*j+1),scale)
        power=toward(toward(power*x,scale)*x,scale)
    return 2*total
def check_log():
    cases=0
    for m in (1,2,3,100,10000,10**9):
        for a in range(1,101):
            for b in (25,37,100):
                r=F(a,b)
                if not F(1,4)<=r<=4:continue
                approx=log_approx(r,m)
                assert abs(float(approx)-log(float(r)))<1/(4*m)+1e-15
                cases+=1
    return cases

def check_certificate():
    cases=0
    for M in range(2,61):
        b=bits(16*(M+1));cap=1<<b
        for t in (3,4,10,50,10000):
            W=0
            for r in range(1,M):
                # A conservative integer consequence of (2), m>=4096s.
                e=floor(F(4096,288)*(t+bits(r+1)-1))-2
                assert e>=t+2*log2(r+1)+8
                power=b+1+t-e
                w=1 if power<0 else 1<<power
                W+=w
                assert w>=1 and W<=cap//4
                cases+=1
    rng=Random(506); dyads=0
    for D in (2,4,16,64):
        for m in (1,100,10000):
            scale=1<<(bits(100*m*D+1)+1)
            for _ in range(20):
                a=[rng.randint(10,20) for _ in range(D)]
                q=[rng.randint(10,20) for _ in range(D)]
                p=[F(x,sum(a)) for x in a];r=[F(x,sum(q)) for x in q]
                assert all(F(1,4)<=x/y<=4 for x,y in zip(p,r))
                terms=[(y-x)**2/x for x,y in zip(p,r)]
                d=sum(terms);low=sum(toward(x,scale) for x in terms)
                assert 0<=d-low<=F(1,100*m)
                dyads+=1
    return cases,dyads

if __name__=='__main__':
    print('small singleton and alternative closure cases:',check_small(),flush=True)
    print('long lap candidates and noisy-law pairs:',check_laps(),flush=True)
    print('tight-band dense candidates and alternatives:',check_dense_band(),flush=True)
    print('bounded log checks (float reference):',check_log(),flush=True)
    print('prefix exponent and exact dyadic checks:',check_certificate(),flush=True)
