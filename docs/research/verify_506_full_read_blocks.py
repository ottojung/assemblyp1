#!/usr/bin/env python3
"""Finite verifier for full-read-blocks-506.md (standard library only).

Exact Fraction/integer arithmetic except lines labelled numeric.
Checks are evidence for finite instances only; the all-parameter
statements are the proofs in the note.
"""
import math
import random
from fractions import Fraction
from collections import Counter

rng = random.Random(20261211)

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")

# ---------- 1. channel and Bernstein constants (exact) ----------
mu = Fraction(19,20)**2 + 3*Fraction(1,60)**2
p_ne = 2*Fraction(19,20)*Fraction(1,60) + 2*Fraction(1,60)**2
beta = Fraction(29,813)
alpha = Fraction(59,56)
check(mu == Fraction(271,300) and p_ne == Fraction(29,900), "channel constants mu=271/300, p_ne=29/900 (exact)")
denom = 24*alpha**4 + Fraction(8,3)*alpha**2
check(denom <= 33, f"pair Bernstein denominator 24*alpha^4+8/3*alpha^2={float(denom):.4f}<=33 (exact {denom})")
check(24000 >= 727*33, "24000/33>=727: 24000>=727*33=23991 (exact)")
check(10000*3-28000 == 2000 and 2000 > 0, "spectrum dominance: 24000(t+lnL)>=14000(t+2+lnL) for t>=3 (exact margin 2000 at t=3)")
check(2**(726*3-2) >= 34, "union bound: 34<=2^(726t-2) for t>=3 (exact integers)")

# ---------- helpers ----------
def acag(s,m2,t,m4):
    return ['A']*s+['C']*m2+['A']*t+['G']*m4

def q_direct(S,d,a,b):
    L=len(S)
    return sum(1 for x in range(L) if S[x]==a and S[(x+d)%L]==b)

def overlap_interval(x,length1,s,length2):
    return max(0, min(x+length1, s+length2)-max(x,s))

def spectrum(word,k):
    L=len(word); c=Counter()
    for x in range(L):
        c[tuple(word[(x+i)%L] for i in range(k))]+=1
    return c

# ---------- 2. ACAG 9-mer spectrum formulas ----------
def check_acag_spectrum(s,m2,t,m4):
    L=s+m2+t+m4; SA=s+t
    S=acag(s,m2,t,m4); D=spectrum(S,9)
    exp={}
    exp[tuple('A'*9)]=SA-16
    exp[tuple('C'*9)]=m2-8
    exp[tuple('G'*9)]=m4-8
    for j in range(1,9):
        exp[tuple('A'*j+'C'*(9-j))]=exp.get(tuple('A'*j+'C'*(9-j)),0)+1
        exp[tuple('C'*j+'A'*(9-j))]=exp.get(tuple('C'*j+'A'*(9-j)),0)+1
        exp[tuple('A'*j+'G'*(9-j))]=exp.get(tuple('A'*j+'G'*(9-j)),0)+1
        exp[tuple('G'*j+'A'*(9-j))]=exp.get(tuple('G'*j+'A'*(9-j)),0)+1
    # zero-count entries (SA-16 etc could be 0 only if blocks tiny; our tests keep >0)
    exp={k:v for k,v in exp.items() if v>0}
    assert D==exp, (s,m2,t,m4, {k:(D.get(k),exp.get(k)) for k in set(D)|set(exp) if D.get(k)!=exp.get(k)})
for params in [(9,9,9,9),(20,15,30,25),(100,200,150,180),(9,50,60,9),(300,250,400,200)]:
    check_acag_spectrum(*params)
check(True, "ACAG 9-mer spectrum formulas (A^9=SA-16, C^9=m2-8, G^9=m4-8, 32 boundary windows) on 5 parameter sets (exact)")

# not R1: vertex A^8 has the two non-loop exits A^8C, A^8G
S=acag(20,15,30,25); D=spectrum(S,9)
check(D[tuple('A'*8+'C')]==1 and D[tuple('A'*8+'G')]==1, "ACAG: A^8 has non-loop exits A^8C and A^8G, so R1 fails (exact)")

# ---------- 3. realization lemma, scaled-down k=3 exhaustive ----------
def canonical(word):
    L=len(word)
    rots=[tuple(word[i:]+word[:i]) for i in range(L)]
    return min(rots)

def realizations_k3(s,m2,t,m4):
    # de Bruijn graph on 2-mers, edges are 3-mers with multiplicity from the word
    S=acag(s,m2,t,m4); L=len(S)
    edges=Counter()
    for x in range(L):
        edges[tuple(S[(x+i)%L] for i in range(3))]+=1
    verts=sorted({e[:2] for e in edges}|{e[1:] for e in edges})
    classes=set()
    # DFS over trails using each edge once; start fixed at first edge label to cut rotations:
    start=min(edges)  # lexicographically smallest 3-mer present (multiplicity>=1)
    rem=dict(edges)
    # trail as list of letters: start edge gives first 3 letters, each next edge adds one letter
    def dfs(cur, word):
        if len(word)==L+2:
            if cur==tuple(word[:2]):
                classes.add(canonical(word[:L]))
            return
        for e in list(rem.keys()):
            if rem[e]>0 and e[:2]==cur:
                rem[e]-=1
                dfs(e[1:], word+[e[2]])
                rem[e]+=1
    rem[start]-=1
    dfs(start[1:], list(start))
    return classes

def is_acag_split(word,m2,m4,SA):
    # word (linear representative) is a rotation of A^s C^m2 A^(SA-s) G^m4 for some s
    L=len(word)
    for s in range(2,SA-1):
        if canonical(word)==canonical(acag(s,m2,SA-s,m4)):
            return True
    return False

tot=0
for (s,m2,t,m4) in [(3,4,5,3),(4,3,3,5),(3,3,3,3)]:
    cls=realizations_k3(s,m2,t,m4); SA=s+t
    tot+=len(cls)
    assert all(is_acag_split(list(w),m2,m4,SA) for w in cls), (s,m2,t,m4,cls)
    assert len(cls)==SA-3, (s,m2,t,m4,len(cls),SA)  # s=2..SA-2
check(True, f"realization lemma at k=3: exhaustive Eulerian enumeration, {tot} classes total, all ACAG splits s=2..SA-2 (exact finite)")

# ---------- 4. pair formula Q_{m4+x}(G,C) = interval overlap ----------
bad=0; tot=0
for _ in range(120):
    m2=rng.randint(1,60); m4=rng.randint(1,60); SA=rng.randint(2,80)
    s=rng.randint(1,SA-1); t=SA-s; L=SA+m2+m4
    S=acag(s,m2,t,m4)
    for x in range(0,L-m4+1, max(1,(L-m4)//7)):
        tot+=1
        if q_direct(S,(m4+x)%L,'G','C') != overlap_interval(x,m4,s,m2):
            bad+=1
check(bad==0, f"pair formula Q_(m4+x)(G,C)=overlap([x,x+m4),[s,s+m2)) on {tot} random instances (exact)")

# right-edge corollary
bad=0; tot=0
for _ in range(120):
    m2=rng.randint(1,60); m4=rng.randint(1,60); SA=rng.randint(2,80)
    s=rng.randint(1,SA-1); t=SA-s; L=SA+m2+m4; a=min(m2,m4); e=s+m2
    S=acag(s,m2,t,m4)
    for x in range(max(0,e-a), e+1):
        if x>L-m4: continue
        tot+=1
        if q_direct(S,(m4+x)%L,'G','C') != e-x:
            bad+=1
check(bad==0, f"right-edge formula Q=e-x on [e-a,e] in {tot} instances (exact)")

# ---------- 5. grid injectivity (finite instances, overlap formula) ----------
def qvec_formula(s,m2,m4,L,W):
    xs=[]; j=0
    while j*W < L-m4:
        xs.append(j*W); j+=1
    return tuple(overlap_interval(x,m4,s,m2) for x in xs)

sets_tested=0; bad=0
for trial in range(24):
    L=rng.choice([1600,2000,2400])
    lo=-(-L//8)
    # random composition each >=lo
    while True:
        cuts=sorted(rng.sample(range(lo,L-3*lo),3))
        ms=[cuts[0],cuts[1]-cuts[0],cuts[2]-cuts[1],L-cuts[2]]
        if min(ms)>=lo: break
    s0,m2,t0,m4=ms; SA=s0+t0; W=L//16
    seen=set()
    for s in range(8,SA-7):
        v=qvec_formula(s,m2,m4,L,W)
        if v in seen: bad+=1
        seen.add(v)
    sets_tested+=1
    # cross-check formula vs direct word computation at grid lags for a few s
    for s in [s0, s0+1, SA//2]:
        S=acag(s,m2,SA-s,m4)
        xs=[]; j=0
        while j*W < L-m4:
            xs.append(j*W); j+=1
        direct=tuple(q_direct(S,(m4+x)%L,'G','C') for x in xs)
        assert direct==qvec_formula(s,m2,m4,L,W)
check(bad==0, f"grid-lag injectivity over ALL splits s in [8,SA-8] on {sets_tested} balanced parameter sets, L=1600..2400 (exact finite; formula cross-checked vs direct)")

# ---------- 6. not-(H) and D_h for ACAG examples ----------
def maxW(S):
    L=len(S); ka=max(1,math.ceil(math.log(L)))
    powers=[beta**i for i in range(ka+1)]
    best=Fraction(0)
    for d in range(1,L):
        tot=Fraction(0)
        for x in range(L):
            h=sum(1 for i in range(ka) if S[x+i if x+i<L else x+i-L]!=S[(x+d+i)%L])
            tot+=powers[h]
        if tot>best: best=tot
    return best,ka

for params in [(100,120,110,130)]:
    S=acag(*params); L=len(S); mw,ka=maxW(S)
    check(mw>Fraction(L,10), f"ACAG {params}: max W_d={float(mw):.2f}>L/10={L/10} at k_a={ka}, so not (H) (exact Fraction)")
# audit block word at k_a (not k_s)
S=list("A"*9+"B"+"A"*9+"C"+"A"*9+"D") if False else None
# use letters C,G,T as B,C,D of audit example (alphabet names irrelevant)
S=['A']*9+['C']+['A']*9+['G']+['A']*9+['T']
mw,ka=maxW(S)
check(ka==4 and mw>Fraction(len(S),10), f"audit block word A^9CA^9GA^9T at k_a=4: maxW={float(mw):.3f}>3 (exact Fraction; reproduces dispatch-audit finding)")

# D_h = 4h for h < min block
S=acag(300,250,400,200); L=len(S); lo=min(300,250,400,200)
ok=all(sum(1 for x in range(L) if S[x]!=S[(x+h)%L])==4*h for h in range(1,50))
check(ok, "ACAG balanced example: D_h=4h>=4 for h=1..49 (< min block), so no total-defect-1 period h<L/8 (exact)")

# ---------- 7. excursion family: generic lag table + finite obstruction instance ----------
def excursion(a1,a2,a3,order=('C','G','T')):
    parts=[]
    for a,ch in zip((a1,a2,a3),order):
        parts+=['A']*a+[ch]
    return parts

def marker_positions(S,order):
    return {ch:S.index(ch) for ch in order}

# generic table at lags avoiding ordered marker distances
bad=0; tot=0
for _ in range(6):
    L=900; a1=rng.randint(150,400); a2=rng.randint(150,400); a3=L-3-a1-a2
    if a3<150: continue
    S=excursion(a1,a2,a3); pos=marker_positions(S,('C','G','T'))
    dists=set()
    for u in pos.values():
        for v in pos.values():
            if u!=v: dists.add((v-u)%L)
    for d in range(1,L):
        if d in dists: continue
        tot+=1
        if q_direct(S,d,'A','A')!=L-6: bad+=1
        for ch in 'CGT':
            if q_direct(S,d,'A',ch)!=1: bad+=1
            if q_direct(S,d,ch,'A')!=1: bad+=1
            if q_direct(S,d,ch,ch)!=0: bad+=1
            for ch2 in 'CGT':
                if ch2!=ch and q_direct(S,d,ch,ch2)!=0: bad+=1
check(bad==0, f"excursion generic-lag table (Q_AA=L-6, Q_A,X=Q_X,A=1, marker-marker=0 off distance set) in {tot} lag instances (exact)")

# two balanced excursion words, same spectrum, same Q on a fixed lag set D, different classes
L=1600; lo=-(-L//8)
Dset=set((j*L)//16 for j in range(1,16))
def dists_of(a1,a2,a3,order):
    S=excursion(a1,a2,a3,order); pos=marker_positions(S,order)
    return {(v-u)%L for u in pos.values() for v in pos.values() if u!=v}, S
found=[]
a1=lo
while len(found)<2 and a1<=L//3:
    a2=lo
    while len(found)<2 and a2<=L//3:
        a3=L-3-a1-a2
        if a3>=lo:
            ds,S=dists_of(a1,a2,a3,('C','G','T'))
            if not (ds & Dset):
                found.append((a1,a2,a3,S))
        a2+=37
    a1+=41
assert len(found)==2, found
(S1,S2)=found[0][3],found[1][3]
assert spectrum(S1,9)==spectrum(S2,9)
assert canonical(S1)!=canonical(S2)
for d in sorted(Dset):
    for a in 'ACGT':
        for b in 'ACGT':
            assert q_direct(S1,d,a,b)==q_direct(S2,d,a,b), (d,a,b)
check(True, f"excursion obstruction instance L=1600: two balanced words {found[0][:3]} vs {found[1][:3]} share 9-mer spectrum and all pair counts on 15 fractional lags, distinct rotation classes (exact)")

# ---------- 8. counts of balanced ACAG classes ----------
def count_comp(L,lo):
    n=0
    for s in range(lo,L):
        for m2 in range(lo,L):
            for t in range(lo,L):
                if L-s-m2-t>=lo: n+=1
    return n
for L in [64,100,160]:
    lo=-(-L//8)
    from math import comb
    assert count_comp(L,lo)==comb(L-4*lo+3,3)
check(True, "balanced ACAG class count = C(L-4*ceil(L/8)+3,3) for L=64,100,160 (exact enumeration)")

# ---------- 9. numeric inequalities (labelled numeric) ----------
ok=all(L/40 >= math.ceil(math.log(L)) for L in range(1600,20001,37))
check(ok, "numeric: L/40>=ceil(ln L) for L=1600..20000 grid (floating point, evidence only)")
ok=all(math.sqrt(L/math.log(L)) < L/8 for L in range(2000,20001,37))
check(ok, "numeric: sqrt(L/lnL)<L/8 for L>=2000 grid (floating point, evidence only)")

print("OK: all full-read blocks checks passed")
