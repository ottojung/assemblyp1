"""Bounded exact checks for monotone rounded spectra and lap certificates."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import gcd, lcm

def spectrum(w,L):
    return Counter((w+w)[i:i+L] for i in range(len(w)))

def rounded(x):
    assert x>=0
    return (2*x.numerator+x.denominator)//(2*x.denominator)

def ceil(x): return -(-x.numerator//x.denominator)

def counts(z,H): return {w:rounded(H*p) for w,p in z.items()}

def balanced(c):
    b=Counter()
    for w,v in c.items():
        b[w[:-1]]+=v; b[w[1:]]-=v
    return all(v==0 for v in b.values())

def eligible_direct(z,L,U):
    q=min(z.values())
    out=[]
    for H in range(L,U+1):
        if F(7,8)<=H*q<=F(9,8):
            c=counts(z,H)
            if sum(c.values())==H and balanced(c):out.append(H)
    return out

def eligible_events(z,L,U):
    assert z and len(z)<=U and sum(z.values())<=2 and min(z.values())>0
    events=[[] for _ in range(U+1)]
    for w,p in z.items():
        for j in range(1,rounded(U*p)+1):
            H=ceil(F(2*j-1,2)/p)
            assert 1<=H<=U
            events[H].append(w)
    assert sum(map(len,events))<=3*U
    b=Counter(); bad=total=0; out=[]; cs=Counter()
    q=min(z.values())
    for H in range(1,U+1):
        for w in events[H]:
            cs[w]+=1; total+=1
            for v,delta in ((w[:-1],1),(w[1:],-1)):
                bad-=int(b[v]!=0); b[v]+=delta; bad+=int(b[v]!=0)
        assert cs==Counter({w:v for w,v in counts(z,H).items() if v})
        assert bad==sum(v!=0 for v in b.values())
        if H>=L and total==H and bad==0 and F(7,8)<=H*q<=F(9,8):
            out.append(H)
    return out

def cycles(diff):
    assert balanced(diff)
    succ={}
    for w,c in diff.items():
        if not c:continue
        assert c>0 and w[:-1] not in succ
        succ[w[:-1]]=(w,w[1:],c)
    out=[]; remaining=set(succ)
    while remaining:
        start=next(iter(remaining)); v=start; es=[]; wt=succ[v][2]
        while v in remaining:
            remaining.remove(v)
            w,v,c=succ[v]; assert c==wt; es.append(w)
        assert v==start
        out.append(es)
    return out

def periodic(w,p):
    return all(w[i]==w[i+p] for i in range(len(w)-p))

def pattern(w,periods):
    D={}
    for p in periods:
        i=next(i for i in range(len(w)-p) if w[i]!=w[i+p])
        D[i]=w[i]; D[i+p]=w[i+p]
    off=min(D)
    return tuple(sorted((i-off,a) for i,a in D.items()))

def matches(w,P,j=0):
    return all(w[j+i]==a for i,a in P)

def find_pattern(support,L,periods,Q=4):
    q=lcm(*periods)
    if q<=L//2:
        w=next(w for w in support if w[0]!=w[q])
        return ((0,w[0]),(q,w[q]))
    assert len(periods)<=Q and all(4*p+2<=L for p in periods)
    W=L//2
    w=next(w[:W] for w in support if not any(periodic(w[:W],p) for p in periods))
    return pattern(w,periods)

def canonical(w):return min(w[i:]+w[:i] for i in range(len(w)))
def primitive(w):return len({w[i:]+w[:i] for i in range(len(w))})==len(w)

def check_word(w,L,U,rng,perturb=True):
    h=len(w); c=spectrum(w,L)
    assert primitive(w) and min(c.values())==1
    z={x:F(v,h)+(F(rng.choice((-1,0,1)),128*U) if perturb else 0)
       for x,v in c.items()}
    assert max(abs(z[x]-F(v,h)) for x,v in c.items())<=F(1,128*U)
    Hs=eligible_events(z,L,U)
    assert Hs==eligible_direct(z,L,U) and h in Hs and counts(z,h)==c
    for H in Hs:
        cH=counts(z,H)
        assert all(cH[x]==1 for x,v in c.items() if v==1)
    if len(Hs)==1:return 1,0,0,0
    lo,hi=counts(z,Hs[0]),counts(z,Hs[-1])
    diff={x:hi[x]-lo[x] for x in c}
    assert all(v>=0 and (not v or c[x]>=2) for x,v in diff.items())
    # Our caller checks heavy-out uniqueness or knows the singleton class.
    cs=cycles(diff)
    periods=sorted({len(es) for es in cs})
    for es in cs:
        for x in es:assert periodic(x,len(es))
    assert min(b-a for a,b in zip(Hs,Hs[1:]))>=min(periods)
    pat=0
    if lcm(*periods)<=L//2 or len(periods)<=4 and all(4*p+2<=L for p in periods):
        P=find_pattern(c,L,periods)
        span=P[-1][0]
        assert span<=L//2
        assert all(not matches(x,P,j) for x,v in diff.items() if v
                   for j in range(L-span))
        d=sum(v for x,v in c.items() if matches(x,P))
        assert d>=1
        assert all(sum(v for x,v in counts(z,H).items() if matches(x,P))==d for H in Hs)
        pat=1
    return len(Hs),len(cs),pat,int(len(periods)>1)

def check_small():
    rng=Random(506)
    cases=cands=cs=patterns=0
    for h in range(2,11):
        words={canonical(w) for w in map(''.join,product('01',repeat=h))}
        for L in range(2,h+1):
            fibres=defaultdict(list)
            for w in words: fibres[tuple(sorted(spectrum(w,L).items()))].append(w)
            for ws in fibres.values():
                if len(ws)!=1 or not primitive(ws[0]):continue
                w=ws[0]
                a,b,c,_=check_word(w,L,h+3,rng)
                cases+=1;cands+=a;cs+=b;patterns+=c
    return cases,cands,cs,patterns

def check_long_examples():
    rng=Random(42)
    cases=multi=patterns=0
    for L in (8,11,16,21):
        for h in (70,100,180):
            w='0'*(h-1)+'1'
            a,b,c,m=check_word(w,L,h+30,rng,False)
            assert a>1 and b==1 and c==1
            cases+=1; patterns+=c; multi+=m
    for b in (30,60,100,160):
        L=11; w='0'*(b+5)+'12'*b
        a,c,p,m=check_word(w,L,len(w)+60,rng,False)
        assert a>1 and c==2 and p==1 and m
        cases+=1; patterns+=p;multi+=m
    return cases,patterns,multi

def check_period_lemma():
    cases=0
    for h in range(5,13):
        for w in map(''.join,product('01',repeat=h)):
            if not primitive(w):continue
            for W in range(3,min(h,9)+1):
                P=list(range(1,(W-1)//2+1))
                if P:
                    ws=[(w+w)[i:i+W] for i in range(h)]
                    assert any(not any(periodic(x,p) for p in P) for x in ws)
                    cases+=1
    # Explicit incompatible short periods; common lcm 30>W.
    w='0'*30+'12'*20+'012'*20+'01234'*20
    P=(1,2,3,5); W=11
    x=next(x for x in spectrum(w,W) if not any(periodic(x,p) for p in P))
    pat=pattern(x,P)
    assert len(pat)<=2*len(P) and pat[-1][0]<W
    return cases

def check_event_random():
    rng=Random(1)
    cases=0
    for U in range(2,50):
        for _ in range(20):
            L=2
            ws=rng.sample([''.join(p) for p in product('0123',repeat=L)],min(U,rng.randrange(1,17)))
            ns=[rng.randrange(1,20) for w in ws]
            z=dict(zip(ws,[F(x,sum(ns))*F(rng.randrange(1,9),4) for x in ns]))
            if sum(z.values())>2:continue
            assert eligible_events(z,L,U)==eligible_direct(z,L,U)
            cases+=1
    return cases

def check_arithmetic():
    cases=0; overlap=0
    for Q in range(1,5):
        R=2**(2*Q);K=8*Q*Q*R*R+2
        for L in range(2,101):
            for b in range(L//2+1):
                q=L-b
                for d in (1,2,L,3*L):
                    assert F((2*Q)**2*R**2,q)+F(d*d,q*q)<=F(K*d*d,L)
                    cases+=1
            # Sample a bounded collection of coordinate patterns.
            for r in range(1,min(2*Q,L//2+1)+1):
                ds=tuple(range(r))
                assert len({a-b for a in ds for b in ds})<=r*r
                overlap+=1
    for U in range(2,100):
        for h in range(2,U+1):
            for d in (1,h):
                for sign in (-1,1):
                    z=F(d,h)+sign*F(d,16*U*U)
                    assert abs(F(d)/z-h)<F(1,2)
            for H in range(h+1,U+1):
                assert F(1,h)-F(1,H)>=F(H-h,U*U)
                cases+=1
    return cases,overlap

if __name__=='__main__':
    print('small singleton, eligible lengths, cycles, patterns:',check_small(),flush=True)
    print('long lap examples, annihilating patterns, multiple periods:',check_long_examples(),flush=True)
    print('primitive periodic-window cases:',check_period_lemma(),flush=True)
    print('random event sweeps:',check_event_random(),flush=True)
    print('variance/rounding/spacing and overlap arithmetic:',check_arithmetic(),flush=True)
