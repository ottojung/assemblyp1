"""Exact finite-field and marginal checks for growing-degree length collisions."""
from itertools import combinations,product
from math import comb,isqrt
from fractions import Fraction
from random import Random

def mul(a,b,p,k):
    out=0
    while b:
        if b&1:out^=a
        b>>=1
        a<<=1
        if a>>k:a^=p
    return out

def power(a,n,p,k):
    out=1
    while n:
        if n&1:out=mul(out,a,p,k)
        a=mul(a,a,p,k);n>>=1
    return out

def factors(m):
    out=[];p=2
    while p*p<=m:
        if m%p==0:
            out.append(p)
            while m%p==0:m//=p
        p+=1
    if m>1:out.append(m)
    return out

def trace(a,p,k):
    s=0
    for _ in range(k):
        s^=a
        a=mul(a,a,p,k)
    assert s in (0,1)
    return s

def powers(p,k,n):
    a=1;out=[]
    for _ in range(n):
        out.append(a);a=mul(a,2,p,k)
    return out

def rolling_distinct(w,L):
    # All cyclic length-L windows distinct; exact bit rolling.
    h=len(w); x=0; mask=(1<<L)-1
    for i in range(L):x=(x<<1)|w[i]
    seen={x}
    for i in range(1,h):
        x=((x<<1)&mask)|w[(i+L-1)%h]
        assert x not in seen
        seen.add(x)
    assert len(seen)==h

def bitvec(w):
    raw=bytearray((len(w)+7)//8)
    for i,a in enumerate(w):
        if a:raw[i//8]|=1<<(i%8)
    return int.from_bytes(raw,'little')

def rotr(x,h,d):
    return ((x>>d)|(x<<(h-d)))&((1<<h)-1)

def check_example(k,r,p):
    m=(1<<k)-1; L=2*k+1
    assert power(2,m,p,k)==1 and all(power(2,m//q,p,k)!=1 for q in factors(m))
    # The order m in a quotient ring of size m+1 implies that all nonzero
    # elements are units, hence the quotient is a field.
    ps=powers(p,k,m)
    assert len(set(ps))==m and 0 not in ps
    sparse=0
    for s in range(1,r+1):
        for J in combinations(range(2*k+3),s):
            a=0
            for j in J:a^=ps[j]
            assert a
            sparse+=1
    tm=sum(trace(1<<i,p,k)<<i for i in range(k))
    assert tm
    S=[(x&tm).bit_count()%2 for x in ps]
    T=[S[(j+2*(j%2))%m] for j in range(2*m)]
    rolling_distinct(S,L-1);rolling_distinct(T,L-1)
    a,b=bitvec(S),bitvec(T)
    A=[rotr(a,m,d) for d in range(L)]
    B=[rotr(b,2*m,d) for d in range(L)]
    shapes=0
    for s in range(1,r+1):
        for tail in combinations(range(1,L),s-1):
            x,y=a,b
            for d in tail:
                x&=A[d];y&=B[d]
            assert x.bit_count()==1<<(k-s)
            assert y.bit_count()==2*x.bit_count()
            shapes+=1
    labelled=0
    rng=Random(506+k)
    for _ in range(30):
        s=rng.randrange(1,r+1)
        I=sorted(rng.sample(range(L),s))
        u=[rng.randrange(2) for _ in I]
        pS=F_count(S,I,u);pT=F_count(T,I,u)
        assert pS==pT==Fraction((1<<(k-s))-int(not any(u)),m)
        labelled+=1
    return sparse,shapes,labelled,m,2*m

def F_count(w,I,u):
    h=len(w)
    return Fraction(sum(all(w[(j+d)%h]==a for d,a in zip(I,u))
                        for j in range(h)),h)

def check_counting():
    cases=0
    assert 17**8 < 2*16**8
    for k in range(128,1025):
        r=k//32;D=2*k+2
        num=sum(comb(D+1,s) for s in range(1,r+1))
        assert D*num<isqrt((1<<k)-1)
        # Independent simple integer bound on the count, with ceiling
        # exponent replacing the fractional exponent in the note.
        assert num <= 16**r * 2**((D+8)//8)
        cases+=1
    return cases

if __name__=='__main__':
    print('primitive-element counting cases:',check_counting(),flush=True)
    for k,r,p in ((8,3,0x11d),(10,4,0x41b),(12,4,0x1053),(14,5,0x405f),(16,5,0x100d7)):
        print('k,r,poly',k,r,hex(p),'sparse,shapes,labelled,lengths:',
              check_example(k,r,p),flush=True)
