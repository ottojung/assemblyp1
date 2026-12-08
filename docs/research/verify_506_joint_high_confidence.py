#!/usr/bin/env python3
"""Check fixed-L joint-exponent estimates on explicit rays.

The analytic proof works for any joint sequence; the decimal checks
below only verify the normalizations and moment cancellations for
specific rays. No samples of astronomical size are actually generated.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from verify_unknown_length_structure import counts
from verify_506_compressed_cactus import compressed_singleton
from verify_506_fixed_L_exact_minimax import tensor, transform, info

def dec(x):
    x=F(x)
    return D(x.numerator)/D(x.denominator)

def check_ray(c,k,L,e):
    assert compressed_singleton(c)
    words,M,den=tensor(L,e)
    a=3 if not e else 4
    I=F(L) if not e else info(c,k,words,M,den)
    assert I is not None and I>0
    for Btarget in (10**4,10**8,10**16):
        Delta=sum(k.values())
        m=(Btarget-sum(c.values()))//Delta-1
        d=c+Counter({x:m*v for x,v in k.items()})
        d1=d+k
        g,h=sum(d.values()),sum(d1.values())
        assert compressed_singleton(d) and compressed_singleton(d1)
        with localcontext() as ctx:
            ctx.prec=180
            p=[D(x)/D(g*den) for x in transform(d,words,M)]
            q=[D(x)/D(h*den) for x in transform(d1,words,M)]
            assert all(bool(x)==bool(y) for x,y in zip(p,q))
            pairs=[(x,y) for x,y in zip(p,q) if x]
            rho=sum((x*y).sqrt() for x,y in pairs)
            H2=sum((x.sqrt()-y.sqrt())**2 for x,y in pairs)/2
            assert abs(rho+H2-1)<D("1e-170")
            B=D(h)
            scale=B**a
            J=dec(I)
            expected=J/8
            relH=abs(scale*H2/expected-1)
            tilt=[((x*y).sqrt()/rho,(y/x).ln()) for x,y in pairs]
            mu=sum(w*z for w,z in tilt)
            var=sum(w*(z-mu)**2 for w,z in tilt)
            assert var>=0
            assert relH<D("0.02")
            # For nearby categorical laws the tilted mean is third order,
            # while the variance is first order in the information.
            assert abs(scale*mu/J)<D("0.02")
            assert abs(scale*var/J-1)<D("0.02")
            for s in (B.ln(),B**3,B**50):
                n=scale*s
                # Jensen lower bound, turned into an upper bound on
                # negative log risk. The variance correction is O(s^-1/2).
                exponent=(-n*rho.ln()+D(2).ln()+
                    (n*abs(mu)+(n*var).sqrt())/2)/s
                rel=exponent/expected-1
                assert rel>=-D("0.02")
                if s>=B**3:
                    assert abs(rel)<D("0.02")
            print("L",L,"eps",e,"G",g,"I",I,
                  "B^a H2/(I/8)",f"{scale*H2/expected:.9f}",
                  "B^a tilted mean/I",f"{scale*mu/J:.3e}",
                  "B^a tilted var/I",f"{scale*var/J:.9f}",flush=True)

def main():
    for L in (2,3,4):
        c=counts("A"*(L+2)+"C",L)
        k=Counter({"A"*L:1})
        for e in (F(0),F(1,4),F(1,2)):
            check_ray(c,k,L,e)
    check_ray(Counter({"AC":2,"CG":2,"GA":2,"AA":1}),
              Counter({"AC":1,"CG":1,"GA":1}),2,F(1))
    print("PASS: 30 explicit ray/scale checks, 90 joint confidence scales")
if __name__=="__main__":
    main()
