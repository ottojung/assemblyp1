"""Bounded exact checks, not a proof, of the all-length rare-filter candidate."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random

def ceil_log(x): return (x-1).bit_length()

def check_pilot():
    cases=0
    for q in range(1,25):
        for h in range(2,250):
            for length in {2, max(2,h//2), h}:
                H=length
                seq=[]
                while H<h:
                    seq.append(H)
                    H*=2
                seq.append(H)
                assert h<=H<2*h
                # Every allowed first acceptance is a valid coarse scale.
                for chosen in seq:
                    if chosen<=F(h,16*q):
                        continue
                    U=16*q*chosen
                    assert h<U<32*q*h
                    cases+=1
                for chosen in seq:
                    eta=F(1,2**(2*(q+32)*ceil_log(chosen)))
                    assert eta<=F(1,64*chosen)
                    if chosen<=F(h,16*q):
                        assert F(q,h)+eta<=F(1,8*chosen)
                assert F(1-eta,h)>=F(1,2*H) # final trial H
    return cases

def check_grids():
    rng=Random(506)
    cases=0
    for q in range(1,33):
        for _ in range(300):
            # Scale a=1 and remove common p0 L.
            close=[F(rng.randrange(-12,16*(q+1)*12),12) for _ in range(q-1)]
            close.insert(0,F(rng.randrange(-12,13),12))
            far=[F(16*q+15)+F(rng.randrange(1,40),12) for _ in range(3)]
            means=close+far
            grids=[[8*j+4 for j in range(q+1)],
                   [8*j+4 for j in range(q+1,2*q+2)]]
            stable=[]
            for grid in grids:
                opts=[v for v in grid if all(abs(x-v)>3 for x in means)]
                assert opts
                stable.append(opts)
            for lo in stable[0]:
                for hi in stable[1]:
                    lower={i for i,x in enumerate(means) if x<=lo}
                    upper={i for i,x in enumerate(means) if x<=hi}
                    assert 0 in lower and lower<=upper and len(upper)<=q
                    cases+=1
    return cases

def check_constants():
    cases=0
    for q in range(1,40):
        R=2**q
        V=32*q*(q+1)
        assert 24*(q+1)*F(14,15)**2-F(14,15)>16*q+15
        cf=128*(q+1)*V*(1024*R)**2
        cc=2**18*R**2*V
        assert F(2*(q+1)*V*(1024*R)**2,cf)==F(1,64)
        assert F(4096*R**2*V,cc)==F(1,64)
        for U in range(2,300):
            b=ceil_log(U)
            eta=F(1,2**(2*(q+32)*b))
            assert 2*U*eta<=F(1,1024*U**4)
            assert eta<=F(1,1024*R*U**2)
            assert F(1,16*U)+F(9,1024*U)<F(1,8*U)
            e=F(1,1024*R*U)
            assert e**2/(2*(F(V,U)+e/3))>=F(1,2*(V+1)*(1024*R)**2*U)
            u=F(1,16*U)
            assert u**2/(2*(F(R**2*V,U)+2*R*u/3))>=F(1,512*R**2*(V+1)*U)
            assert F(3,64*U**2)+F(1,U**15)+F(1,32)+F(1,1024*U**4)<F(1,16)
            assert b*b<=4*U
            assert F(25,1024*U**2)<F(1,8*U**2)
            cases+=1
    return cases

def windows(w,length):
    return [(w[i:]+w[:i])[:length] for i in range(len(w))]

def check_mass_recovery():
    rng=Random(20261211)
    cases=0
    for h in range(2,10):
        for w in product(range(2),repeat=h):
            for length in range(2,h+1):
                ws=windows(w,length)
                counts=Counter(ws)
                if 1 not in counts.values():
                    continue # only test the count-one premise, not claim all words have it
                U=16*h
                estimates={}
                for anchor in set(ws):
                    cluster=[x for x in ws if sum(a!=b for a,b in zip(anchor,x))<=1]
                    for x,c in Counter(cluster).items():
                        assert c==counts[x]
                        estimates[x]=F(c,h)+F(rng.choice((-1,0,1)),9*U)
                assert set(estimates)==set(counts)
                choice=min(estimates,key=estimates.get)
                assert counts[choice]==1
                z=F(1,h)+F(rng.choice((-1,0,1)),64*U**2)
                H=round(1/z)
                assert H==h
                assert {x:round(H*p) for x,p in estimates.items()}==dict(counts)
                cases+=1
    return cases

if __name__=="__main__":
    print("pilot scale cases:",check_pilot(),flush=True)
    print("two-grid containment cases:",check_grids(),flush=True)
    print("variance/guard cases:",check_constants(),flush=True)
    print("oracle spectrum cases:",check_mass_recovery(),flush=True)
