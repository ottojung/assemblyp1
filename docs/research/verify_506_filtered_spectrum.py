"""Bounded checks of the rare-filter spectrum reconstruction proof candidate."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

def windows(w, length):
    return [(w[i:]+w[:i])[:length] for i in range(len(w))]

def recover(cluster, length, q):
    # Exact oracle model of all count queries. Tests logic, not concentration.
    def count(p):
        return sum(all(w[i] == a for i,a in p) for w in cluster)
    leaves = [()]
    for i in range(length):
        next_leaves = []
        for p in leaves:
            ext = [p+((i,a),) for a in range(4)]
            pos = [r for r in ext if count(r)>0]
            assert sum(count(r) for r in pos)==count(p)
            next_leaves.extend(pos if len(pos)>1 else [p])
        leaves = next_leaves
        assert len(leaves)<=q
        assert all(len(p)<=q-1 for p in leaves)
    result = {}
    for p in leaves:
        c=count(p)
        w=[]
        for i in range(length):
            fixed=dict(p)
            if i in fixed:
                w.append(fixed[i])
            else:
                counts=[count(p+((i,a),)) for a in range(4)]
                assert sorted(counts)==[0,0,0,c]
                w.append(counts.index(c))
        result[tuple(w)]=c
    assert result == dict(Counter(cluster))
    return result

def check_clusters():
    cases=0
    for h in range(2,10):
        for w in product(range(2),repeat=h):
            for length in range(2,h+1):
                if 5*h>=6*length:
                    continue
                ws=windows(w,length)
                spectrum=Counter(ws)
                recovered={}
                # Any threshold cluster is a union of complete window types.
                # Use clean Hamming scores as a simple deterministic proxy.
                for anchor in set(ws):
                    for r in (0,1,length):
                        cluster=[x for x in ws if sum(a!=b for a,b in zip(anchor,x))<=r]
                        result=recover(cluster,length,len(cluster))
                        assert all(spectrum[x]==c for x,c in result.items())
                        recovered.update(result)
                        cases+=1
                assert recovered==dict(spectrum)
    return cases

def check_constants():
    cases=0
    for q in range(1,45):
        r=2**q
        a=q+32
        k0=10+(4096*(q+1)-1).bit_length()
        k1=q+10+(4096*(q+1)*4**q-1).bit_length()
        for h in range(2,201):
            bh=(h-1).bit_length()
            assert 4*(q+1)*F(1,2**(k0*bh))<=F(1,1024*h**4)
            assert 2*(q+1)*(4*h)**q*F(1,2**(k1*bh))<=F(1,1024*h**4)
            assert F(1,16*h)+F(9,1024*h)<F(1,8*h)
            e=F(1,1024*r*h)
            v=F(q+1,h)
            assert e**2/(2*(v+e/3))>=F(1,2*(q+2)*(1024*r)**2*h)
            u=F(1,16*h)
            assert u**2/(2*(r*r*v+2*r*u/3))>=F(1,512*r*r*(q+2)*h)
            assert F(3,64*h**2)+F(1,h**15)<F(1,16)
            assert bh*bh<=4*h
            for length in range(max(2,5*h//6+1),h+1):
                b=(length-1).bit_length()
                assert 4*length*F(1,2**(2*a*b))<=F(1,1024*h**4)
                assert F(1,2**(2*a*b))<=e
                cases+=1
    return cases

if __name__=="__main__":
    print("complete-window cluster cases:",check_clusters(),flush=True)
    print("Bernstein, coverage and arithmetic cases:",check_constants(),flush=True)
