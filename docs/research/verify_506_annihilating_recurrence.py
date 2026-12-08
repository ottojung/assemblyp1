#!/usr/bin/env python3
"""Exact finite checks of the annihilating-recurrence separation lemma."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from verify_unknown_length_structure import counts,cycles,primitive,rotations
from verify_506_compressed_cactus import compressed_singleton
from verify_506_fixed_L_exact_minimax import tensor,transform
from verify_506_full_length_phases import inverse_stat

def poly(ps):
    a=[1]
    for p in sorted(set(ps)):
        b=a+[0]*p
        for i,x in enumerate(a):b[i+p]-=x
        a=b
    return a

def residual(w,a):
    return sum(z*("ACGT".index(w[i])+1) for i,z in enumerate(a))**2

def check(c,k,L,ps,e):
    a=poly(ps);P=len(a)-1;T=L-P
    assert T>0 and all(residual(w,a)==0 for w in k)
    d=c+k;g=sum(c.values());h=sum(d.values())
    M=sum(v*residual(w,a) for w,v in c.items())
    assert M>=1 and sum(v*residual(w,a) for w,v in d.items())==M
    words,K,den=tensor(L,e)
    F1={x:inverse_stat(i+1,1,e) for i,x in enumerate("ACGT")}
    F2={x:inverse_stat(i+1,2,e) for i,x in enumerate("ACGT")}
    def statistic(y):
        return sum(sum(z*F1[y[t+i]] for i,z in enumerate(a))**2-
                   sum(z*z*(F1[y[t+i]]**2-F2[y[t+i]]) for i,z in enumerate(a))
                   for t in range(T))/T
    # exact averaging over the complete noisy law
    z=[statistic(y) for y in words]
    for c0,G in ((c,g),(d,h)):
        Q=transform(c0,words,K)
        assert sum(Q)==G*den
        assert sum(F(v,G*den)*s for v,s in zip(Q,z))==F(M,G)
    print("EXACT RECURRENCE",L,"periods",ps,"M",M,"epsilon",e,"PASS",flush=True)

def find_examples():
    found={}
    for G in range(4,17):
        for xs in product("AC",repeat=G):
            s="".join(xs)
            if s!=min(rotations(s)) or not primitive(s):continue
            for L in range(2,min(6,G)+1):
                c=counts(s,L);cs=cycles(c) if compressed_singleton(c) else []
                if not cs:continue
                for subset in ([v] for v in cs):
                    ps=tuple(map(len,subset))
                    if sum(set(ps))<L and ("one",ps) not in found:
                        found[("one",ps)]=(c,Counter(w for v in subset for w in v),L,ps)
                if len(cs)>=2:
                    ps=tuple(sorted(map(len,cs)))
                    if len(set(ps))>1 and sum(set(ps))<L:
                        found["multiple"]=(c,Counter(w for v in cs for w in v),L,ps)
                        return found
    return found

if __name__=="__main__":
    c=counts("AAAAAC",4);k=Counter({"AAAA":1})
    check(c,k,4,(1,),F(1,2));check(c,k,4,(1,),F(1))
    found=find_examples()
    assert "multiple" in found
    c,k,L,ps=found["multiple"]
    print("MULTIPLE EXAMPLE",dict(c),dict(k),flush=True)
    check(c,k,L,ps,F(2,3));check(c,k,L,ps,F(1))
