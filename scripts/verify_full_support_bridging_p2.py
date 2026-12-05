from itertools import product,combinations
from collections import defaultdict

def necklace(w):
    return min(w[i:]+w[:i] for i in range(len(w)))==w

def primitive(w):
    g=len(w)
    return not any(g%d==0 and w==w[:d]*(g//d) for d in range(1,g))

def facts(w):
    g=len(w)
    literal=[]; maximal=[]; pairs=[]
    for k in range(1,g):
        groups=defaultdict(list)
        for i in range(g):
            groups[(w+w)[i:i+k]].append(i)
        for starts in groups.values():
            for tri in combinations(starts,3):
                literal.append(k)
                if len({w[(i-1)%g] for i in tri})>1 and len({w[(i+k)%g] for i in tri})>1:
                    maximal.append(k)
            for a,b in combinations(starts,2):
                if w[(a-1)%g]!=w[(b-1)%g] and w[(a+k)%g]!=w[(b+k)%g]:
                    pairs.append((k,a,b))
    strict=[];shared=[]
    for (k,a,b),(l,c,d) in combinations(pairs,2):
        if len({a,b,c,d})==4 and ((0<(c-a)%g<(b-a)%g)!=(0<(d-a)%g<(b-a)%g)):
            strict.append(min(k,l))
        elif len({a,b,c,d})==3:
            shared.append(min(k,l))
    return max(literal,default=0),max(maximal,default=0),max(strict,default=0),max(shared,default=0)

total=0; cases=0; bridgeable=0; shared_excluded=0
for q,maximum in [(2,11),(3,7)]:
    count=0
    for g in range(2,maximum+1):
        for w in product(range(q),repeat=g):
            if not necklace(w) or not primitive(w): continue
            count+=1
            literal,maximum_triple,strict,shared=facts(w)
            for L in range(2,min(g,4)+1):
                cases+=1
                p2=max(maximum_triple,strict)<L-1
                historic=max(literal,strict,shared)<L-1
                if shared>=L-1:
                    assert literal>=L-1
                    shared_excluded+=1
                if p2!=historic: raise AssertionError((q,g,w,L,p2,historic))
                bridgeable+=p2
    print(f"alphabet {q}: {count} primitive necklaces of length 2..{maximum}")
    total+=count
print(f"Total {total} primitive rotation classes, {cases} genome/read-length cases, {bridgeable} bridgeable cases, {shared_excluded} shared-endpoint long-pair cases; zero mismatches.")
