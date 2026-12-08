#!/usr/bin/env python3
"""Bounded exact check of the branching-cycle packing inequality."""
from collections import Counter,defaultdict
from itertools import product
from verify_unknown_length_structure import rotations,primitive,counts
from verify_506_compressed_cactus import compressed_singleton,graph

def extract_cycles(c):
    V,I,O=graph(c)
    B={v for v in V if len(O[v])>1}
    if not B:return [],0
    arcs={}
    by_start=defaultdict(list)
    for v in B:
        for w in O[v]:
            path=[w]
            while path[-1][1:] not in B:
                path.append(O[path[-1][1:]][0])
                assert len(path)<=len(c)
            a=len(arcs);arcs[a]=(v,path[-1][1:],tuple(path))
            by_start[v].append(a)
    # Unique simple return path from each head to its tail, by BFS.
    from collections import deque
    done=set();cycles=[]
    for a,(v,w,path) in arcs.items():
        if a in done:continue
        if v==w:cycle=[a]
        else:
            pred={w:None};q=deque([w])
            while v not in pred and q:
                x=q.popleft()
                for j in by_start[x]:
                    _,y,_=arcs[j]
                    if y not in pred:pred[y]=j;q.append(y)
            assert v in pred
            back=[];x=v
            while x!=w:
                j=pred[x];back.append(j);x=arcs[j][0]
            cycle=[a]+back[::-1]
        assert not done.intersection(cycle)
        done.update(cycle)
        E=tuple(e for j in cycle for e in arcs[j][2])
        assert len({e[:-1] for e in E})==len(E)
        assert all(E[i][1:]==E[(i+1)%len(E)][:-1] for i in range(len(E)))
        # Verify actual periodic spelling, including p<L.
        motif=''.join(e[0] for e in E)
        p=len(motif);L=len(E[0])
        assert all(e==''.join(motif[(i+j)%p] for j in range(L))
                   for i,e in enumerate(E))
        cycles.append(E)
    assert len(done)==len(arcs)
    assert len(cycles)==len(B)+1
    return cycles,len(B)

def check(s,L,c,stats):
    cy,b=extract_cycles(c);G=len(s)
    if not b:return
    assert len(cy)==b+1
    assert sum(map(len,cy))<=G
    starts={}
    for E in cy:
        w=E[0]
        j=next(i for i in range(G) if (s+s)[i:i+L]==w)
        assert j not in starts
        starts[j]=len(E)
    ss=sorted(starts)
    for i,j in enumerate(ss):
        k=ss[(i+1)%len(ss)]
        gap=(k-j)%G
        assert gap+starts[j]+starts[k]>=L+1,(s,L,starts)
    assert (b+1)*(L+1)<=3*G
    stats['branching']+=1
    stats['cycles']+=b+1
    stats['max_scaled_ratio_permille']=max(stats['max_scaled_ratio_permille'],
                                          1000*(b+1)*(L+1)//G)

def census(alphabet,N):
    totals=Counter()
    for G in range(2,N+1):
        for xs in product(alphabet,repeat=G):
            s=''.join(xs)
            if s!=min(rotations(s)) or not primitive(s):continue
            for L in range(2,G+1):
                c=counts(s,L)
                if compressed_singleton(c):
                    totals['singletons']+=1;check(s,L,c,totals)
        print(alphabet,G,dict(totals),flush=True)
    return totals

if __name__=='__main__':
    a=census('AC',14);b=census('ACGT',6)
    tot=a+b;tot['max_scaled_ratio_permille']=max(a['max_scaled_ratio_permille'],b['max_scaled_ratio_permille']);print('FINAL',dict(tot))
