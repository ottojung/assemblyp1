#!/usr/bin/env python3
"""Exact bounded checks of branch-compressed singleton recognition (#506).

Compare the linear graph test with direct enumeration of ALL circular
spelling classes (including nonprimitive competitors). Test heavy runs
and positive lap edits on primitive singleton spectra. The word-RAM
proof uses tries; this reference uses ordinary Python dictionaries.
"""
from collections import Counter, defaultdict, deque
from itertools import product
from verify_unknown_length_structure import rotations, primitive, counts, cycles
from verify_506_clean_sharp import primitive_singleton, spelling

def graph(c):
    ins=defaultdict(list); outs=defaultdict(list)
    for w in c:
        outs[w[:-1]].append(w); ins[w[1:]].append(w)
    vs=set(outs)|set(ins)
    return vs,ins,outs

def compressed_singleton(c):
    if not c or min(c.values())<1:return False
    L=len(next(iter(c)))
    if L<2 or sum(c.values())<L or any(len(w)!=L for w in c):return False
    vs,ins,outs=graph(c)
    if any(not ins[v] or not outs[v] or
           sum(c[w] for w in ins[v])!=sum(c[w] for w in outs[v])
           for v in vs):return False
    root=next(iter(vs))
    for adj,endpoint in [(outs,lambda w:w[1:]),(ins,lambda w:w[:-1])]:
        seen={root}; stack=[root]
        while stack:
            for w in adj[stack.pop()]:
                u=endpoint(w)
                if u not in seen:seen.add(u);stack.append(u)
        if seen!=vs:return False
    B={v for v in vs if len(outs[v])>1}
    if not B:return all(k==1 for k in c.values())
    if any(len(outs[v])!=2 or min(c[w] for w in outs[v])!=1 for v in B):
        return False
    terminal={v:v for v in B}
    for v in vs:
        if v in terminal:continue
        path=[]; cur=v
        while cur not in terminal:
            path.append(cur)
            cur=outs[cur][0][1:]
        for u in path:terminal[u]=terminal[cur]
    # Parallel arc IDs remain distinct.
    inc={v:set() for v in B}; out={v:set() for v in B}; arcs={}
    next_id=0
    def add(v,w,k):
        nonlocal next_id
        i=next_id;next_id+=1
        arcs[i]=(v,w,k);out[v].add(i);inc[w].add(i)
        return i
    def remove(i):
        v,w,k=arcs.pop(i);out[v].remove(i);inc[w].remove(i)
    for v in B:
        for w in outs[v]:
            t=terminal[w[1:]]
            if t!=v and c[w]!=1:return False
            add(v,t,c[w])
    if any(len(inc[v])!=2 for v in B):return False
    q=deque(v for v,w,k in arcs.values() if v==w)
    while len(out)>1:
        if not q:return False
        v=q.popleft()
        if v not in out:continue
        loops=out[v]&inc[v]
        if not loops:continue
        if len(loops)!=1:return False
        a=next(iter(loops))
        i,=inc[v]-{a}; j,=out[v]-{a}
        u,_,ki=arcs[i]; _,w,kj=arcs[j]
        assert u!=v and w!=v and ki==kj==1
        for z in (a,i,j):remove(z)
        del inc[v];del out[v]
        add(u,w,1)
        if u==w:q.append(u)
    v=next(iter(out))
    return len(out[v])==2 and out[v]==inc[v] and min(arcs[i][2] for i in out[v])==1

def heavy_tests(s,L,c,totals,det_every):
    cs=cycles(c);G=len(s)
    assert len(cs)<=G//L
    vs,ins,outs=graph(c)
    reads=[(s+s)[i:i+L] for i in range(G)]
    for cyc in cs:
        E=set(cyc);V={w[:-1] for w in cyc}
        entering=[w for v in V for w in ins[v] if w not in E]
        leaving=[w for v in V for w in outs[v] if w not in E]
        assert len(entering)==len(leaving)==1,(s,L,cyc,entering,leaving)
        assert c[entering[0]]==c[leaving[0]]==1
        on=[w in E for w in reads]
        assert sum(on)>=2*len(cyc)
        assert sum(not on[i-1] and on[i] for i in range(G))==1
        start=next(i for i in range(G) if not on[i-1] and on[i])
        t=sum(on);p=len(cyc)
        segment=[s[(start+j)%G] for j in range(t+L-1)]
        assert all(segment[i]==segment[i+p] for i in range(len(segment)-p))
        for m in (1,2,3,-1):
            d=c.copy()
            for w in cyc:d[w]+=m
            assert min(d.values())>=1
            if sum(d.values())<L:continue
            assert compressed_singleton(d),(s,L,cyc,m,d)
            totals['lap_edits']+=1
            if totals['lap_edits']%det_every==0:
                assert primitive_singleton(d)
                assert primitive(spelling(d))
                totals['independent_BEST_edits']+=1
        totals['heavy_runs']+=1
    if len(cs)>1:totals['multiple_heavy_cycles']+=1

def census(alphabet,max_g,det_every=31):
    totals=Counter()
    for G in range(2,max_g+1):
        necklaces=[]
        for xs in product(alphabet,repeat=G):
            s=''.join(xs)
            if s==min(rotations(s)):necklaces.append(s)
        prim={s:primitive(s) for s in necklaces}
        for L in range(2,G+1):
            fibres=defaultdict(list)
            for s in necklaces:
                c=counts(s,L);fibres[tuple(sorted(c.items()))].append(s)
            for key,ss in fibres.items():
                c=Counter(dict(key))
                target=len(ss)==1 and prim[ss[0]]
                got=compressed_singleton(c)
                assert got==target,(alphabet,G,L,c,ss,got)
                totals['all_fibres']+=1
                if target:
                    totals['primitive_singletons']+=1
                    heavy_tests(ss[0],L,c,totals,det_every)
                else:
                    totals['rejected']+=1
        print(alphabet,G,dict(totals),flush=True)
    return totals

if __name__=='__main__':
    print('FINAL',dict(census('AC',16)+census('ACGT',7)),flush=True)
