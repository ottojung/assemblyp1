#!/usr/bin/env python3
"""Memory-lean exhaustive search: both-in-class order-4-blind pairs at fixed L.
Usage: python3 search_lean.py HMAX L
Pool: primitive binary necklaces of every length h in [L,HMAX] (FKM generation).
Grouping: blake2b hash of exact normalized moment key; exact regrouping inside
hash groups. Classification: exact singleton-fibre test over the Parikh class
(binary fibre == DNA fibre for binary words: D_L has only A/C windows).
Prints one summary line per L plus any BLIND group."""
import itertools, sys, time, math, hashlib, array
sys.setrecursionlimit(10000)

def fkm_primitive(n):
    a=[0]*(n+1); out=[]
    def db(t,p):
        if t>n:
            if p==n: out.append(''.join('AC'[a[i]] for i in range(1,n+1)))
            return
        a[t]=a[t-p]; db(t+1,p)
        for j in range(a[t-p]+1,2):
            a[t]=j; db(t+1,t)
    db(1,1); return out

def shapes_for(L):
    return [(0,)+r for sz in range(1,5) for r in itertools.combinations(range(1,L),sz-1)]

def moment_mask(mask,h,L,shapes):
    full=(1<<h)-1; ext=mask|(mask<<h)
    shifted=[(ext>>j)&full for j in range(L)]
    vec=[]
    for J in shapes:
        m=0
        for j in J: m ^= shifted[j]
        vec.append(h-2*m.bit_count())
    return vec

def norm_pairs(vec,h):
    out=[]
    for E in vec:
        g=math.gcd(E,h); out.append((E//g,h//g))
    return out

def key_hash(pairs,h):
    a=array.array('i')
    for (n,d) in pairs: a.append(n); a.append(d)
    return hashlib.blake2b(a.tobytes(), digest_size=8).digest()

def mask_of(w):
    m=0
    for i,c in enumerate(w):
        if c=='C': m|=1<<i
    return m

def rot_masks(mask,h):
    full=(1<<h)-1; s=set()
    for r in range(h): s.add((((mask>>r)|((mask<<(h-r))&full)) & full) if r else mask)
    return s

def DL_counter(mask,h,L):
    ext=mask|(mask<<h); lm=(1<<L)-1; cnt={}
    for t in range(h):
        code=(ext>>t)&lm; cnt[code]=cnt.get(code,0)+1
    return cnt

def submask_iter(h,k):
    if k==0:
        yield 0; return
    sub=(1<<k)-1; limit=1<<h
    while sub<limit:
        yield sub
        c=sub & -sub; r=sub+c
        if r==0: break
        sub=(((r ^ sub)>>2)//c) | r

def fibre_singleton_mask(mask,h,L):
    target=DL_counter(mask,h,L); tset=set(target); rots=rot_masks(mask,h)
    nC=mask.bit_count(); lm=(1<<L)-1
    for cand in submask_iter(h,nC):
        if cand in rots: continue
        ext=cand|(cand<<h); ok=True
        for t in range(h):
            if ((ext>>t)&lm) not in tset: ok=False; break
        if not ok: continue
        local={}; ok=True
        for t in range(h):
            code=(ext>>t)&lm; lc=local.get(code,0)+1
            if lc>target[code]: ok=False; break
            local[code]=lc
        if ok: return False
    return True

def main():
    HMAX=int(sys.argv[1]); L=int(sys.argv[2]); t0=time.time()
    shapes=shapes_for(L)
    groups={}   # hash -> list of (h,mask)
    pool=0
    for h in range(L,HMAX+1):
        for w in fkm_primitive(h):
            mask=mask_of(w)
            pairs=norm_pairs(moment_mask(mask,h,L,shapes),h)
            hg=key_hash(pairs,h)
            groups.setdefault(hg,[]).append((h,mask))
            pool+=1
    # exact regrouping inside hash groups with >1 word
    exact_groups=[]
    for hg,members in groups.items():
        if len(members)<2: continue
        sub={}
        for (h,mask) in members:
            pairs=tuple(norm_pairs(moment_mask(mask,h,L,shapes),h))
            sub.setdefault(pairs,[]).append((h,mask))
        for pairs,mem in sub.items():
            if len(mem)>=2: exact_groups.append(mem)
    cross=sum(1 for mem in exact_groups if len({h for h,m in mem})>=2)
    status={}
    blind=[]
    for mem in exact_groups:
        for (h,mask) in mem:
            if (h,mask) not in status:
                status[(h,mask)]=fibre_singleton_mask(mask,h,L)
    class_in_coll=sum(1 for v in status.values() if v)
    words_in_coll=len(status)
    for mem in exact_groups:
        tr=[(h,m) for (h,m) in mem if status[(h,m)]]
        if len(tr)>=2: blind.append((mem,tr))
    print(f"L={L} HMAX={HMAX}: pool={pool} hash_groups={len(groups)} coll_groups={len(exact_groups)} "
          f"cross_groups={cross} words_in_coll={words_in_coll} class_words_in_coll={class_in_coll} "
          f"blind_groups={len(blind)} time={time.time()-t0:.1f}s",flush=True)
    for mem,tr in blind:
        print(" BLIND", [(h,''.join('C' if (m>>i)&1 else 'A' for i in range(h))) for (h,m) in tr],flush=True)

if __name__=="__main__":
    main()
