#!/usr/bin/env python3
"""Finite band census for #506 milestone 2 (epsilon = 1/20 only).

Scope-locked: primitive circular candidate truths in the band L < h < 2L,
L >= 400, epsilon = 1/20 symmetric substitution. Finite sampled census only;
not a proof and not a milestone-2 closure claim.

Run: python3 -I docs/research/verify_506_m2_band_census.py
"""
from __future__ import annotations
import math, random
from collections import Counter
ALPH = "ACGT"

def bitlen(x): return int(x).bit_length()
def ceil_sqrt(n):
    r = math.isqrt(n); return r if r*r==n else r+1

def tau_W(L):
    m1 = 7 * bitlen(384 * L * L)
    M = 2 * L * m1
    ell = -((-7 * bitlen(192 * M * M)) // 10)
    def good(D): return 270000 * D * D >= 2 * ell * (3 * 7859 * L + 90000 * D)
    a2,b1,c0 = 270000,180000*ell,2*3*7859*ell*L
    D = max(1,(b1+math.isqrt(b1*b1+4*a2*c0))//(2*a2)-2)
    while D>1 and good(D-1): D-=1
    while not good(D): D+=1
    return -((-450*D)//196)

SIG2_NUM,SIG2_DEN = 7859,90000
def least_delta(L,ell):
    a,bq=SIG2_NUM,SIG2_DEN
    def good(D): return 3*bq*D*D >= 2*ell*(3*a*L+bq*D)
    r=ell/3.0+math.sqrt(ell*ell/9.0+2.0*ell*(a/bq)*L)
    D=max(1,int(r)-2)
    while D>1 and good(D-1): D-=1
    while not good(D): D+=1
    return D

def tau_N(L,mcoef=51):
    H=2*L; m=mcoef*(4608*L*L).bit_length(); M=H*m
    ell=-((-7*(192*M*M).bit_length())//10); D=least_delta(L,ell)
    return -((-450*D)//196)

def tier_gamma3(L):
    if L<400: return 10**9
    if L<1000: return (8*L)//25-1
    if L<10000: return (29*L)//100-1
    return (13*L)//50-1

def a_h(h): return ceil_sqrt(16*h*((h-1).bit_length()))
def canonical_rotation(s):
    h=len(s); best=s
    for r in range(1,h):
        t=s[r:]+s[:r]
        if t<best: best=t
    return best
def is_primitive(s):
    n=len(s); return (s+s).find(s,1)==n
def _py_hamming(a,b):
    return sum(map(str.__ne__, a, b))

# Optional C-accelerated hamming for feasibility at L>=400 (stdlib ctypes, no external deps).
_c_hamming = None
def _init_c_hamming():
    global _c_hamming
    if _c_hamming is not None:
        return _c_hamming
    import ctypes, subprocess, tempfile, os, sys
    src = br'''
#include <stddef.h>
int hamming_bytes(const unsigned char *a, const unsigned char *b, size_t n){
    int d=0; for(size_t i=0;i<n;i++) if(a[i]!=b[i]) d++; return d;
}
'''
    try:
        tmp = tempfile.gettempdir()
        so = os.path.join(tmp, 'verify506_hamming.so')
        c = os.path.join(tmp, 'verify506_hamming.c')
        if not os.path.exists(so):
            with open(c,'wb') as f: f.write(src)
            r = subprocess.run(['cc','-shared','-fPIC','-O2','-o',so,c], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            if r.returncode != 0:
                _c_hamming = False
                return _c_hamming
        lib = ctypes.CDLL(so)
        lib.hamming_bytes.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t]
        lib.hamming_bytes.restype = ctypes.c_int
        _c_hamming = lib
    except Exception:
        _c_hamming = False
    return _c_hamming

def hamming(a,b):
    lib = _init_c_hamming()
    if lib is False:
        return _py_hamming(a,b)
    if isinstance(a, str): a = a.encode('latin1')
    if isinstance(b, str): b = b.encode('latin1')
    return lib.hamming_bytes(a,b,len(a))
def window_at(s,i,L):
    h=len(s); i%=h
    return s[i:i+L] if i+L<=h else s[i:]+s[:(i+L)%h]
def cyclic_windows(s,L): return [window_at(s,i,L) for i in range(len(s))]

def dmin_below(s,L,threshold):
    W=cyclic_windows(s,L); n=len(W)
    seen={}
    for i,w in enumerate(W):
        if w in seen: return True,0
        seen[w]=i
    # encode once for C-accelerated hamming
    Wb=[w.encode('latin1') for w in W]
    best=L+1
    for i in range(n):
        wi=Wb[i]
        for j in range(i+1,n):
            d=hamming(wi,Wb[j])
            if d<best:
                best=d
                if best==0: return True,0
    return best<threshold,best

def D_shift(s,shift):
    n=len(s); shift%=n
    if shift==0: return 0
    return hamming(s,s[shift:]+s[:shift])

def in_BALC_Q(s,L,Q):
    h=len(s)
    if not (L < h < 6*L/5): return False
    ah=a_h(h); thresh=2*(h-L)+12*(Q+1)*ah; n=h
    for d in [d for d in range(1,Q+1) if n%d==0]:
        G=set((k*n//d)%n for k in range(d))
        ok=True
        for sh in range(1,n):
            if sh in G: continue
            if D_shift(s,sh) < thresh: ok=False; break
        if ok: return True
    return False

def unique_short_marker(s,L):
    h=len(s); ss=s+s
    for k in range(1,min(L,14)+1):
        counts=Counter(ss[i:i+k] for i in range(h))
        if any(v==1 for v in counts.values()): return True
    for d in range(1,min(L,40)):
        counts=Counter((s[i],s[(i+d)%h]) for i in range(h))
        if any(v==1 for v in counts.values()): return True
    for d1 in range(1,min(L,18)):
        for d2 in range(d1+1,min(L,18)):
            counts=Counter((s[i],s[(i+d1)%h],s[(i+d2)%h]) for i in range(h))
            if any(v==1 for v in counts.values()): return True
    return False

def in_H_GEM_proxy(s,L):
    h=len(s)
    if not (L < h < 4*L/3): return False
    return unique_short_marker(s,L)

def in_H_NP(s,L,P=16):
    h=len(s)
    if not (L < h < 2*L): return False
    if L < 456: return False
    Wm1=cyclic_windows(s,L-1)
    if len(set(Wm1))!=h: return False
    W=cyclic_windows(s,L); tN=tau_N(L); kappa=2*tN; band_lo,band_hi=2*tN,3*tN; n=h
    adj=[set() for _ in range(n)]
    for i in range(n):
        wi=W[i]
        for j in range(i+1,n):
            d=hamming(wi,W[j])
            if band_lo <= d < band_hi: return False
            if d < kappa: adj[i].add(j); adj[j].add(i)
    for i in range(n):
        for j in adj[i]:
            if j<=i: continue
            if (adj[i]|{i}) != (adj[j]|{j}): return False
    seen=[False]*n
    for i in range(n):
        if seen[i]: continue
        comp=adj[i]|{i}
        if len(comp)>P: return False
        for v in comp: seen[v]=True
    return True

def in_H_MR_proxy(s,L):
    h=len(s)
    if not (L < h < 2*L): return False
    cnt=Counter(s); a,fa=cnt.most_common(1)[0]
    if fa <= h/2: return False
    for b in ALPH:
        if b!=a and s.count(b)==1: return True
    for d in range(1,min(L,h)):
        counts=Counter((s[i],s[(i+d)%h]) for i in range(h))
        for (x,y),v in counts.items():
            if v==1 and (x!=a or y!=a): return True
    for d1 in range(1,min(L,20)):
        for d2 in range(d1+1,min(L,20)):
            counts=Counter((s[i],s[(i+d1)%h],s[(i+d2)%h]) for i in range(h))
            for pat,v in counts.items():
                if v==1 and any(c!=a for c in pat): return True
    return False

def klog(x):
    j=0;p5=1;p4=1
    while p5 <= p4*x: j+=1;p5*=5;p4*=4
    return j-1
def k_S_val(h,L): return min(klog(h), L//2)
def is_run_window(w):
    n=len(w)
    for p in range(1,max(2,n//2+1)):
        ok=True
        for i in range(n):
            if w[i]!=w[i%p]: ok=False; break
        if ok: return True
    return False

def xrep_rm_structural(s,L):
    h=len(s); lam=L-1; k=k_S_val(h,L)
    F=cyclic_windows(s,lam); occ=Counter(F)
    max_occ=max(occ.values()) if occ else 0
    non_run=[w for w in occ if not is_run_window(w)]
    run=[w for w in occ if is_run_window(w)]
    r2_fail=[w for w in non_run if occ[w]>4]
    ss=s+s; kmer_counts=Counter(ss[i:i+k] for i in range(h)) if k>=1 else Counter()
    r1_fail=0
    for w in non_run:
        cw=occ[w]; has_cert=False
        for i in range(0,len(w)-k+1):
            km=w[i:i+k]
            if kmer_counts.get(km,0)==cw: has_cert=True; break
        if not has_cert: r1_fail+=1
    return {"k_S":k,"max_occ":max_occ,"num_run_windows":len(run),"num_non_run_windows":len(non_run),"R2_fail_count":len(r2_fail),"R1_fail_count":r1_fail,"J0":len(run)==0}

def in_H_RM_proxy(s,L):
    info=xrep_rm_structural(s,L)
    ok=(info["R2_fail_count"]==0 and info["R1_fail_count"]==0)
    return ok,info

def random_word(n,rng): return ''.join(rng.choice(ALPH) for _ in range(n))
def near_constant_word(h,rng,defects,base='A'):
    s=[base]*h; pos=rng.sample(range(h),min(defects,h)); others=[c for c in ALPH if c!=base]
    for i in pos: s[i]=rng.choice(others)
    return ''.join(s)
def near_power_word(base,p,rng,edits_per_copy):
    blocks=[list(base) for _ in range(p)]
    for k in range(1,p):
        for _ in range(edits_per_copy): i=rng.randrange(len(base)); blocks[k][i]=rng.choice(ALPH)
    return ''.join(''.join(b) for b in blocks)

def generate_candidates(L,h,rng,n_random):
    out=[]
    for _ in range(n_random): out.append((random_word(h,rng),'random'))
    for d in [1,2,4,8,20]:
        out.append((near_constant_word(h,rng,d,'A'),f'near-constant-{d}def'))
    for p in [2,3,5]:
        base=random_word(p,rng); copies=(h+p-1)//p; s=(base*copies)[:h]
        out.append((s,f'exact-period-{p}'))
        for e in [1,4,16]:
            t=list(s)
            for _ in range(min(e,h)): t[rng.randrange(h)]=rng.choice(ALPH)
            out.append((''.join(t),f'near-period-{p}-e{e}'))
    for p in [2,3]:
        if h%p==0:
            q=h//p; base=random_word(q,rng)
            for e in [0,2,8]: out.append((near_power_word(base,p,rng,e),f'near-{p}th-power-e{e}'))
    for x in [max(1,h//2),max(1,L-1)]:
        y=h-x
        if y>0:
            out.append(('A'*x+'C'*y,f'two-run-A{x}C{y}'))
            t=list('A'*x+'C'*y)
            for _ in range(min(5,h)): t[rng.randrange(h)]=rng.choice(ALPH)
            out.append((''.join(t),'two-run-perturbed'))
    for gap in [1,5,max(1,h//3)]:
        if gap<=0 or gap>=h: continue
        base=random_word(h,rng); t=list(base)
        for i in range(L):
            if rng.random()<0.92: t[(i+gap)%h]=t[i%h]
        out.append((''.join(t),f'low-dmin-gap{gap}'))
    for sshift in [1,max(1,h//2),h-L]:
        if sshift<=0 or sshift>=h: continue
        base=random_word(h,rng); t=list(base)
        for i in range(h):
            if rng.random()<0.9: t[(i+sshift)%h]=t[i]
        out.append((''.join(t),f'low-D-shift{sshift}'))
    return out

def classify_one(s,L):
    h=len(s); below,dmin=dmin_below(s,L,tau_W(L))
    res={"L":L,"h":h,"primitive":is_primitive(s),"dmin":dmin,"tau_W":tau_W(L),"below_tau_W":below,"in_WSEP":not below,
         "in_H_gamma3":False,"in_BALC_2_6":False,"BALC_Qs":[],"in_H_GEM_proxy":False,"in_H_NP_16":False,"in_H_MR_proxy":False,"in_H_RM_proxy":False,"RM_info":None}
    if not res["primitive"]: return res
    res["in_H_gamma3"]=(not dmin_below(s,L,tier_gamma3(L))[0])
    for Q in range(2,7):
        if in_BALC_Q(s,L,Q): res["BALC_Qs"].append(Q)
    res["in_BALC_2_6"]=len(res["BALC_Qs"])>0
    res["in_H_GEM_proxy"]=in_H_GEM_proxy(s,L)
    res["in_H_NP_16"]=in_H_NP(s,L,16)
    res["in_H_MR_proxy"]=in_H_MR_proxy(s,L)
    ok_rm,info=in_H_RM_proxy(s,L); res["in_H_RM_proxy"]=ok_rm; res["RM_info"]=info
    return res

def main():
    rng=random.Random(50625129)
    # Small parameter set for feasible pure-Python runtime; still a finite sampled band census at L>=400.
    params=[(400,[420]),(456,[480])]
    all_results=[]; total=0; total_below=0; total_unlisted=0
    for L,hs in params:
        tw=tau_W(L)
        for h in hs:
            if not (L < h < 2*L): continue
            cands=generate_candidates(L,h,rng,n_random=2)
            seen=set(); uniq=[]
            for s,kind in cands:
                if len(s)!=h: continue
                key=canonical_rotation(s)
                if key in seen: continue
                seen.add(key); uniq.append((s,kind))
            bucket_total=bucket_below=bucket_unlisted=0
            for s,kind in uniq:
                if not (L < len(s) < 2*L and is_primitive(s)): continue
                bucket_total+=1
                r=classify_one(s,L); r["kind"]=kind; all_results.append(r)
                if r["below_tau_W"]:
                    bucket_below+=1
                    listed=(r["in_H_NP_16"] or r["in_H_MR_proxy"] or r["in_H_GEM_proxy"] or r["in_BALC_2_6"] or r["in_H_gamma3"] or r["in_H_RM_proxy"])
                    if not listed: bucket_unlisted+=1
            total+=bucket_total; total_below+=bucket_below; total_unlisted+=bucket_unlisted
            print(f"L={L} h={h} tau_W={tw} sampled={bucket_total} below_tau_W={bucket_below} unlisted_proxy={bucket_unlisted}", flush=True)
    print("===")
    print(f"TOTAL sampled_primitive={total} below_tau_W={total_below} below_unlisted_by_proxy={total_unlisted}")
    overall_fail=Counter(); overall_kind=Counter()
    for r in all_results:
        if not r["below_tau_W"]: continue
        overall_kind[r["kind"]]+=1
        for name,key in [("H_NP_16","in_H_NP_16"),("H_MR_proxy","in_H_MR_proxy"),("H_GEM_proxy","in_H_GEM_proxy"),("BALC_2_6","in_BALC_2_6"),("H_gamma3","in_H_gamma3"),("H_RM_proxy","in_H_RM_proxy")]:
            if not r[key]: overall_fail[name]+=1
    print("overall_below_kinds:", dict(overall_kind.most_common(15)))
    print("overall_fail_counts_among_below:", dict(overall_fail.most_common()))
    unlisted=[r for r in all_results if r["below_tau_W"] and not (r["in_H_NP_16"] or r["in_H_MR_proxy"] or r["in_H_GEM_proxy"] or r["in_BALC_2_6"] or r["in_H_gamma3"] or r["in_H_RM_proxy"])]
    print(f"unlisted_examples_count={len(unlisted)}")
    for r in unlisted[:12]:
        info=r["RM_info"]
        print("  ex:", {k:r[k] for k in ["L","h","dmin","tau_W","kind"]}, "max_occ",info["max_occ"],"R1_fail",info["R1_fail_count"],"R2_fail",info["R2_fail_count"],"J0",info["J0"],"run_win",info["num_run_windows"],"k_S",info["k_S"])

    assert tau_W(400)==131
    assert tau_W(1000)==200
    b,d=dmin_below('A'*401,400,tau_W(400)); assert b and d==0
    rng2=random.Random(1); s2=random_word(450,rng2); b2,d2=dmin_below(s2,400,tau_W(400))
    print("sanity: const_below",b,d,"random450_below",b2,d2)
    assert tier_gamma3(400)==8*400//25-1
    print("OK")
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
