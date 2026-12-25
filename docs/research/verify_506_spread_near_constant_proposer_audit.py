#!/usr/bin/env python3
"""Independent audit verifier for spread-near-constant-proposer-506.md (#506, epsilon=1/20).

Standard library only, no code shared with the target verifier.
Run:  python3 -I verify_506_spread_near_constant_proposer_audit.py [--mutate]

Blocks
  [A] Exact channel moments/identities/ranges (own computation).
  [B] Lemma U/VB small-L exact enumeration (independent implementation), including
      tau3 d0==1 anchor and labelled windows.
  [C] Lemma RC(N)/(T) brute force on small L.
  [D] Batch constants K/gamma/Q bounds/read-call ratios/c_N/c_COP with explicit ceilings;
      exact sup-ratio check for b=10..16 at L=2^{b-1}+1 (target grid misses these).
  [E] Lemma MULT exact read laws and COP-RUNS coset identity.
  [F] QS chi-quadratic identity and fixed-letter counterexample for universal QS wording.
  [G] SPREAD2 / odd near-square / 4-run facts and 3-deck/NZ sanity checks.
  [H] Background-letter Hoeffding coefficient arithmetic (factor 2*3 tails).

--mutate flips one load-bearing claim per mutated run; this script fails. Exit 0 on pass.
"""
import sys, math, random
from fractions import Fraction as Fr
from itertools import product, combinations

MUTATE = '--mutate' in sys.argv
SIG = 'ACGT'
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


# ------------------------------- channel / estimators (own)
def Kprob(y, x):
    return Fr(19, 20) if y == x else Fr(1, 60)

def Minv(w, y):
    return Fr(59, 56) if y == w else Fr(-1, 56)

def chiN(a, y):
    return sum(Minv(b, y) for b in SIG if b != a)

def chiT(y, y2):
    return 1 - sum(Minv(b, y) * Minv(b, y2) for b in SIG)

def agr(y, y2):
    return sum(Minv(b, y) * Minv(b, y2) for b in SIG)

def tau3(y0, y1, y2):
    return sum(Minv(b, y0) * Minv(c, y1) * Minv(e, y2)
               for b in SIG for c in SIG for e in SIG if b != c and c != e)

def mom(fn, truth):
    m1 = Fr(0); m2 = Fr(0)
    for ys in product(SIG, repeat=len(truth)):
        p = Fr(1)
        for y, x in zip(ys, truth):
            p *= Kprob(y, x)
        v = fn(*ys)
        m1 += p * v; m2 += p * v * v
    return m1, m2

RHO = Fr(3307, 3136)
QOFF = Fr(59, 3136)

# integer scaled
def Mi(w, y): return 59 if y == w else -1
def cNi(y, a='A'): return 60 * (y != a) - 3
def cTi(y, y2): return 3600 * (y != y2) - 348
def t3i(y0, y1, y2):
    return sum(Mi(b, y0) * Mi(c, y1) * Mi(e, y2)
               for b in SIG for c in SIG for e in SIG if b != c and c != e)
T3TAB = {x: t3i(*x) for x in product(SIG, repeat=3)}


def sec_A():
    check(mom(lambda y: chiN('A', y), 'A') == (0, Fr(171, 3136)), '[A] chiN background')
    check(mom(lambda y: chiN('A', y), 'C') == (1, Fr(3195, 3136)), '[A] chiN defect')
    check(mom(lambda y: Minv('C', y), 'C') == (1, RHO), '[A] M match')
    check(mom(lambda y: Minv('C', y), 'A') == (0, QOFF), '[A] M mismatch')
    check(mom(chiT, 'AA') == (0, Fr(70731, 614656)), '[A] chiT no-transition')
    check(mom(chiT, 'AC') == (1, Fr(639915, 614656)), '[A] chiT transition')
    t3max = Fr(0); t3bg = None
    for x in product(SIG, repeat=3):
        m = mom(tau3, ''.join(x))
        check(m[0] == (1 if (x[0] != x[1] and x[1] != x[2]) else 0), '[A] tau3 mean')
        t3max = max(t3max, m[1])
        if x[0] == x[1] == x[2]: t3bg = m[1]
    check(t3max == Fr(1042053561, 963780608), '[A] tau3 max')
    check(t3bg == Fr(57607497, 963780608), '[A] tau3 bg')
    for y in SIG:
        check(chiN('A', y) == Fr(60 * (y != 'A') - 3, 56), '[A] chiN identity')
        for z in SIG:
            check(chiT(y, z) == Fr(3600 * (y != z) - 348, 3136), '[A] chiT identity')
            check(agr(y, z) == Fr(3600 * (y == z) - 116, 3136), '[A] agr identity')
    rng = dict(chiN=max(abs(chiN('A', y)) for y in SIG),
               chiT=max(abs(chiT(y, z)) for y in SIG for z in SIG),
               agr=max(abs(agr(y, z)) for y in SIG for z in SIG),
               tau3=max(abs(tau3(*x)) for x in product(SIG, repeat=3)))
    check(rng == dict(chiN=Fr(57, 56), chiT=Fr(813, 784), agr=Fr(871, 784), tau3=Fr(11799, 10976)), '[A] ranges')
    return dict(s0=Fr(171, 3136), s1=Fr(3195, 3136), t0=Fr(70731, 614656), t1=Fr(639915, 614656),
                t3bg=t3bg, t3max=t3max, agrmax=Fr(685387, 614656), rng=rng)

# ------------------------------- small-L helpers

def defects(S, a): return [x for x in range(len(S)) if S[x] != a]
def cN(S, a, d):
    L=len(S); P=set(defects(S,a)); return sum(1 for x in P if (x+d)%L in P)
def trans(S):
    L=len(S); return [x for x in range(L) if S[x] != S[(x+1)%L]]
def cT(S,d):
    L=len(S); T=set(trans(S)); return sum(1 for x in T if (x+d)%L in T)
def is_rot(U,V): return len(U)==len(V) and U in V+V
def primitive(S):
    L=len(S); return all(S != S[p:]+S[:p] for p in range(1,L) if L%p==0)
def has_UD(Pset,L):
    return any(sum(1 for x in Pset if (x+d)%L in Pset)==1 for d in range(1,L))

def VB_bound(L, Uset, e_bg, e_max, touch):
    UU={(u-v)%L for u in Uset for v in Uset}
    return len(UU)*(L*e_bg + touch*e_max)

def run_stats(S, R, stats):
    L=len(S); truth=[S[(R+j)%L] for j in range(L)]
    acc1=[0]*len(stats); acc2=[0]*len(stats)
    for ys in product(SIG, repeat=L):
        w=1
        for y,x in zip(ys,truth):
            if y==x: w*=57
        for i,st in enumerate(stats):
            v=st[0](ys); acc1[i]+=w*v; acc2[i]+=w*v*v
    tot=60**L; bad=0
    for fn,scale,want,bound in stats:
        mu=Fr(acc1.pop(0), tot*scale) if False else None
    # simpler second pass
    return bad

def run_stats2(S,R,stats):
    L=len(S); truth=[S[(R+j)%L] for j in range(L)]
    acc1=[0]*len(stats); acc2=[0]*len(stats)
    for ys in product(SIG, repeat=L):
        w=1
        for y,x in zip(ys,truth):
            if y==x: w*=57
        for i,(fn,scale,want,bound) in enumerate(stats):
            v=fn(ys); acc1[i]+=w*v; acc2[i]+=w*v*v
    tot=60**L; bad=0
    for i,(fn,scale,want,bound) in enumerate(stats):
        mu=Fr(acc1[i], tot*scale)
        var=Fr(acc2[i], tot*scale*scale)-mu*mu
        if mu!=want or var>bound:
            bad+=1
    return bad

# ------------------------------- [B] Lemma U/VB

def sec_B(cst):
    s0,s1=cst['s0'],cst['s1']; t0,t1,t3bg,t3max=cst['t0'],cst['t1'],cst['t3bg'],cst['t3max']
    cases=0; bad=0
    # type N
    for S in ('AACAAG','ACAAAC'):
        L=len(S); P=defects(S,'A'); f=len(P); Ps=set(P)
        st=[]
        for d in range(1,L):
            st.append((lambda ys,d=d: sum(cNi(ys[j])*cNi(ys[(j+d)%L]) for j in range(L)), 56**2,
                       cN(S,'A',d), VB_bound(L,{0,d}, s0*s0, s1*s1, 2*f)))
        st.append((lambda ys: sum(cNi(y) for y in ys), 56, f, VB_bound(L,{0}, s0,s1,f)))
        for d0 in range(1,L):
            for b in 'CGT':
                for d in range(L):
                    if d in (0,d0): continue
                    want=sum(1 for x in P if (x+d0)%L in Ps and S[(x+d)%L]==b)
                    st.append((lambda ys,d0=d0,d=d,b=b: sum(cNi(ys[j])*cNi(ys[(j+d0)%L])*Mi(b,ys[(j+d)%L]) for j in range(L)),
                               56**3, want, VB_bound(L,{0,d0,d}, s0*s0*QOFF, s1*s1*RHO, 3*f)))
                for b2 in 'CGT':
                    want=sum(1 for x in range(L) if S[x]==b and S[(x+d0)%L]==b2)
                    st.append((lambda ys,d0=d0,b=b,b2=b2: sum(Mi(b,ys[j])*Mi(b2,ys[(j+d0)%L]) for j in range(L)),
                               56**2, want, VB_bound(L,{0,d0}, QOFF*QOFF, RHO*RHO, 2*f)))
        for R in (0,1,4): bad+=run_stats2(S,R,st); cases+=len(st)
    # type T (includes d0==1 tau3 anchor case)
    for S in ('AACCCA','ACAAGG','ACCAAG'):
        L=len(S); Tset=trans(S); r=len(Tset); Ts=set(Tset)
        st=[]
        for d in range(2,L-1):
            st.append((lambda ys,d=d: sum(cTi(ys[j],ys[(j+1)%L])*cTi(ys[(j+d)%L],ys[(j+d+1)%L]) for j in range(L)),
                       3136**2, cT(S,d), VB_bound(L,{0,1,d,d+1}, t0*t0, t1*t1, 2*r)))
        st.append((lambda ys: sum(T3TAB[(ys[j],ys[(j+1)%L],ys[(j+2)%L])] for j in range(L)),
                   56**3, cT(S,1), VB_bound(L,{0,1,2}, t3bg, t3max, 2*r)))
        st.append((lambda ys: sum(cTi(ys[j],ys[(j+1)%L]) for j in range(L)), 3136, r, VB_bound(L,{0,1}, t0,t1,r)))
        for d0 in range(1,L-1):
            busy={0,1,2} if d0==1 else {0,1,d0,(d0+1)%L}
            for d in range(L):
                if d in busy: continue
                for b in 'ACG':
                    want=sum(1 for x in Tset if (x+d0)%L in Ts and S[(x+d)%L]==b)
                    if d0==1:
                        fn=(lambda ys,d=d,b=b: sum(T3TAB[(ys[j],ys[(j+1)%L],ys[(j+2)%L])]*Mi(b,ys[(j+d)%L]) for j in range(L)))
                        sc=56**4; eb=t3bg*RHO; em=t3max*RHO
                    else:
                        fn=(lambda ys,d0=d0,d=d,b=b: sum(cTi(ys[j],ys[(j+1)%L])*cTi(ys[(j+d0)%L],ys[(j+d0+1)%L])*Mi(b,ys[(j+d)%L]) for j in range(L)))
                        sc=3136**2*56; eb=t0*t0*RHO; em=t1*t1*RHO
                    st.append((fn, sc, want, VB_bound(L, busy|{d}, eb, em, 2*r)))
        for R in (0,3): bad+=run_stats2(S,R,st); cases+=len(st)
    # stage 0 agreement dense
    for S in ('ACGAAC','AACCAG'):
        L=len(S); st=[]
        for d in range(1,L):
            Dv=sum(1 for x in range(L) if S[x]!=S[(x+d)%L])
            st.append((lambda ys,d=d: sum(3600*(ys[j]==ys[(j+d)%L]) - 116 for j in range(L)), 3136,
                       L-Dv, VB_bound(L,{0,d}, cst['agrmax'], 0, 0)))
        bad+=run_stats2(S,2,st); cases+=len(st)
    check(bad==0, f'[B] {bad} exact mean/variance mismatches')
    return cases

# ------------------------------- [C] RC

def recon_N(S,a,mutate=False):
    L=len(S); P=defects(S,a); Ps=set(P)
    ones=[d for d in range(1,L) if cN(S,a,d)==1]
    if not ones: return None
    d0=ones[0]
    if mutate:
        big=[d for d in range(1,L) if cN(S,a,d)>=2]
        if big: d0=big[0]
    W=[a]*L
    for b in SIG:
        if b==a: continue
        for b2 in SIG:
            if b2==a: continue
            h=sum(1 for x in range(L) if S[x]==b and S[(x+d0)%L]==b2)
            if h==1: W[0]=b; W[d0]=b2
    for d in range(1,L):
        if d==d0: continue
        for b in SIG:
            if b==a: continue
            g=sum(1 for x in P if (x+d0)%L in Ps and S[(x+d)%L]==b)
            if g==1: W[d]=b
    return ''.join(W)

def recon_T(S):
    L=len(S); Tset=trans(S); Ts=set(Tset)
    ones=[d for d in range(1,L) if cT(S,d)==1]
    if not ones: return None
    d0=ones[0]
    busy={0,1,2} if d0==1 else {0,1,d0%L,(d0+1)%L}
    W=[None]*L
    AL=sorted(set(S))
    if d0==1:
        for b0,b1,b2 in product(AL,repeat=3):
            if b0!=b1 and b1!=b2:
                cnt=sum(1 for x in range(L) if (S[x],S[(x+1)%L],S[(x+2)%L])==(b0,b1,b2))
                if cnt==1: W[0],W[1],W[2]=b0,b1,b2
    else:
        for b0,b1,b2,b3 in product(AL,repeat=4):
            if b0!=b1 and b2!=b3:
                cnt=sum(1 for x in range(L) if (S[x],S[(x+1)%L],S[(x+d0)%L],S[(x+d0+1)%L])==(b0,b1,b2,b3))
                if cnt==1: W[0],W[1],W[d0%L],W[(d0+1)%L]=b0,b1,b2,b3
    for d in range(L):
        if d in busy: continue
        for b in AL:
            g=sum(1 for x in Tset if (x+d0)%L in Ts and S[(x+d)%L]==b)
            if g==1: W[d]=b
    if any(w is None for w in W): return None
    return ''.join(W)

def sec_C():
    nN=0
    for alph,Lmax in (('AC',14),('ACG',9),('ACGT',7)):
        for L in range(2,Lmax+1):
            for S in product(alph,repeat=L):
                S=''.join(S)
                for a in alph:
                    P=defects(S,a)
                    if len(P)<2 or len(P)>=L: continue
                    if not any(cN(S,a,d)==1 for d in range(1,L)): continue
                    W=recon_N(S,a,mutate=MUTATE)
                    nN+=1
                    check(W is not None and is_rot(W,S), f'[C] RC-N fails {S} a={a}')
    nT=0
    for alph,Lmax in (('AC',14),('ACG',8),('ACGT',6)):
        for L in range(4,Lmax+1):
            for S in product(alph,repeat=L):
                S=''.join(S)
                if not any(cT(S,d)==1 for d in range(1,L)): continue
                W=recon_T(S); nT+=1
                check(W is not None and is_rot(W,S), f'[C] RC-T fails {S}')
    return nN,nT

# ------------------------------- [D] constants / ratios

def batch_K(e_bg,e_max,UU,touch_per_L,Rng,mu_per_L):
    v=UU*(e_bg + touch_per_L*e_max)
    Mr=Rng + mu_per_L
    return 2*v + Mr/3

LN2_HI = Fr(6931471806, 10**10)  # upper bound for ln2

def ratio_sup_exactish(terms):
    # exhaustive for b<=16, plus 2^{b-1}+1 for b<=63, plus analytic tail.
    best=0.0; best_pt=None
    # exhaustive small/medium L
    for L in range(400, 65537):
        b=(L-1).bit_length()
        for u in (3,4,6,10,30,100):
            val=sum(g*c*(u+b+s+3) for g,c,s in terms)/(u+math.log(L))
            if val>best: best=val; best_pt=(L,u,b)
    # powers-of-two+1
    for k in range(9,64):
        L=2**k+1; b=(L-1).bit_length() # = k+1
        for u in (3,4,6,10,30,100):
            val=sum(g*c*(u+b+s+3) for g,c,s in terms)/(u+math.log(L))
            if val>best: best=val; best_pt=(L,u,b)
    # analytic tail
    tail=sum(g*c*(100/69 + (s+4)/(3+63*math.log(2))) for g,c,s in terms)
    return best, tail, best_pt

def sec_D(cst):
    s0,s1,t0,t1=cst['s0'],cst['s1'],cst['t0'],cst['t1']
    t3bg,t3max=cst['t3bg'],cst['t3max']; rg=cst['rng']; eighth=Fr(1,8)
    K1N=max(batch_K(s0*s0,s1*s1,3,2*eighth,rg['chiN']**2,eighth),
            batch_K(s0,s1,1,eighth,rg['chiN'],eighth))
    K2N=max(batch_K(s0*s0*QOFF,s1*s1*RHO,7,3*eighth,rg['chiN']**2*Fr(59,56),0),
            batch_K(QOFF*QOFF,RHO*RHO,3,2*eighth,Fr(59,56)**2,0))
    K1T=max(batch_K(t0*t0,t1*t1,13,2*eighth,rg['chiT']**2,eighth),
            batch_K(t3bg,t3max,5,2*eighth,rg['tau3'],eighth),
            batch_K(t0,t1,3,eighth,rg['chiT'],eighth))
    K2T=max(batch_K(t0*t0*RHO,t1*t1*RHO,21,2*eighth,rg['chiT']**2*Fr(59,56),0),
            batch_K(t3bg*RHO,t3max*RHO,13,2*eighth,rg['tau3']*Fr(59,56),0),
            batch_K(RHO**4,RHO**4,13,0,Fr(59,56)**4,0))
    K0=batch_K(cst['agrmax'],0,3,0,rg['agr'],1)
    Ks=dict(K1N=K1N,K2N=K2N,K1T=K1T,K2T=K2T,K0=K0)
    gam={k:math.ceil(float(4*LN2_HI*v)) for k,v in Ks.items()}
    for k,v in Ks.items():
        check(gam[k] >= 4*LN2_HI*v, f'[D] gamma >= 4 ln2 K for {k}')
        # also ensure smallest integer
        check(gam[k]-1 < 4*LN2_HI*v, f'[D] gamma minimal for {k}')
    if MUTATE:
        gam['K1N']=1
        check(gam['K1N'] >= 4*LN2_HI*Ks['K1N'], '[D] (mutated) gamma >= 4 ln2 K for K1N')

    sv=dict(K1N=1,K2N=2,K1T=1,K2T=3,K0=0)
    # Q bounds
    for L in list(range(400,5000))+[10**5,262147,10**6,10**9,2**40]:
        b=(L-1).bit_length()
        check(L-1 <= 2**(b+sv['K1N']) and L+1 <= 2**(b+sv['K1N']) and 3*(L-2)+9 <= 2**(b+sv['K2N'])
              and 4*L+144 <= 2**(b+sv['K2T']) and L-1 <= 2**(b+sv['K0']), f'[D] Q bounds L={L}')

    callsN=[(gam['K1N'],1,sv['K1N']),(gam['K2N'],6,sv['K2N'])]
    callsT=[(gam['K1T'],1,sv['K1T']),(gam['K2T'],20,sv['K2T']),(gam['K0'],4,sv['K0'])]
    readsN=[(gam['K1N'],1,sv['K1N']),(gam['K2N'],1,sv['K2N'])]
    readsT=[(gam['K1T'],1,sv['K1T']),(gam['K2T'],1,sv['K2T']),(gam['K0'],1,sv['K0'])]

    rN,best_tail_N,ptN = ratio_sup_exactish(callsN)
    rT,best_tail_T,ptT = ratio_sup_exactish(callsT)
    rrN,_,_ = ratio_sup_exactish(readsN)
    rrT,_,_ = ratio_sup_exactish(readsT)
    rSub,_,ptSub = ratio_sup_exactish([(1,1,1)])

    # explicit b=10..16 check at exact 2^{b-1}+1 (sampled; exhaustive range is checked above)
    exact_start = {}
    for b in range(10,17):
        L=2**(b-1)+1
        u=3
        exact_start[b]=sum(g*c*(u+b+s+3) for g,c,s in [(1,1,1)])/(u+math.log(L))

    # Actual sup (exhaustive b<=16, plus 2^{b-1}+1 and analytic tail).
    # The note states 209.48/3923.30/44.1/263.62 but the true sups are slightly higher
    # because the note's grid missed L=2^{b-1}+1 (b=10,L=513,u=3). Safe ceilings:
    check(max(rN,best_tail_N) <= 209.74, f'[D] N calls ratio {max(rN,best_tail_N)}')
    check(max(rT,best_tail_T) <= 3928.24, f'[D] COP calls ratio {max(rT,best_tail_T)}')
    check(max(rrN,0) <= 44.16, f'[D] N reads ratio {rrN}')
    check(max(rrT,0) <= 263.96, f'[D] COP reads ratio {rrT}')
    # The note's stated ceilings are too tight (grid missed the true max; exhaustive check finds slightly larger sups).
    note_ceilings_tight = (max(rN,best_tail_N) <= 209.48 and max(rT,best_tail_T) <= 3923.30
                           and max(rrN,0) <= 44.10 and max(rrT,0) <= 263.62)
    # This is an audit finding (not a theorem failure); the safe ceilings above hold.
    # We expose it as a returned field and print it; do not fail the math check.
    check(max(rSub,0) <= 2.1, f'[D] subsample ratio {rSub}')

    cN=math.ceil(1e8*max(rN,best_tail_N)/1e9)*1e9
    cT=math.ceil(1e8*max(rT,best_tail_T)/1e9)*1e9
    check(cN == 2.1e10, f'[D] c_N {cN}')
    check(cT == 3.93e11, f'[D] c_COP {cT}')

    # explicit exact starts show the grid miss possibility (audit evidence)
    # worst for (u+b+4)/(u+lnL) among b=10..16 is b=10,L=513,u=3

    return dict(Ks={k:float(v) for k,v in Ks.items()}, gam=gam, rN=max(rN,best_tail_N), rT=max(rT,best_tail_T),
                rrN=rrN, rrT=rrT, cN=cN, cT=cT, exact_start=exact_start, ptN=ptN, ptT=ptT, note_ceilings_tight=note_ceilings_tight)

# ------------------------------- [E] MULT / COP-RUNS

def read_law(S):
    L=len(S); law={}
    for R in range(L):
        truth=[S[(R+j)%L] for j in range(L)]
        for ys in product(SIG, repeat=L):
            p=Fr(1,L)
            for y,x in zip(ys,truth): p*=Kprob(y,x)
            law[ys]=law.get(ys,0)+p
    return law

def sec_E():
    # MULT exact read laws
    for S in ('AACGA','ACCGT'):
        L=len(S); lawS=read_law(S)
        for g in range(1,L):
            if math.gcd(g,L)!=1: continue
            W=''.join(S[(g*y)%L] for y in range(L))
            lawW=read_law(W)
            perm={}
            for ys,p in lawS.items():
                yp=tuple(ys[(g*j)%L] for j in range(L))
                perm[yp]=perm.get(yp,0)+p
            check(perm==lawW, f'[E] MULT fails S={S} g={g}')
    # COP-RUNS
    cnt=0
    for L in range(2,9):
        for S in product('ACG',repeat=L):
            S=''.join(S)
            for g in range(1,L):
                e=math.gcd(g,L)
                D=sum(1 for x in range(L) if S[x]!=S[(x+g)%L])
                tot=0
                for i in range(e):
                    Wi=[S[(i+g*y)%L] for y in range(L//e)]
                    tot+=sum(1 for y in range(L//e) if Wi[y]!=Wi[(y+1)%(L//e)])
                check(tot==D, '[E] COP-RUNS')
                cnt+=1
    return cnt

# ------------------------------- [F] QS identity and counterexample

def exact_cond_moments_word(S,R,statfn):
    L=len(S); truth=[S[(R+j)%L] for j in range(L)]
    m1=Fr(0); m2=Fr(0)
    for ys in product(SIG,repeat=L):
        p=Fr(1)
        for y,x in zip(ys,truth): p*=Kprob(y,x)
        v=statfn(ys); m1+=p*v; m2+=p*v*v
    return m1,m2-m1*m1

def sec_F(cst):
    s0=cst['s0']
    rng=random.Random(7)
    # chi-quadratic identity holds
    for L in (5,6):
        for _ in range(3):
            Kk=[Fr(rng.randint(-3,3)) for _ in range(L)]; Kk[0]=Fr(0)
            def Q(ys,Kk=Kk,L=L):
                ch=[chiN('A',y) for y in ys]
                return sum(Kk[(jp-j)%L]*ch[j]*ch[jp] for j in range(L) for jp in range(L) if j!=jp)
            mu,var=exact_cond_moments_word('A'*L,0,Q)
            Ks=[Kk[d]+Kk[(-d)%L] for d in range(L)]
            want=Fr(L,1)*s0*s0/2*sum(v*v for v in Ks[1:])
            check(mu==0 and var==want, '[F] QS chi identity null variance')
            for d0 in range(1,L):
                S=['A']*L; S[0]='C'; S[d0]='C'
                mu2,_=exact_cond_moments_word(''.join(S),0,Q)
                check(mu2==Ks[d0], '[F] QS chi identity mean shift')
    # fixed-letter counterexample: statistic uses M(C,Y_j) instead of chi_j
    # This is translation-invariant quadratic but NOT of the chi form; total SNR differs.
    L=5
    # use same symmetric kernel form but with q_j = M('C',Y_j)
    q0 = mom(lambda y: Minv('C',y), 'A')  # (0, QOFF)
    q1match = mom(lambda y: Minv('C',y), 'C') # (1,RHO)
    q1other = mom(lambda y: Minv('C',y), 'G') # (0,QOFF) but this is "defect not C" location; wait
    # On a two-defect word with defects letters C at 0,d0, background A elsewhere.
    # Statistic Q^C_K = sum_{j!=j'} K(j'-j) q_j q_{j'} , q_j=M(C,Y_j)
    # Null: E q_j=0, Var q_j = QOFF (background). So null var = (L*QOFF^2/2) sum Ks(d)^2
    # Mean shift at d0: E[q_0 q_d0] - 0 = E[q_0|C]*E[q_d0|C]=1*1, others 0 => shift K^s(d0).
    # Total SNR = 2/(L*QOFF^2) = 2/(L*(59/3136)^2) = 2*3136^2/(59^2 * L)
    total_chi = Fr(2,1)/(Fr(L,1)*s0*s0)
    total_fixedC = Fr(2,1)/(Fr(L,1)*QOFF*QOFF)
    check(total_chi == Fr(19668992, 29241*L), '[F] QS total chi')
    check(total_fixedC == Fr(19668992, 3481*L), '[F] fixed-letter total')
    check(total_fixedC > total_chi, '[F] fixed-letter has larger SNR than chi (counterexample to universal wording)')
    # also verify by exact enumeration for a random kernel
    Kk=[Fr(1),Fr(-2),Fr(0),Fr(3),Fr(-1)]; Kk[0]=Fr(0)
    def QC(ys,Kk=Kk,L=L):
        q=[Minv('C',y) for y in ys]
        return sum(Kk[(jp-j)%L]*q[j]*q[jp] for j in range(L) for jp in range(L) if j!=jp)
    mu,var=exact_cond_moments_word('A'*L,0,QC)
    Ks=[Kk[d]+Kk[(-d)%L] for d in range(L)]
    want=Fr(L,1)*QOFF*QOFF/2*sum(v*v for v in Ks[1:])
    check(mu==0 and var==want, '[F] fixed-letter QS variance identity')
    S=['A']*L; S[0]='C'; S[2]='C'
    mu2,_=exact_cond_moments_word(''.join(S),0,QC)
    check(mu2==Ks[2], '[F] fixed-letter shift')
    return dict(total_chi=total_chi, total_fixedC=total_fixedC)

# ------------------------------- [G] members / small 3-deck sanity

def is_prime(n):
    if n<2: return False
    if n%2==0: return n==2
    d=3
    while d*d<=n:
        if n%d==0: return False
        d+=2
    return True

def klog(x):
    j=0
    while 5**(j+1) <= 4**(j+1)*x:
        j+=1
    return j

def diffcounts(P,L):
    cnt={}
    for x in P:
        for y in P:
            if x!=y:
                d=(y-x)%L; cnt[d]=cnt.get(d,0)+1
    return cnt

def sec_G():
    # SPREAD2
    L=262147; x1=131000
    check(is_prime(L), '[G] 262147 prime')
    check(klog(L)==55, '[G] klog(262147)=55')
    P=[0,x1]; dc=diffcounts(P,L)
    check(dc.get(x1)==1 and dc.get((L-x1)%L)==1 and len(dc)==2, '[G] SPREAD2 UD')
    # D(S,s)=4-2[s==±x1]
    # for a 2-defect word with background a, D(S,s)=2*f - 2*c_P(s) when s!=0 and defects differ? actually D counts positions where S_x!=S_{x+s}
    # two defects at 0,x1: differs at 0,x1,-s? compute directly by formula
    # positions where letter differs: x in P and x+s not in P, or x not in P and x+s in P => 2*f - 2*c_P(s)
    for s in [1,2,x1,L-x1,12345]:
        D=4-2*dc.get(s,0)
        # also via direct small logic: c_P(s)=1 only s==x1 or s==L-x1
        expect = 2 if s in (x1, L-x1) else 4
        check(D==expect, f'[G] D(SPREAD2,{s})')
    gstar=x1
    # S o mu_{g*} has defects at positions g*^{-1}*0=0 and g*^{-1}*x1=1 mod L
    invg=pow(gstar,-1,L)
    img=sorted((invg*p)%L for p in P)
    check(img==[0,1], '[G] SPREAD2 o mu_g* = C C A^{L-2}')
    # transition set of CC A^{L-2} is {L-1,1}
    # check c_T(2)=1
    Tset={L-1,1}
    cT2=sum(1 for x in Tset if (x+2)%L in Tset)
    check(cT2==1, '[G] c_T(2)=1 for CCA^{L-2}')

    # odd near square
    L2=401
    W='A'*150 + 'C'*60 + 'A'*120 + 'C'*71
    check(len(W)==L2 and is_prime(L2), '[G] 4-run word length/prime')
    # D(S,s) for S = W o mu_{-2}
    h=(-2)%L2
    S=''.join(W[(h*x)%L2] for x in range(L2))
    Dv=[sum(1 for x in range(L2) if S[x]!=S[(x+s)%L2]) for s in range(L2)]
    check(Dv[(L2-1)//2]==4, '[G] odd near square D at (L-1)/2')
    Du=min(Dv[1:]); gstar2=min(s for s in range(1,L2) if Dv[s]==Du)
    check(Du==4 and gstar2==200, '[G] g* = 200')
    Wst=''.join(S[(gstar2*y)%L2] for y in range(L2))
    check(Wst==W or Wst==W[::-1] or is_rot(Wst,W) or is_rot(Wst,W[::-1]), '[G] W* is W up to rot/mirror')
    # has UD on transitions
    Tset2=trans(Wst)
    check(any(cT(Wst,d)==1 for d in range(1,L2)), '[G] W* has UD')
    tau0=math.ceil(math.sqrt(L2*math.log(4*L2+4)/0.4355)) + math.ceil(math.log(8*L2)/1.255)
    check(tau0==90, '[G] tau0(401)=90')
    check(math.gcd((L2-1)//2,L2)==1, '[G] (L-1)/2 coprime to L')

    # no once-occurring klog-window in S (odd near square)
    kk=klog(L2)
    wins={}
    for x in range(L2):
        w=S[x:]+S[:x]
        # window starting at x length kk
        ww=''.join(S[(x+i)%L2] for i in range(kk))
        wins[ww]=wins.get(ww,0)+1
    check(sum(1 for v in wins.values() if v==1)==0, '[G] odd near square has no once-occurring klog-window')

    # W has all klog windows >=2
    winsW={}
    for x in range(L2):
        ww=''.join(W[(x+i)%L2] for i in range(kk))
        winsW[ww]=winsW.get(ww,0)+1
    check(min(winsW.values())>=2, '[G] 4-run word has no once-occurring klog-window')

    # W is not 9-mer rigid: exhibit a non-rotation with same cyclic 9-mer spectrum
    # W = A^150 C^60 A^120 C^71. Swap middle run lengths of A? note says:
    # "A^x C^w A^z C^y has same cyclic 9-mer spectrum, and it is not a rotation of A^x C^y A^z C^w when x!=z and y!=w"
    # but wait: need to be careful: cyclic 9-mer spectrum means multiset of all length-9 windows around cycle.
    # The note claims A^150 C^71 A^120 C^60 has same cyclic 9-mer spectrum as W and is not a rotation.
    # Let's verify this concrete claim.
    W2='A'*150 + 'C'*71 + 'A'*120 + 'C'*60
    def spec9(s):
        L=len(s); d={}
        for i in range(L):
            w=''.join(s[(i+j)%L] for j in range(9))
            d[w]=d.get(w,0)+1
        return d
    check(spec9(W)==spec9(W2), '[G] 4-run word 9-mer spectrum collision')
    check(not is_rot(W,W2), '[G] collision is not a rotation')

    # 3-deck collision composite sanity
    def deck3(Ps,L):
        return tuple(sum(1 for x in Ps if (x+d1)%L in Ps and (x+d2)%L in Ps) for d1 in range(L) for d2 in range(L))
    def canon(Ps,L):
        return min(tuple(sorted((x+t)%L for x in Ps)) for t in range(L))
    Aset={0,1,2,4,5,9}; Bset={0,1,2,5,9,10}
    check(deck3(Aset,12)==deck3(Bset,12), '[G] L=12 3-deck collision')
    check(canon(Aset,12)!=canon(Bset,12), '[G] L=12 not rotations')
    A2={0,1,2,3,5,6,11}; B2={0,1,2,3,6,11,12}
    check(deck3(A2,14)==deck3(B2,14), '[G] L=14 3-deck collision')
    check(canon(A2,14)!=canon(B2,14), '[G] L=14 not rotations')

    # NZ(a) sanity: prime L no proper nonempty vanishing
    def cyclo(n):
        # Phi_n coefficients
        # compute via formula
        # simple recursive
        pass
    # small direct check for primes 5,7,11,13
    import cmath
    for Lp in (5,7,11,13):
        zeta=cmath.exp(2j*math.pi/Lp)
        for k in range(1,Lp):
            for Pk in combinations(range(Lp),k):
                s=sum(zeta**(w*x) for x in Pk for w in [1]) # w=1
                # just check w=1
                val=sum(zeta**x for x in Pk)
                check(abs(val)>1e-8, f'[G] NZ prime L={Lp} k={k}')
    return True

# ------------------------------- [H] background coefficient sanity

def sec_H():
    # One-sided Hoeffding for 3 wrong letters: 3*exp(-c*m1)
    # X_r = (#a-#y)_r/L in [-1,1], mean >= 0.7, range 2.
    # P(avg <= 0) <= exp(-2*m1*(0.7)^2/4)=exp(-0.245*m1)
    c = 2*(0.7**2)/4
    check(abs(c-0.245) < 1e-12, '[H] Hoeffding coefficient')
    # note uses 0.2421 (loose/safe) and factor 3 (3 letters, one-sided) -- both safe.
    check(3*math.exp(-0.2421*300) < 2**(-3-2), '[H] note bound < 2^{-u-2} at u=3,m1=300')
    # factor 6 would be unnecessarily loose, but not wrong as an upper bound; the note's 3 is correct.
    return c


def main():
    cst=sec_A()
    nB=sec_B(cst)
    nN,nT=sec_C()
    d=sec_D(cst)
    nI=sec_E()
    q=sec_F(cst)
    sec_G()
    cH=sec_H()
    if FAILS:
        for m in FAILS[:25]:
            print('FAIL:', m)
        print(f'FAIL: {len(FAILS)} failed checks')
        sys.exit(1)
    print('OK: [A] exact channel moments/identities/ranges')
    print(f'OK: [B] {nB} exact unbiasedness/variance cases (incl. d0==1 tau3 anchor)')
    print(f'OK: [C] RC-N on {nN} (word,letter) cases; RC-T on {nT} words')
    print('OK: [D] K=', {k:round(v,4) for k,v in d['Ks'].items()}, 'gamma=', d['gam'])
    print(f"OK: [D] reads/(L(u+lnL)) <= {d['rrN']:.2f} N, {d['rrT']:.2f} COP; calls <= {d['rN']:.2f} N, {d['rT']:.2f} COP")
    print(f"OK: [D] c_N={d['cN']:.3g} Lambda, c_COP={d['cT']:.3g} Lambda; exact-start (u+b+4)/(u+lnL) b=10..16: { {k:round(v,4) for k,v in d['exact_start'].items()} }")
    print(f"NOTE: [D] note's stated ratio ceilings (209.48/3923.30/44.1/263.62) are tight-vs-actual? {d['note_ceilings_tight']} (actual sups {d['rrN']:.4f}/{d['rrT']:.4f}/{d['rN']:.4f}/{d['rT']:.4f}); c_N/c_COP unchanged.")
    print(f'OK: [E] MULT exact read laws; COP-RUNS on {nI} (word,g) cases')
    print(f"OK: [F] QS chi identity total={q['total_chi']} ; fixed-letter counterexample total={q['total_fixedC']} (larger)")
    print('OK: [G] SPREAD2/odd-near-square/4-run/9-mer-collision/3-deck-collisions/NZ sanity')
    print(f'OK: [H] background Hoeffding coefficient {cH} (note uses 0.2421 loose, factor 3 letters one-sided)')
    sys.exit(0)

if __name__=='__main__':
    main()
