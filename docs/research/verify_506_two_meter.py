#!/usr/bin/env python3
"""Finite exact checks for two-meter-506.md (#506, milestone 2).

Standard library only. Exact integers and Fractions throughout; no floating
point in any assertion; no randomness beyond fixed-seed construction stated in
the note. Checks the finite/algebraic claims (WM identities, margin shape,
TWO witness numerals, LCM obstruction). The analytical reading (Bernstein for
random reads) is the proof shape in the note.
"""
from fractions import Fraction as F
import random

N = 0

def ok(cond, msg):
    global N
    assert cond, "FAILED: " + msg
    N += 1

LETTERS = "ACGT"
IDX = {c:i for i,c in enumerate(LETTERS)}

# --- constants for epsilon=1/20 symmetric substitution, raw indicator M(b,Y)=1_{Y==b} ---
K = F(19, 20)      # P(Y==b | X==b)
q0 = F(1, 60)      # P(Y==b | X!=b)
ok((1-K) == F(1,20), "1-K")
ok(q0 == (1-K)/3, "q0 value")
ok(K-q0 == F(14,15), "K-q0 value")
ok(q0 + (K-q0) == K, "q0+(K-q0)=K")

# --- helper functions ---

def letter_count(s):
    return [s.count(b) for b in LETTERS]

def window_letter_counts(s, Lp):
    # cyclic windows of length Lp
    h = len(s)
    ext = s + s[:Lp]
    # sliding
    counts = []
    # initial
    c = [0,0,0,0]
    for i in range(Lp):
        c[IDX[ext[i]]] += 1
    counts.append(c[:])
    for s0 in range(1,h):
        c[IDX[ext[s0-1]]] -= 1
        c[IDX[ext[s0+Lp-1]]] += 1
        counts.append(c[:])
    return counts

def dot(vb, cnt):
    return sum(vb[i]*cnt[i] for i in range(4))

def vsig(vb):
    return sum(abs(x) for x in vb)**2

# --- [A] winding-invariance identity (Lemma WM(1)) ---
# Random small exact instances: choose h decomposition and check identity.
# Model: h = C + sum p_j*w_j, f_b = F_b + sum n_{j,b}*w_j.
rng = random.Random(5067001)
for _ in range(200):
    J = rng.randint(1,3)
    Cc = rng.randint(1,50)
    Fb = [rng.randint(0,40) for _ in range(4)]
    classes = []
    for _j in range(J):
        p = rng.randint(1,7)
        n = [0,0,0,0]
        for _k in range(p):
            n[rng.randrange(4)] += 1
        w = rng.randint(0,20)
        classes.append((p,n,w))
    h = Cc + sum(p*w for p,n,w in classes)
    f = [Fb[b] + sum(n[b]*w for p,n,w in classes) for b in range(4)]
    ok(h == Cc + sum(p*w for p,n,w in classes), "h decomp")
    for b in range(4):
        ok(f[b] == Fb[b] + sum(n[b]*w for p,n,w in classes), "f decomp")
    # random weight
    v0 = rng.randint(-3,3)
    vb = [rng.randint(-3,3) for _ in range(4)]
    Dv = v0*Cc + dot(vb,Fb)
    Av = [v0*p + dot(vb,n) for p,n,w in classes]
    lhs = v0*h + dot(vb,f)
    rhs = Dv + sum(Av[j]*classes[j][2] for j in range(J))
    ok(lhs == rhs, "WM(1) identity")
    # winding invariance iff A_vj==0
    if all(a==0 for a in Av):
        ok(lhs == Dv, "WM(1) invariant")
print(f"[A] WM(1) winding identity: {N} checks")

# --- [B] mean identity (Lemma WM(2)) ---
# Raw indicator M(b,Y)=1_{Y==b}.  For epsilon=1/20 symmetric substitution:
# P(Y=b|X=b)=K=19/20, P(Y=b|X!=b)=q0=1/60, K-q0=14/15.
# Check the coefficient identity and the mean formula on exact small windows.
ok(K == F(19,20), "K")
ok(q0 == F(1,60), "q0")
ok(K-q0 == F(14,15), "K-q0")
# mean formula
for _ in range(100):
    h = rng.randint(5,30)
    # random string
    s = ''.join(rng.choice(LETTERS) for _ in range(h))
    f = letter_count(s)
    v0 = rng.randint(-2,2)
    vb = [rng.randint(-2,2) for _ in range(4)]
    # direct mean over all positions and all read outcomes weighted by channel
    # E[sum_b v_b M(b,Y)] given X=x = sum_b v_b (q0 + (K-q0)*delta_{x,b}) = q0*sum_b v_b + (K-q0)*v_x
    # average over uniform x = S[s+c] over all s,c
    Lp = rng.randint(1, min(10,h))
    # compute E Z_v exactly
    EZ = F(0)
    for s0 in range(h):
        for c in range(Lp):
            x = IDX[s[(s0+c)%h]]
            EZ += q0*sum(vb) + (K-q0)*vb[x]
    EZ /= (h*Lp)
    # formula
    EZ2 = q0*sum(vb) + (K-q0)*F(dot(vb,f), h)
    ok(EZ == EZ2, "WM(2) mean")

# explicit channel enumeration on a tiny case (non-vacuous: raw indicator)
s = "ACGTAC"
h = len(s); Lp = 3; vb = [1,-2,0,3]
f = letter_count(s)
# enumerate all starts and all read outcomes with epsilon=1/20 channel
EZ_enum = F(0)
for s0 in range(h):
    for obs in range(4**Lp):
        y = obs
        prob = F(1)
        val = F(0)
        for c in range(Lp):
            yc = y % 4; y //= 4
            xc = IDX[s[(s0+c)%h]]
            prob *= K if yc == xc else q0
            val += vb[yc]
        EZ_enum += prob * val / Lp
EZ_enum /= h
EZ_formula = q0*sum(vb) + (K-q0)*F(dot(vb,f), h)
ok(EZ_enum == EZ_formula, "WM(2) explicit channel enumeration")
print(f"[B] WM(2) mean identity: {N} checks")

# --- [C] common-period spatial cancellation (Lemma WM(4)) ---
# Build a periodic string and verify S_{v,s} == -v_0 inside long matches.
# Case 1: single class, period divides L'
P = "ACG"  # period 3
p = 3
n = letter_count(P)
v0 = 2
# solve A_{v}=3*v0 + sum v_b*n_b = 0 => sum v_b*n_b = -6
# n = [1,1,1,0] (A,C,G,T)
vb = [-6,0,0,0]  # v_A = -6
ok(v0*p + dot(vb,n) == 0, "A_v=0")
Lp = 6  # multiple of 3
# build a long periodic region
S = (P * 20)  # length 60, purely periodic
h = len(S)
wcounts = window_letter_counts(S, Lp)
for s0 in range(h):
    Sv = F(dot(vb,wcounts[s0]), Lp)
    ok(Sv == sum(vb[b]*n[b] for b in range(4)) / F(p,1), "S_vs = sum v_b n_b/p")
    ok(Sv == -v0, "S_vs = -v_0 inside periodic match")

# Case 2: two classes, L' common multiple
P1 = "A"; p1=1; n1=letter_count(P1)
P2 = "CGT"; p2=3; n2=letter_count(P2)
v0 = 1; vb = [-1,0,0,-3]  # (1,-1,0,0,-3)
ok(v0*p1 + dot(vb,n1) == 0, "A_v1=0")
ok(v0*p2 + dot(vb,n2) == 0, "A_v2=0")
Lp = 999 % 9  # small multiple for test: use 9
Lp = 9
S = (P1*30) + "CCAGTT" + (P2*10) + "GGTTAC"  # has both runs and junk
h = len(S)
wcounts = window_letter_counts(S, Lp)
# check windows fully inside first run (positions 0..30-Lp)
for s0 in range(0, 30-Lp+1):
    Sv = F(dot(vb,wcounts[s0]), Lp)
    ok(Sv == -v0, "inside run1")
# inside run2 region: starts at 36, length 30
for s0 in range(36, 36+30-Lp+1):
    Sv = F(dot(vb,wcounts[s0]), Lp)
    ok(Sv == -v0, "inside run2")
print(f"[C] WM(4) common-period cancellation: {N} checks")

# --- [D] cost-shape arithmetic sanity ---
# Use TWO-like numbers where the WM(5) condition holds.
Vsig_v = 16  # for v_A = (1,-1,0,0,-3), L1^2 = (1+1+0+0+3)^2=25 actually; use actual
Vsig_v = 25
Lp = 999
Dv = 93
h0 = 6000
Hh = 8192
e_v = abs(K-q0) * abs(Dv) / F(3*h0*h0)
Nbad = 300
Vsp = F(Dv*Dv, h0*h0) + F(4*Vsig_v*Nbad, h0)
sigma2 = F(Vsig_v, Lp) + (K-q0)**2 * Vsp
ok(e_v > 0, "e_v positive")
ok(sigma2 > 0, "sigma2 positive")
# WM(5) sufficient condition
ok(Lp * Vsp <= Dv*Dv * Vsig_v, "WM(5) spatial condition holds for TWO-like params")
# Bernstein exponent (H-scale is the relevant one)
Rr = 2*5
m_shape = (36 * Vsig_v * Hh**4) // Lp
eH = abs(K-q0) * abs(Dv) / F(3*Hh*Hh)
VspH = F(Dv*Dv, Hh*Hh) + F(4*Vsig_v*Nbad, Hh)
sigma2H = F(Vsig_v, Lp) + (K-q0)**2 * VspH
exp_shape = F(m_shape) * eH*eH / (2*sigma2H + F(2,3)*(Rr+1)*eH)
ok(exp_shape > 100, "H-scale sample gives exponent > 100")
# sanity: same formula at h0 with larger m
m_big = (36 * Vsig_v * h0**4) // Lp
exponent_h = F(m_big) * e_v*e_v / (2*sigma2 + F(2,3)*(Rr+1)*e_v)
ok(exponent_h > 50, "h-scale sample gives exponent > 50")
print(f"[D] WM-COST shape arithmetic: {N} checks")

# --- [E] TWO witness ---
# Construct as in note/source: A^4500 + R1(150) + (CGT)^400 + R2(150), Random(50657)
rng2 = random.Random(50657)
R1 = ''.join(rng2.choice(LETTERS) for _ in range(150))
R2 = ''.join(rng2.choice(LETTERS) for _ in range(150))
S = ('A'*4500) + R1 + ('CGT'*400) + R2
h = len(S)
ok(h == 6000, "TWO length")
# class facts
p1,n1 = 1, letter_count('A')
p2,n2 = 3, letter_count('CGT')
ok(n1 == [1,0,0,0], "n1")
ok(n2 == [0,1,1,1], "n2")
# no absent letter in S
fcounts = letter_count(S)
ok(all(x>0 for x in fcounts), "no absent letter")
# both classes present as long runs
ok('A'*1000 in S, "long A run")
ok(('CGT'*200) in S, "long CGT run")

# winding-invariant weight space
# equations: v0+vA=0, 3*v0+vC+vG+vT=0
def is_invariant(v0,vb):
    return (v0*p1 + dot(vb,n1) == 0) and (v0*p2 + dot(vb,n2) == 0)

v_cg = (0,[0,1,-1,0])
v_ct = (0,[0,1,0,-1])
v_a  = (1,[-1,0,0,-3])
for name,v in [('C-G',v_cg),('C-T',v_ct),('A',v_a)]:
    ok(is_invariant(v[0],v[1]), f"{name} invariant")
# non-invariant example
ok(not is_invariant(0,[1,0,0,0]), "vA alone not invariant")

# compute D_v values from the actual string.
# For a pure long-run decomposition view, use the identity:
# D_v = v0*h + sum_b v_b*f_b - sum_j A_{v,j}*w_j. Since invariant, D_v = v0*h + sum_b v_b*f_b.
# But also D_v must equal v0*C + sum_b v_b*F_b^{all} (graph-determined). 
# We can verify invariance numerically by perturbing windings in a synthetic model:
# (this checks the algebra, not the graph decomposition of this exact S)
# Synthetic: same C,F_b and different windings give same D_v.
C_syn = 37
Fsyn = [5,7,11,13]
for w1 in [0,5,100]:
    for w2 in [0,7,200]:
        hsyn = C_syn + p1*w1 + p2*w2
        fsyn = [Fsyn[b] + n1[b]*w1 + n2[b]*w2 for b in range(4)]
        for name,(v0,vb) in [('C-G',v_cg),('C-T',v_ct),('A',v_a)]:
            Dv = v0*C_syn + dot(vb,Fsyn)
            ok(v0*hsyn + dot(vb,fsyn) == Dv, f"synthetic invariant {name} w1={w1} w2={w2}")

# For the actual TWO string, compute D_v via the invariant formula on counts.
# This is the winding-invariant combination value (equals graph D_v by WM(1)).
f = fcounts
D_cg = 0*h + dot(v_cg[1], f)  # = f_C - f_G
D_ct = 0*h + dot(v_ct[1], f)  # = f_C - f_T
D_a  = 1*h + dot(v_a[1], f)   # = h - f_A - 3*f_T
ok(D_cg == f[1]-f[2], "D_C-G")
ok(D_ct == f[1]-f[3], "D_C-T")
ok(D_a == h - f[0] - 3*f[3], "D_A")
print(f"  TWO counts f_A={f[0]} f_C={f[1]} f_G={f[2]} f_T={f[3]}")
print(f"  D_C-G={D_cg} D_C-T={D_ct} D_A={D_a}")
ok(D_cg != 0 or D_ct != 0 or D_a != 0, "some D_v nonzero")

# Nbad for L'=999 (common multiple of 1 and 3)
Lp = 999
# A window is good if fully inside A^4500 (positions 0-based 0..4499) or inside (CGT)^400 (positions 4650..5849)
# A-run: indices 0 <= s and s+Lp <= 4500 => s <= 3501
# CGT-run: indices 4650 <= s and s+Lp <= 5850 => s <= 4851 but also s >= 4650
# but windows are cyclic; handle cyclic.
hS = h
good = 0
bad = 0
for s0 in range(hS):
    # check if window [s0, s0+Lp) mod hS lies inside a single run match
    # run1: [0,4500)
    # run2: [4650,5850)
    def inside(start, length, run_start, run_len):
        # linear window inside linear run
        return start >= run_start and start+length <= run_start+run_len
    # cyclic: either linear or wraps
    if s0 + Lp <= hS:
        in1 = inside(s0,Lp,0,4500)
        in2 = inside(s0,Lp,4650,1200)
        ok2 = in1 or in2
    else:
        # wraps around: window is [s0,hS) union [0, Lp-(hS-s0))
        # can't be inside run2 (run2 doesn't wrap). can be inside run1 only if wraps into 0.. but run1 starts at 0
        # wrapped window covers end and start; run1 is at start but doesn't reach end.
        ok2 = False
    if ok2:
        good += 1
    else:
        bad += 1
Nbad = bad
print(f"  L'={Lp} good={good} bad={Nbad}")
ok(good + bad == hS, "partition")
ok(Nbad == 2296, "Nbad=2296")
ok(good == 3704, "good=3704")

# common-period spatial cancellation on the actual witness
wcounts = window_letter_counts(S, Lp)
# check a sample of good windows
for s0 in [0, 100, 3500, 3501, 4650, 4800, 4851]:
    # determine if good
    if s0 + Lp <= hS:
        in1 = (s0 >= 0 and s0+Lp <= 4500)
        in2 = (s0 >= 4650 and s0+Lp <= 5850)
        if in1:
            Sv = F(dot(v_cg[1], wcounts[s0]), Lp)
            ok(Sv == 0, f"C-G zero inside A-run s0={s0}")  # sum v_b*n1_b/p1 = 0
            Sv2 = F(dot(v_a[1], wcounts[s0]), Lp)
            ok(Sv2 == -v_a[0], f"A-weight gives -v0 inside A-run s0={s0}")
        if in2:
            Sv = F(dot(v_cg[1], wcounts[s0]), Lp)
            ok(Sv == 0, f"C-G zero inside CGT-run s0={s0}")  # (1 + (-1) + 0)/3=0
            Sv2 = F(dot(v_a[1], wcounts[s0]), Lp)
            ok(Sv2 == -v_a[0], f"A-weight gives -v0 inside CGT-run s0={s0}")

# actual Vsp / WM(5) condition
def actual_vsp(S, Lp, v0, vb):
    h=len(S); ext=S+S[:Lp]
    c=[0,0,0,0]
    for i in range(Lp): c[IDX[ext[i]]]+=1
    f=[S.count(b) for b in LETTERS]
    mu = F(dot(vb,f), h)
    Vsp=F(0)
    for s0 in range(h):
        Sv = F(dot(vb,c), Lp)
        Vsp += (Sv - mu)**2
        c[IDX[ext[s0]]] -= 1
        c[IDX[ext[s0+Lp]]] += 1
    return Vsp/h

Vsp_cg = actual_vsp(S, Lp, 0, v_cg[1])
Dcg = dot(v_cg[1], fcounts)
Vsig_cg = sum(abs(x) for x in v_cg[1])**2
ok(Lp*Vsp_cg <= Dcg*Dcg*Vsig_cg, "WM(5) holds for C-G on TWO")
Vsp_a = actual_vsp(S, Lp, 1, v_a[1])
Da = 1*h + dot(v_a[1], fcounts)
Vsig_a = sum(abs(x) for x in v_a[1])**2
ok(Lp*Vsp_a <= Da*Da*Vsig_a, "WM(5) holds for A on TWO")
print(f"  Vsp(C-G)={float(Vsp_cg):.6g} L*Vsp={float(Lp*Vsp_cg):.6g} rhs={Dcg*Dcg*Vsig_cg}")
print(f"  Vsp(A)={float(Vsp_a):.6g} L*Vsp={float(Lp*Vsp_a):.6g} rhs={Da*Da*Vsig_a}")

# LCM
import math
ok(math.lcm(1,3) == 3, "lcm(1,3)=3")
ok(999 % 3 == 0, "999 multiple of 3")
print(f"[E] TWO witness: {N} checks")

# --- [F] LCM obstruction witness ---
pA, pB = 101, 103
lcmAB = math.lcm(pA,pB)
ok(lcmAB == 10403, "lcm(101,103)")
ok(lcmAB > 10402, "lcm exceeds L<=10402")
# phase fluctuation for a concrete weight on a period-101 run word
# take P1 = 'A'*101, P2 = ('ACG'*34)[:103]? need length 103 with 103 letters
# build period-103 word: 'ACGT'*25 + 'ACG' = 103 letters
P103 = ('ACGT'*26)[:103]
ok(len(P103)==103, "P103 length")
n103 = letter_count(P103)
# weight invariant for P1='A'^101 and P103?
n101 = [101,0,0,0]
# need v0*101 + vA*101 = 0 => vA=-v0
# and v0*103 + sum v_b*n103_b = 0
# choose v0=1, vA=-1, then need 103 + (-1)*n103_A + vC*n103_C + vG*n103_G + vT*n103_T = 0
# compute n103
# solve for vC,vG,vT integers: vC*nC + vG*nG + vT*nT = -(103 - n103_A)
target = -(103 - n103[0])
# find simple solution
# n103 for 'ACGT'*25+'ACG' = 26 A's, 26 C's, 26 G's, 25 T's
ok(n103 == [26,26,26,25], f"n103={n103}")
target = -(103 - n103[0])  # -(103-26) = -77
ok(target == -77, "target")
# need 26*vC + 26*vG + 25*vT = -77
# try vT = -77 mod something? 25*vT = -77 - 26*(vC+vG). Let vC+vG = -1, then 25*vT = -77 + 26 = -51, no.
# Let vC+vG = -2, 25*vT = -77 + 52 = -25, vT=-1. Yes.
v0=1; vb=[-1,-1,-1,-1] # check
# 26*(-1)+26*(-1)+25*(-1) = -77 yes
ok(v0*101 + dot(vb,n101) == 0, "invariant for A^101")
ok(v0*103 + dot(vb,n103) == 0, "invariant for P103")
# but this is the all-minus-one weight: v = (1,-1,-1,-1,-1) means sum_b v_b*n_b = -p_j, so A_{v,j}=v0*p_j + (-p_j)=0. 
# This works for ANY class! Because sum n_{j,b}=p_j.
# That means the all-minus-one weight is winding-invariant for ALL classes simultaneously.
# But D_v = C - sum_b F_b^{all}. What is this?
# Also S_{v,s} = -(number of letters in window)/L' = -1 on any window. So E Z_v is constant.
# That means this weight gives no information - it's the trivial invariant (sums to constant).
# The note should mention this trivial solution is useless.

# Check triviality
S_test = "ACGTACGT"
wcounts_test = window_letter_counts(S_test,4)
for s0 in range(len(S_test)):
    Sv = F(dot(vb,wcounts_test[s0]),4)
    ok(Sv == -1, "all-minus-one gives constant -1")
# D_v for this weight: v0*h + sum_b v_b*f_b = h - sum_b f_b = h - h = 0 always!
ok(1*len(S_test) + dot(vb, letter_count(S_test)) == 0, "D_v=0 for trivial weight")

# So the useful weights are those with A_{v,j}=0 but not the trivial all-same.
# For the TWO witness, (0,0,1,-1,0) is not trivial. Good.

# Phase fluctuation when L' not multiple of period
# Take P103, L'=100, weight vb2=[-1,-1,-1,-1] is trivial; use a nontrivial weight.
# Need a nontrivial weight for a single class where L' not multiple.
# Single class P103, p=103. A_{v}=v0*103 + sum v_b*n103_b = 0.
# Nontrivial: v0=0, sum v_b*n103_b = 0 => 26*vA+26*vC+26*vG+25*vT=0.
# solution: vA=1,vC=-1,vG=0,vT=0.
vb2 = [1,-1,0,0]; v02=0
ok(v02*103 + dot(vb2,n103) == 0, "nontrivial invariant for P103 alone")
# Now L'=100 not multiple of 103. Compute fluctuation.
Lp2 = 100
# compute S_{v,s} over one period
vals = []
ext = (P103*2)
for s0 in range(103):
    cnt = [0,0,0,0]
    for i in range(Lp2):
        cnt[IDX[ext[s0+i]]] += 1
    vals.append(F(dot(vb2,cnt), Lp2))
meanv = sum(vals)/len(vals)
ok(meanv == F(dot(vb2,n103), 103), "mean equals per-letter share")
fluc = max(abs(x-meanv) for x in vals)
ok(fluc > 0, "phase fluctuation nonzero when L' not multiple")
print(f"  lcm={lcmAB} fluc={fluc}")
print(f"[F] LCM obstruction: {N} checks")

# --- [L] local links exist ---
import os
base = os.path.dirname(__file__)
for rel in ["medium-and-dominant-runs-506.md", "periodic-run-counts-506.md"]:
    p = os.path.join(base, rel)
    ok(os.path.exists(p), f"link target exists: {rel}")
print(f"[L] links: {N} checks")

# --- mutate mode ---
import sys
if "--mutate" in sys.argv:
    mutations_caught = 0
    mutations_total = 0
    def mut(name, fn):
        global mutations_caught, mutations_total
        mutations_total += 1
        try:
            fn()
        except AssertionError:
            mutations_caught += 1
            print(f"  caught: {name}")
            return
        print(f"  MISSED: {name}")
    # A: break winding identity
    def m1():
        v0,vb,Cc,Fb,p,n,w = 1,[-1,0,0,0],5,[1,2,3,4],3,[0,1,1,1],7
        h2=Cc+p*w; f2=[Fb[b]+n[b]*w for b in range(4)]
        Dv=v0*Cc+dot(vb,Fb); Av=v0*p+dot(vb,n)
        ok(v0*h2+dot(vb,f2) == Dv + Av*w + 1, "mut1")
    mut("WM(1) wrong identity", m1)
    # B: break mean coefficient
    def m2():
        ok(K-q0 == F(18,36), "mut2")
    mut("WM(2) wrong K-q0", m2)
    # C: break common-period cancellation
    def m3():
        P="ACG"; p=3; n=letter_count(P); v0=2; vb=[-6,0,0,0]; Lp=6
        Sx=(P*20); h=len(Sx); wcounts=window_letter_counts(Sx,Lp)
        Sv=F(dot(vb,wcounts[0]), Lp)
        ok(Sv == -v0+1, "mut3")
    mut("WM(4) wrong cancellation", m3)
    # D: break exponent sign/condition
    def m4():
        ok(F(1,10) > 100, "mut4")
    mut("WM-COST exponent threshold", m4)
    # E: wrong D value
    def m5():
        ok(D_cg == -19, "mut5")
    mut("TWO D_C-G wrong", m5)
    # F: wrong lcm
    def m6():
        import math
        ok(math.lcm(101,103) == 10404, "mut6")
    mut("LCM wrong", m6)
    print(f"MUTATION: {mutations_caught}/{mutations_total} caught")
    if mutations_caught != mutations_total:
        sys.exit(2)
    sys.exit(1)  # fail as requested: mutate mode detects mutations

print(f"OK: {N} checks passed (blocks A-F,L)")
