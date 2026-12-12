#!/usr/bin/env python3
"""Exact verifier for docs/research/full-read-bl-guard5-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
"""
from collections import Counter
from fractions import Fraction as Fr


def ok(msg):
    print(f"[ok] {msg}")


# ---------------- [A] channel constants ----------------
# K diag 19/20 off 1/60; M=K^-1 diag 59/56 off -1/56; alpha=59/56.
assert Fr(59, 56) ** 9 < Fr(17, 10)          # |Z_x| bound and |T_w| bound
assert Fr(3307, 3136) ** 9 < Fr(17, 10)      # E[Z^2 | clean=w]
assert Fr(3307, 3136) ** 9 >= 1 + Fr(1539, 3136)
# mismatch factor: at least one mismatch gives <= (59/3136)*(3307/3136)^8 <= 3/50
assert Fr(59, 3136) * Fr(3307, 3136) ** 8 <= Fr(3, 50)
assert Fr(3307, 3136) ** 2 == Fr(10936249, 9834496)
# e > 1+1+1/2+1/6 = 8/3 > 2, hence exp(-t) <= 2^{-t}
assert Fr(8, 3) > 2
# centred bound B=3: |T-mu| <= 27/10 < 3 for T in [-1,17/10], mu in [0,1]
assert Fr(27, 10) < 3 and Fr(27, 10) ** 2 <= 9
ok("[A] KM=I constants: (59/56)^9<17/10, (3307/3136)^9<17/10, "
   "mismatch<=3/50, e>8/3>2, centred bound 27/10<3")

# ---------------- [B] template family finite checks ----------------
QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAA'
        'CAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACAC'
        'AAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAACCCCCACACACAAAAACCA'
        'CACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAAACCAAAAACCC'
        'ACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCC'
        'AAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAA'
        'AACACCCCCCAAAAACCCCCCACCCACCACCACA')
M0 = 490
assert len(QSTR) == M0
q1, q2 = 20, 37
assert QSTR[q1] == 'A' and QSTR[q2] == 'C'
Pl = list(QSTR); Pl[q1] = 'C'; Pl[q2] = 'A'; PSTR = ''.join(Pl)
assert q1 >= 9 and q2 - q1 == 17 and M0 - q2 >= 9 and M0 - (q2 - q1) == 473
assert PSTR[:8] == QSTR[:8]  # common length-8 prefix: boundary windows next-block-free

def occ_list(word, pat):
    return [i for i in range(len(word) - len(pat) + 1) if word[i:i + len(pat)] == pat]

Kmark = QSTR[54:78]
assert occ_list(QSTR + QSTR, Kmark) == [54, 54 + M0]
assert occ_list(QSTR + PSTR + QSTR, Kmark) == [54, 54 + M0, 54 + 2 * M0]
ok("[B] template: sites 20(A->C),37(C->A), spacing>=17/>=9; "
   "marker Q[54:78] occurs in QQ,QPQ exactly at aligned starts")

def block9(block, nxt):
    WW = block + nxt
    return Counter(WW[i:i + 9] for i in range(M0))

fq9, fp9 = block9(QSTR, QSTR), block9(PSTR, QSTR)
delta9 = {w: fp9.get(w, 0) - fq9.get(w, 0) for w in set(fq9) | set(fp9)}
delta9 = {w: v for w, v in delta9.items() if v != 0}
assert len(delta9) == 36 and all(abs(v) == 1 for v in delta9.values())
assert min(fq9[w] for w in delta9) == 2 and max(fq9[w] for w in delta9) == 5
wstar = 'AACCCCCAC'
assert fq9[wstar] == 2 and delta9[wstar] == 1
ok("[B] per-block 9-mer data: 36 differing patterns, |delta|=1, q in [2,5]; "
   "w*=AACCCCCAC has (q,delta)=(2,+1)")

def occ_offsets(block, nxt, pat):
    WW = block + nxt
    return [i for i in range(M0) if WW[i:i + 9] == pat]

OQ = occ_offsets(QSTR, QSTR, wstar)
OP = occ_offsets(PSTR, QSTR, wstar)
assert OQ == [122, 208] and OP == [18, 122, 208], (OQ, OP)
ok("[B] w* occurrence offsets per block: O^Q=[122,208], O^P=[18,122,208] (exact)")

# lag cancellation (context only: the family lies in R)
def site_dv(q, t, v):
    out = {}
    for s in range(1, 9):
        Ls, Rs = QSTR[q - s], QSTR[q + s]
        for key, sign in [((Ls, v), 1), ((v, Rs), 1), ((Ls, t), -1), ((t, Rs), -1)]:
            out[(s,) + key] = out.get((s,) + key, 0) + sign
    return out

dv1, dv2 = site_dv(q1, 'A', 'C'), site_dv(q2, 'C', 'A')
for s in range(1, 9):
    assert QSTR[q1 - s] != QSTR[q1 + s]
    assert QSTR[q2 - s] == QSTR[q1 + s] and QSTR[q2 + s] == QSTR[q1 - s]
    for aa in 'AC':
        for bb in 'AC':
            assert dv1.get((s, aa, bb), 0) + dv2.get((s, aa, bb), 0) == 0
ok("[B] lag variations cancel for s=1..8 (Delta=0 on the family; exact)")

# occurrence-start lists for S_a, g_a (w* only), ranges of N_w and N_c0.
def occ_starts_S(a):
    starts = []
    for b in range(a):
        starts += [490 * b + o for o in OQ]
    starts += [490 * a + o for o in OP]
    return starts

def occ_starts_g(a):
    starts = []
    for b in range(a - 1):
        starts += [490 * b + o for o in OQ]
    starts += [490 * (a - 1) + o for o in OP]
    return starts

def arc_counts(starts, h, L):
    """N(r)=#occ starts in [r, r+L-9] cyclic; Nc0(r)=# with s=r mod 9 there.
    Returns (range_N, range_Nc0).  Evidence for small a; proof in note."""
    M = L - 8
    occ = set(starts)
    Ns, Ncs = [], []
    for r in range(h):
        n = sum(1 for t in range(M) if (r + t) % h in occ)
        # positions x=0,9,... only: s=r+x, x<M
        nc = sum(1 for x in range(0, M, 9) if (r + x) % h in occ)
        Ns.append(n); Ncs.append(nc)
    return max(Ns) - min(Ns), max(Ncs) - min(Ncs)

for a in (2, 3, 4):
    rN, rNc = arc_counts(occ_starts_S(a), (a + 1) * 490, a * 490)
    assert rN <= 7 and rNc <= 12, (a, rN, rNc)
    print(f"    NUMERIC-INT a={a} truth=S_a: range N_w*={rN} (<=7), range Nc0={rNc} (<=12)")
ok("[B] a=2,3,4: ranges of N_w* (<=7) and N_c0 (<=12) under S_a (exact, evidence)")

for a in (2, 3):
    rN, rNc = arc_counts(occ_starts_g(a), a * 490, a * 490)
    print(f"    NUMERIC-INT a={a} truth=g_a: range N_w*={rN}, range Nc0={rNc}")
ok("[B] a=2,3: ranges under g_a computed (exact, evidence)")

# distinct (L-1)-mers for a=2 (evidence for the marker membership proof)
for a in (2,):
    SS = QSTR * a + PSTR
    L = a * M0; h = len(SS); WW = SS + SS[:L - 2]
    mers = {WW[r:r + L - 1] for r in range(h)}
    assert len(mers) == h
ok("[B] a=2: all h cyclic (L-1)-mers of S_a distinct (exact, evidence)")

# Tot_phi range for a=2..60 from the offset formula (evidence; proof in note)
for a in range(2, 61):
    starts = occ_starts_S(a)
    tot = [0] * 9
    for s in starts:
        tot[s % 9] += 1
    assert max(tot) - min(tot) <= 5, (a, tot)
ok("[B] a=2..60: Tot_phi(S_a) range <=5 for every phi (exact, evidence)")

# ---------------- [C] empirical-Bernstein peeling constants ----------------
# Threshold: sqrt(20*Vhat*Lw/n) + 20*Lw/n, B=3, per-pattern Lw.
# Bernstein: |dev| <= sqrt(2 sig2 Lw/n) + Lw/n  (B/3=1), failure <= 2 exp(-Lw).
# Layer squares: Var(Y)<=9 sig2, range<=9, deviation sig2/2 -> exponent n sig2/84:
#   denom 2*9 + (2/3)*9*(1/2) = 21 (in units of sig2); numerator (1/2)^2=1/4;  (1/4)/21=1/84
assert Fr(2 * 9, 1) + Fr(2, 3) * 9 * Fr(1, 2) == 21
assert Fr(1, 4) / 21 == Fr(1, 84)
# large regime n*sig2 >= 84 Lw:
#   dev <= sig2*(sqrt(2/84)+1/84) <= sig2*(1/6+1/84) since 42>=36
assert 6 * 6 <= 42
assert Fr(1, 6) + Fr(1, 84) == Fr(5, 28)
# dev^2 <= (25/784) sig2^2 <= (25*9/784) sig2 since sig2<=9; Vhat>=sig2/2-dev^2
assert Fr(25 * 9, 784) == Fr(225, 784)
assert Fr(1, 2) - Fr(225, 784) == Fr(167, 784) >= Fr(1, 5)
# threshold >= sqrt(20*(sig2/5)*Lw/n)=2*sqrt(sig2*Lw/n);
# dev <= (sqrt2 + 1/sqrt84)*sqrt(sig2*Lw/n) <= (71/50+1/9)*... < 2*...
assert Fr(71, 50) ** 2 >= 2           # sqrt(2) <= 71/50
assert 9 * 9 <= 84                     # 1/sqrt(84) <= 1/9
assert Fr(71, 50) + Fr(1, 9) == Fr(689, 450) < 2
# small regime n*sig2 < 84 Lw: dev < (sqrt168+1)*Lw/n <= 14 Lw/n < 20 Lw/n (floor)
assert 13 * 13 >= 168                  # sqrt(168) <= 13
assert 13 + 1 <= 20
ok("[C] EB peeling: exponent n*sig2/84; Vhat>=sig2/5 in large regime; "
   "dev coeff 689/450<2; small-regime dev<=14*Lw/n<20*Lw/n floor (exact)")

# completeness allocation: per w failure <=3 exp(-Lw) <= 3*2^{-Lw},
# Lw=u+8+Bw, 2^{-Bw}<=Fw/2, sum_Fw=1 -> <=3*2^{-(u+9)} <= 2^{-(u+5)}
assert 3 * 2 <= 2 ** 4                 # 3*2^{-(u+9)} <= 2^{-(u+5)}
ok("[C] completeness allocation: sum_w 3*2^{-Lw} <= 2^{-(u+5)} per STU component (exact)")

# ---------------- [D] studentized soundness constants ----------------
# MI*: (ST1) n>=10000 sig2 Lw/gap^2, (ST2) n>=1000 Lw/gap.
# Vallow = n*gap^2/(1280 Lw); sqrt term: 20*Vallow*Lw/n = gap^2/64 = (gap/8)^2.
assert Fr(20, 1280) == Fr(1, 64)
# sig2 <= n gap^2/(10000 Lw) = (1280/10000) Vallow <= Vallow/7
assert Fr(1280, 10000) <= Fr(1, 7)
# A1 event exponent: n gap^2/(8 sig2+4 gap) >= Lw/(8/10000+4/1000) >= 200 Lw
assert Fr(1, 1) / (Fr(8, 10000) + Fr(4, 1000)) >= 200
# A2 event: deviation >= Vallow - sig2 >= 6 Vallow/7; Var(Y)<=9 sig2<=9Vallow/7;
# range term (2/3)*9*(6/7)Vallow; exponent coeff per n*Vallow:
coeff = (Fr(6, 7) ** 2) / (2 * Fr(9, 7) + Fr(2, 3) * 9 * Fr(6, 7))
assert coeff == Fr(2, 21), coeff
# n*Vallow = (n gap)^2/(1280 Lw) >= 1000^2 Lw/1280 (ST2); exponent >= coeff*that
assert coeff * Fr(1000 ** 2, 1280) >= 70
# floor: 20 Lw/n <= 20 gap/1000 = gap/50 <= gap/8
assert Fr(20, 1000) <= Fr(1, 8)
# failure allocation: Lw>=u+9 (Bw>=1); 2exp(-200Lw)<=2^{-(u+2)} and
# exp(-70Lw)<=2^{-(u+2)}: linear forms 200Lw-1-(u+2), 70Lw-(u+2) at Lw=u+9
# are 199u+1797 and 69u+628, both >0 for u>=3 (coeffs positive).
assert 199 * 3 + 1797 > 0 and 69 * 3 + 628 > 0
ok("[D] STU soundness: A1 exponent>=200*Lw, A2 exponent>=70*Lw, "
   "threshold<=gap/8+gap/50<gap/2 on A1+A2 (exact)")

# ---------------- [E] MI* from the certified scale ----------------
# n >= C03 * L^3 u/52500 with C03=2^48 (X5(2), B>=h>L; note text).
C03 = 2 ** 48
# (iv') sig2<=51/L, Bw<=10 -> Lw<=u+18; gap>=1/(Lh)>=1/(2L^2) (h<2L).
# ST1 RHS <= 10000*(51/L)*(u+18)*4L^4 = 2040000*(u+18)*L^3.
# Suffices: C03/52500 >= 2040000*(u+18)/u for u>=3; (u+18)/u<=7 (decreasing).
assert C03 >= 52500 * 2040000 * 7
# (v') sig2<=20/L: RHS <= 10000*20*4*(u+18)L^3 = 800000*(u+18)L^3.
assert C03 >= 52500 * 800000 * 7
# ST2: RHS <= 1000*(u+18)*2L^2; suffices C03*L*u/52500 >= 2000*(u+18),
# i.e. C03*L/52500 >= 2000*7, using L>=11857 (STU active range).
assert C03 * 11857 >= 52500 * 2000 * 7
ok("[E] MI* sufficient at n>=2^48 N*: sig2<=51/L (resp. 20/L), Bw<=10, "
   "gap>=1/(2L^2) imply ST1+ST2 (exact integer checks)")

# ---------------- [F] family w* arithmetic ----------------
# F_{w*}(g_a)=(2a+1)/(490a); 2/F = 980a/(2a+1) in (256,512] for a>=2 -> B=9.
# 980a-256(2a+1)=468a-256>=468-256>0 for a>=1 (coeff 468>0);
# 512(2a+1)-980a=44a+512>0.
assert 468 - 256 > 0 and 44 + 512 > 0
# gap identity: expand polynomials with integer coefficient lists (a^2,a,1):
# a(2a+3)=2a^2+3a ; (a+1)(2a+1)=2a^2+3a+1 ; difference = -1.
def polymul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, cp in enumerate(p):
        for j, cq in enumerate(q):
            out[i + j] += cp * cq
    return out
# coefficients in increasing powers
lhs = polymul([0, 1], [3, 2])       # a*(2a+3)
rhs = polymul([1, 1], [1, 2])       # (a+1)*(2a+1)
diff = [lhs[i] - rhs[i] for i in range(3)]
assert diff == [-1, 0, 0], diff
# f_{w*}(S_a)=(2a+3)/(490(a+1)) <= 1/210 for a>=2: (2a+3)/(a+1)<=7/3 iff 6a+9<=7a+7 iff a>=2
assert 6 * 2 + 9 <= 7 * 2 + 7
# F>=1/512 (B<=10): (2a+1)/(490a)>=1/512 iff 512(2a+1)>=490a, true all a>=1
assert 512 * 3 >= 490 * 1 and (512 * 2 - 490) > 0
# cond full: 459/(10M) <= 50/L iff 459L <= 500(L-8) iff 4000<=41L, true L>=98
assert 41 * 98 >= 4000
# colour0 cond (family): ((17/10)(1/210)+3/50)/m0 <= 1/L.
# numerator = 17/2100+126/2100=143/2100; /m0 <= 9*143/(2100(L-8)) <= 1/L
# iff 1287L <= 2100(L-8) iff 16800<=813L, true L>=21.
assert Fr(17, 2100) + Fr(126, 2100) == Fr(143, 2100)
assert 813 * 21 >= 16800
# colour0 mean: 36/m0^2 <= 4/L iff 2916L <= 4(L-8)^2.
# polynomial 4(L-8)^2-2916L = 4L^2-2980L+256; at L=980 positive, vertex at 2980/8<980.
assert 4 * 980 * 980 - 2980 * 980 + 256 > 0
assert 2980 < 8 * 980
# full mean: (49/4)/M^2 <= 1/L iff 49L <= 4(L-8)^2
# iff 4L^2-113L+256 >= 0; at L=980 positive, vertex 113/8 < 980.
assert 4 * 980 * 980 - 113 * 980 + 256 > 0
assert 113 < 8 * 980
# arc of 498 starts meets <=3 blocks of length 490: 4 blocks need >=3*490+... >=982>498
assert 2 * 490 + 2 > 498
# m0 >= (L-8)/9 used above: m0=ceil((L-8)/9) by definition; (L-8) in [0,L-8) step 9.
ok("[F] w*: B=9 all a>=2, gap=1/(490a(a+1)), f<=1/210, F>=1/512, "
   "cond/mean variance bounds at L>=980 (exact)")

# ---------------- [G] gates, shifts, runtime, E* boundary ----------------
# Psi2 gate at exponent u' is <= 3*10^7 L(u'+ln L) (guard4 Remark: ceil(log2L)+1<=2lnL+2).
# Psi3 gate (u+1): <=3*10^7 L(u+1+lnL) <= 4*10^7 L(u+lnL) since 3(u+1)<=4u for u>=3
# (lnL>=0 dropped). Hence C_G^(3)=4*10^7.
assert 3 * (3 + 1) <= 4 * 3
# C0 shifts: 2^48 >= 25*2^40 (Psi2(u+1) via X2'(c) shift-1 factor<=5, times 5*2^40)
assert 2 ** 48 >= 25 * 2 ** 40
# general-delta: C=2^54 absorbs shift-2 factor 25 over 2^48, and gate:
assert 25 * 2 ** 48 <= 2 ** 54
assert 2 ** 54 >= 8 * 10 ** 15   # >= 2*10^8 * C_G^(3) with C_G=4*10^7, times 10^-8 from X5
# runtime: 4^9 <= 23*11857 (STU active only for L>=11857)
assert 4 ** 9 == 262144 and 4 ** 9 <= 23 * 11857
# E* boundary recheck (guard4 Cor 6.4): 24500^2 vs 225^2*L
assert 225 ** 2 * 11856 <= 24500 ** 2 < 225 ** 2 * 11857
# number of overlapping pairs factor: 17 * 27/10 = 459/10
assert 17 * Fr(27, 10) == Fr(459, 10)
# R3 per-mode triangle factor for integer N (diag 59, off -1): 59+3*1=62;
# direct window-sum bound gives 59^18<2^107, crude 62^18<2^108 (Lemma 2.2).
assert 59 + 3 * 1 == 62
assert 59 ** 18 < 2 ** 107
assert 62 ** 18 < 2 ** 108
ok("[G] gates/shifts: C_G=4*10^7, C0=2^48, general-delta C=2^54, "
   "4^9<=23*11857, E* boundary 11856/11857 (exact)")

# ---------------- [H] spliced colour-0 enumeration (Section 6.2 repair) ----------------
# Re-check of the repaired spliced-interval enumeration in the true-scale note
# (origin/research/506-s49-tsfix-20261212, 66969d62, its Section 5.2 / verifier
# [G]), adapted to the occ_starts_S/g lists above. T(r) counts step-9 w*
# occurrences in the unwrapped interval [r, r+H); N_c0(r) counts those in
# [r, r+L-8); E(r)=T(r)-N_c0(r) is the excluded tail. The shipped canonical
# identity N_c0 = total_{r mod 9} - E is FALSE (wrapped starts shift residue
# by H mod 9): exact counterexample below.
def splice_counts_h(starts, H, Lreads):
    Mloc = Lreads - 8
    tvals, nvals = [], []
    for rloc in range(H):
        phi = rloc % 9
        cT = cN = 0
        for s0 in starts:
            rep = s0 if s0 >= rloc else s0 + H
            if rep % 9 == phi:
                cT += 1
                if rep - rloc < Mloc:
                    cN += 1
        tvals.append(cT)
        nvals.append(cN)
    return tvals, nvals

# exact counterexample to the canonical identity: S_2, r=125 (phi=8)
starts2 = occ_starts_S(2)
t2, n2 = splice_counts_h(starts2, 3 * M0, 2 * M0)
tot8 = sum(1 for s0 in starts2 if s0 % 9 == 8)
assert 125 % 9 == 8 and n2[125] == 1 and tot8 == 1 and t2[125] == 2
assert t2[125] - n2[125] == 1 and tot8 - (t2[125] - n2[125]) == 0 != n2[125]
print("    COUNTEREXAMPLE (exact, spliced identity): S_2 r=125: Nc0=1, "
      "canonical total_8=1, spliced T=2, E=1; canonical-E=0 != 1")
ok("[H] exact counterexample to canonical Tot-E identity (S_2,r=125) (exact)")

# brute spliced ranges for a=2..12, both truths (evidence; all-a proof below)
splice_brute_h = {}
for a_ in range(2, 13):
    for starts_, H_, tag_ in ((occ_starts_S(a_), (a_ + 1) * M0, 'S'),
                              (occ_starts_g(a_), a_ * M0, 'g')):
        tv, nv = splice_counts_h(starts_, H_, a_ * M0)
        splice_brute_h[(a_, tag_)] = (tv, nv)
        ev = [t_ - n_ for t_, n_ in zip(tv, nv)]
        assert max(nv) - min(nv) <= (11 if tag_ == 'S' else 4), (a_, tag_)
        assert max(tv) - min(tv) <= 3, (a_, tag_)
        assert min(ev) >= 0 and max(ev) <= (7 if tag_ == 'S' else 1), (a_, tag_)
ok("[H] a=2..12 brute: Nc0 ranges <=11(S)/<=4(g), spliced-T ranges <=3, "
   "E_S<=7, E_g<=1 (exact, evidence)")

# segment residue-count formula: N consecutive b's from s0, b==t (mod 9)
def seg_count_h(N_, s0mod_, tmod_):
    return N_ // 9 + (1 if ((tmod_ - s0mod_) % 9) < (N_ % 9) else 0)
for N_ in range(0, 41):
    for s0mod_ in range(9):
        for tmod_ in range(9):
            _start = 999 + s0mod_
            _brute = sum(1 for b_ in range(_start, _start + N_) if b_ % 9 == tmod_)
            assert _brute == seg_count_h(N_, s0mod_, tmod_)
ok("[H] interval residue-count formula (brute-validated N<=40, exact)")

def inv4_h(x_):
    return (7 * x_) % 9   # 4*7=28==1 (mod 9)

def extra1_h(Nmod_, s0mod_, tmod_):
    return 1 if ((tmod_ - s0mod_) % 9) < Nmod_ else 0

def region_flags_h(offs_, R_):
    return [o_ >= R_ for o_ in offs_]

def splice_fluct_S_h(alpha_, beta_, rho_, flagsQ_, flagsP_, caseP_):
    # T(r)-2a/9 for S_a; alpha=a mod9, beta=B mod9 (r=490B+R), rho=R mod9
    rmod_ = (4 * beta_ + rho_) % 9 if not caseP_ else (4 * alpha_ + rho_) % 9
    hmod_ = (4 * ((alpha_ + 1) % 9)) % 9
    if not caseP_:
        beta_up_ = (alpha_ - 1 - beta_) % 9
        fluct_ = Fr(-2 * (beta_ + beta_up_), 9) - Fr(2, 9)
        for o_ in OP:
            if (4 * alpha_ + o_) % 9 == rmod_:
                fluct_ += 1
        for idx_, o_ in enumerate(OQ):
            fluct_ += extra1_h(beta_, 0, inv4_h((rmod_ - o_ - hmod_) % 9))
            fluct_ += extra1_h(beta_up_, (beta_ + 1) % 9, inv4_h((rmod_ - o_) % 9))
            if flagsQ_[idx_]:
                if (4 * beta_ + o_) % 9 == rmod_:
                    fluct_ += 1
            else:
                if (4 * beta_ + o_ + hmod_) % 9 == rmod_:
                    fluct_ += 1
        return fluct_
    fluct_ = Fr(-2 * alpha_, 9)
    for o_ in OQ:
        fluct_ += extra1_h(alpha_, 0, inv4_h((rmod_ - o_ - hmod_) % 9))
    for idx_, o_ in enumerate(OP):
        if flagsP_[idx_]:
            if (4 * alpha_ + o_) % 9 == rmod_:
                fluct_ += 1
        else:
            if (4 * alpha_ + o_ + hmod_) % 9 == rmod_:
                fluct_ += 1
    return fluct_

def splice_fluct_G_h(alpha_, beta_, rho_, flagsQ_, flagsP_, caseP_):
    # T(r)-2(a-1)/9 for g_a
    hmod_ = (4 * alpha_) % 9
    am1_ = (alpha_ - 1) % 9
    if not caseP_:
        rmod_ = (4 * beta_ + rho_) % 9
        beta_up_ = (alpha_ - 2 - beta_) % 9
        fluct_ = Fr(-2 * (beta_ + beta_up_), 9) - Fr(2, 9)
        for o_ in OP:
            if (4 * am1_ + o_) % 9 == rmod_:
                fluct_ += 1
        for idx_, o_ in enumerate(OQ):
            fluct_ += extra1_h(beta_, 0, inv4_h((rmod_ - o_ - hmod_) % 9))
            fluct_ += extra1_h(beta_up_, (beta_ + 1) % 9, inv4_h((rmod_ - o_) % 9))
            if flagsQ_[idx_]:
                if (4 * beta_ + o_) % 9 == rmod_:
                    fluct_ += 1
            else:
                if (4 * beta_ + o_ + hmod_) % 9 == rmod_:
                    fluct_ += 1
        return fluct_
    rmod_ = (4 * am1_ + rho_) % 9
    fluct_ = Fr(-2 * am1_, 9)
    for o_ in OQ:
        fluct_ += extra1_h(am1_, 0, inv4_h((rmod_ - o_ - hmod_) % 9))
    for idx_, o_ in enumerate(OP):
        if flagsP_[idx_]:
            if (4 * am1_ + o_) % 9 == rmod_:
                fluct_ += 1
        else:
            if (4 * am1_ + o_ + hmod_) % 9 == rmod_:
                fluct_ += 1
    return fluct_

def flag_options_h(offs_):
    bounds_, lo_ = [], 0
    for p_ in sorted(set(offs_)):
        bounds_.append((lo_, p_))
        lo_ = p_ + 1
    bounds_.append((lo_, 489))
    return [[o_ >= lo2_ for o_ in offs_] for (lo2_, _hi_) in bounds_]

fq_opts, fp_opts = flag_options_h(OQ), flag_options_h(OP)
for alpha_ in range(9):
    valsS_, valsG_ = [], []
    for beta_ in range(9):
        for rho_ in range(9):
            for fq_ in fq_opts:
                for fp_ in fp_opts:
                    valsS_.append(splice_fluct_S_h(alpha_, beta_, rho_, fq_, fp_, False))
                    valsG_.append(splice_fluct_G_h(alpha_, beta_, rho_, fq_, fp_, False))
            for fp_ in fp_opts:
                valsS_.append(splice_fluct_S_h(alpha_, beta_, rho_, fq_opts[0], fp_, True))
                valsG_.append(splice_fluct_G_h(alpha_, beta_, rho_, fq_opts[0], fp_, True))
    assert max(valsS_) - min(valsS_) <= 3, (alpha_, max(valsS_) - min(valsS_))
    assert max(valsG_) - min(valsG_) <= 3, (alpha_, max(valsG_) - min(valsG_))
ok("[H] spliced-T range <=3 for both truths, all a (residue enumeration "
   "superset, exact)")

# validate fluctuation formulas against brute T(r), a=2..12, all r
for a_ in range(2, 13):
    for tag_ in ('S', 'g'):
        tv, _nv = splice_brute_h[(a_, tag_)]
        H_ = (a_ + 1) * M0 if tag_ == 'S' else a_ * M0
        for r_ in range(H_):
            B_, R_ = divmod(r_, M0)
            fq_ = region_flags_h(OQ, R_)
            fp_ = region_flags_h(OP, R_)
            if tag_ == 'S':
                _fl = splice_fluct_S_h(a_ % 9, B_ % 9, R_ % 9, fq_, fp_, B_ == a_)
                assert Fr(tv[r_]) - Fr(2 * a_, 9) == _fl, (a_, tag_, r_)
            else:
                _fl = splice_fluct_G_h(a_ % 9, B_ % 9, R_ % 9, fq_, fp_, B_ == a_ - 1)
                assert Fr(tv[r_]) - Fr(2 * (a_ - 1), 9) == _fl, (a_, tag_, r_)
ok("[H] spliced-T fluctuation formulas match brute T(r) for a=2..12, "
   "all r (exact)")

# spliced bound used in Section 6.2 (S_a): T range <=3 (enumeration above),
# E range <=8 (E in [0,7] by the 498-start tail meeting <=3 blocks, <=1 P);
# hence N_c0 range <=11 <=12 for every a.
assert 3 + 8 == 11 and 11 <= 12
ok("[H] spliced bound: Nc0 range <=11<=12 under S_a, all a (exact)")

print("OK: all guard5 checks passed")
