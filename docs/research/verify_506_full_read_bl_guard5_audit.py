#!/usr/bin/env python3
"""Independent exact audit verifier for the guard5 note
docs/research/full-read-bl-guard5-506.md at commit 40c18991c8ca
(branch research/506-s49-lin9guard-20261212).

Recomputed from scratch (the Q template string is the finite input
itself).  Standard library and fractions.Fraction only; exact
integer/Fraction arithmetic; no randomness; no floating point.
The coefficient identities below are the whole parametric content
after the monotonicity steps recorded in the audit note, Section 2.
"""
from collections import Counter
from fractions import Fraction as Fr


def ok(msg):
    print(f"[ok] {msg}")


def ceil_log2_ratio(fr):
    """Smallest B >= 0 with 2^B >= fr (fr a positive Fraction)."""
    b = 0
    p = Fr(1)
    while p < fr:
        p *= 2
        b += 1
    return b


def B_of_F(F):
    """B_w = ceil(log2(2/F_w)) for a positive Fraction F_w."""
    return ceil_log2_ratio(Fr(2) / F)


# ---------------- [A] channel inverse, coordinate factors, Z range ----------------
# Alphabet 0..3.  K diag 19/20 off 1/60; M=K^-1 diag 59/56 off -1/56.
K = [[Fr(19, 20) if a == y else Fr(1, 60) for y in range(4)] for a in range(4)]
Mm = [[Fr(59, 56) if a == y else Fr(-1, 56) for y in range(4)] for a in range(4)]
for a in range(4):
    for b in range(4):
        assert sum(K[a][y] * Mm[y][b] for y in range(4)) == (1 if a == b else 0)
# e(w_j,alpha) = E[M(w_j,Y)^2 | clean alpha]: exact values, split equal/unequal.
e_equal, e_unequal = set(), set()
for alpha in range(4):
    for wj in range(4):
        e = sum(K[alpha][y] * Mm[wj][y] ** 2 for y in range(4))
        (e_equal if wj == alpha else e_unequal).add(e)
assert e_equal == {Fr(3307, 3136)}, e_equal
assert e_unequal == {Fr(59, 3136)}, e_unequal
mx = Fr(3307, 3136)
assert mx ** 9 < Fr(17, 10)                       # E[Z^2|W] bound
assert Fr(59, 3136) * mx ** 8 <= Fr(3, 50)        # >=1 mismatch
# Z_x values: d factors -1/56 (mismatch), 9-d factors 59/56.
zvals = [Fr(-1, 56) ** d * Fr(59, 56) ** (9 - d) for d in range(10)]
assert min(zvals) >= -1 and max(zvals) <= Fr(17, 10)
assert max(zvals) - min(zvals) <= Fr(27, 10) < 3  # |T-mu|<=27/10, mu in [0,1]
assert Fr(59, 56) ** 9 < Fr(17, 10)
# e >= 1+1+1/2 = 5/2 > 2 (partial sum of exp series; tail positive).
assert Fr(5, 2) > 2
ok("[A] audit: KM=I; e-equal=3307/3136, e-unequal=59/3136; "
   "mx^9<17/10, mismatch-prod<=3/50; Z-range in [-1,17/10], width<=27/10<3")

# ---------------- [B] Lemma EB peeling constants ----------------
# E2 exponent: (1/2)^2 / (2*9 + (2/3)*9*(1/2)) = 1/84 (units of sig2).
assert Fr(1, 4) / (18 + Fr(2, 3) * 9 * Fr(1, 2)) == Fr(1, 84)
# Small regime: sqrt(168)<=13 (13^2=169), 13+1=14<=20 (floor coeff).
assert 13 * 13 > 168 and 13 + 1 <= 20
# Large regime chain, each step an exact square comparison / Fraction identity.
assert 6 * 6 <= 42                                # 1/sqrt(42) <= 1/6
assert Fr(1, 6) + Fr(1, 84) == Fr(5, 28)          # dev <= (5/28) sig2
assert Fr(5, 28) ** 2 * 9 == Fr(225, 784)         # dev^2 <= (225/784) sig2, sig2<=9
assert Fr(1, 2) - Fr(225, 784) == Fr(167, 784) >= Fr(1, 5)
assert Fr(71, 50) ** 2 >= 2                       # sqrt(2) <= 71/50
assert 9 * 9 <= 84                                # 1/sqrt(84) <= 1/9
assert Fr(71, 50) + Fr(1, 9) == Fr(689, 450) < 2  # dev coeff < 2
# Completeness allocation (u cancels): 3*2^{-(u+9)} <= 2^{-(u+5)};
# total 2^{-(u+1)} + 2*2^{-(u+5)} <= 2^{-u}  <=>  1/2 + 1/16 <= 1.
assert Fr(3, 2 ** 9) <= Fr(1, 2 ** 5)
assert Fr(1, 2) + 2 * Fr(1, 32) <= 1
# B_w facts on the whole rational grid F=c/L, 18<=L<=72 (parametric:
# B is the least integer with 2^B>=2/F).
for L in range(18, 73):
    for c in range(1, L + 1):
        F = Fr(c, L)
        Bw = B_of_F(F)
        assert Bw >= 1 and Fr(1, 2 ** Bw) <= F / 2
# Exact sqrt-compare equivalence on a rational grid (A=r^2, r>=0):
# D <= r+Bf  <=>  D<=Bf or (D-Bf)^2<=A.
for r in (Fr(0), Fr(1, 3), Fr(2), Fr(7, 5)):
    for Bf in (Fr(0), Fr(1, 2), Fr(3)):
        for D in (Fr(0), Fr(1, 4), Fr(1), Fr(5, 2), Fr(4)):
            assert (D <= r + Bf) == (D <= Bf or (D - Bf) ** 2 <= r * r)
# Coarser gate: 3(u+1)<=4u for u>=3 (difference u-3>=0).
assert 3 * (3 + 1) <= 4 * 3
ok("[B] audit EB: E2 exponent 1/84; small 14<=20; large dev 5/28 sig2, "
   "Vhat>=sig2/5, dev coeff 689/450<2; allocation 3*2^-(u+9)<=2^-(u+5); "
   "B_w>=1 and 2^-B_w<=F_w/2 on grid; sqrt-compare equivalence")

# ---------------- [C] Lemma 4.1 (MI*) soundness constants ----------------
assert Fr(20, 1280) == Fr(1, 64)                  # sqrt term = gap/8
assert Fr(1280, 10000) <= Fr(1, 7)                # sig2 <= Vallow/7 under ST1
assert Fr(1) / (Fr(8, 10000) + Fr(4, 1000)) >= 200          # A1: >=200 Lw
coeffA2 = Fr(6, 7) ** 2 / (2 * Fr(9, 7) + Fr(2, 3) * 9 * Fr(6, 7))
assert coeffA2 == Fr(2, 21)                       # A2 coeff per n*Vallow
assert coeffA2 * Fr(1000 ** 2, 1280) >= 70        # >=70 Lw under ST2
assert Fr(1, 8) + Fr(1, 50) < Fr(1, 2)            # threshold < gap/2
# Failure allocations with Lw>=u+9: 200Lw-1-(u+2)=199u+1797, 70Lw-(u+2)=69u+628.
assert 199 > 0 and 199 * 3 + 1797 > 0 and 69 > 0 and 69 * 3 + 628 > 0
ok("[C] audit MI*: A1 exponent>=200Lw, A2 coeff 2/21 gives >=70Lw, "
   "threshold gap/8+gap/50<gap/2, failures<=2^-(u+2) each")

# ---------------- [D] Proposition 5.3 + Lemmas 5.1/5.2 constants ----------------
C03 = 2 ** 48
assert C03 >= 52500 * 2040000 * 7                 # ST1 full (51/L)
assert C03 >= 52500 * 800000 * 7                  # ST1 colour-0 (20/L)
assert Fr(C03, 52500 * 2040000 * 7) >= 375        # margin in note Sec.0
assert C03 * 11857 >= 52500 * 2000 * 7            # ST2 at L>=11857
# (u+18)/u <= 7 for u>=3  <=>  18 <= 6u.
assert 18 <= 6 * 3
for u in range(3, 500):
    assert Fr(u + 18, u) <= 7
# F>=1/512  =>  2/F<=1024=2^10  =>  B_w<=10 (ceil-log monotonicity).
assert ceil_log2_ratio(Fr(1024)) == 10
# Lemma 5.1: 17 partners * 27/10 = 459/10; 459/(10M)<=50/L iff 4000<=41L.
assert 17 * Fr(27, 10) == Fr(459, 10)
assert 41 * 98 >= 4000
# Gap integrality -> ST1/ST2 RHS algebra factors (exact integer products):
assert 10000 * 51 * 4 == 2040000 and 10000 * 20 * 4 == 800000
assert 1000 * 2 == 2000
ok("[D] audit Prop5.3: 2^48 dominates ST1 (51/L and 20/L) and ST2 "
   "integer comparisons, margin>=375 (full); (u+18)/u<=7; 459/10 pair bound")

# ---------------- [E] family template, recomputed ----------------
QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAACAA'
        'CCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACACAAACCCC'
        'ACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAACCCCCACACACAAAAACCACACAAAACCCA'
        'CACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCA'
        'AAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAA'
        'AAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACC'
        'CACCACCACA')
M0 = 490
assert len(QSTR) == M0, len(QSTR)
q1, q2 = 20, 37
assert QSTR[q1] == 'A' and QSTR[q2] == 'C'
Pl = list(QSTR); Pl[q1] = 'C'; Pl[q2] = 'A'; PSTR = ''.join(Pl)
diffsites = [i for i in range(M0) if PSTR[i] != QSTR[i]]
assert diffsites == [20, 37]
assert PSTR[:8] == QSTR[:8]


def occ_list(word, pat):
    return [i for i in range(len(word) - len(pat) + 1) if word[i:i + len(pat)] == pat]


Kmark = QSTR[54:78]
assert occ_list(QSTR + QSTR, Kmark) == [54, 544]
assert occ_list(QSTR + PSTR + QSTR, Kmark) == [54, 544, 1034]
ok("[E] audit template: len=490, sites 20/37 only diffs, "
   "marker in QQ at [54,544], in QPQ at [54,544,1034]")


def block9(block, nxt):
    WW = block + nxt
    return Counter(WW[i:i + 9] for i in range(M0))


fq9, fp9, fqp = block9(QSTR, QSTR), block9(PSTR, QSTR), block9(QSTR, PSTR)
# Next-block independence for Q in *both* contexts (audit addition):
assert fqp == fq9
wstar = 'AACCCCCAC'


def occ_offsets(block, nxt, pat):
    WW = block + nxt
    return [i for i in range(M0) if WW[i:i + 9] == pat]


assert occ_offsets(QSTR, QSTR, wstar) == [122, 208]
assert occ_offsets(QSTR, PSTR, wstar) == [122, 208]
assert occ_offsets(PSTR, QSTR, wstar) == [18, 122, 208]
delta9 = {w: fp9.get(w, 0) - fq9.get(w, 0) for w in set(fp9) | set(fq9)}
delta9 = {w: v for w, v in delta9.items() if v != 0}
assert len(delta9) == 36 and all(abs(v) == 1 for v in delta9.values())
assert fq9[wstar] == 2 and delta9[wstar] == 1
ok("[E] audit per-block: block9(Q,P)=block9(Q,Q) (next-independence); "
   "w* offsets Q=[122,208] in QQ and QP, P=[18,122,208]; 36 diffs |.|=1")

# Cyclic family objects, a=2,3,4.
def family(a):
    S = QSTR * a + PSTR
    g = QSTR * (a - 1) + PSTR
    return S, g


def word_loops():
    for a in (2, 3, 4):
        S, g = family(a)
        h, L = len(S), len(g)
        assert (h, L) == (490 * (a + 1), 490 * a)
        SS, gg = S + S, g + g
        assert [s for s in range(h) if SS[s:s + 24] == Kmark] == \
               [54 + 490 * b for b in range(a + 1)]
        assert [s for s in range(L) if gg[s:s + 24] == Kmark] == \
               [54 + 490 * b for b in range(a)]
        assert [s for s in range(h) if SS[s:s + 490] == PSTR] == [490 * a]
        assert [s for s in range(L) if gg[s:s + 490] == PSTR] == [490 * (a - 1)]
        expS = sorted([490 * b + o for b in range(a) for o in (122, 208)] +
                      [490 * a + o for o in (18, 122, 208)])
        assert [s for s in range(h) if SS[s:s + 9] == wstar] == expS
        expg = sorted([490 * b + o for b in range(a - 1) for o in (122, 208)] +
                      [490 * (a - 1) + o for o in (18, 122, 208)])
        assert [s for s in range(L) if gg[s:s + 9] == wstar] == expg
    ok("[E] audit cyclic a=2,3,4: marker exactly 54 mod 490, P exactly once, "
       "w* starts match offset formula (S_a and g_a)")


word_loops()

# Range counts from the (now string-verified) occurrence-start lists.
def occ_starts_S(a):
    return [490 * b + o for b in range(a) for o in (122, 208)] + \
           [490 * a + o for o in (18, 122, 208)]


def arc_ranges(a):
    starts = occ_starts_S(a)
    h, L = 490 * (a + 1), 490 * a
    M = L - 8
    Ns, Ncs = [], []
    for r in range(h):
        n = sum(1 for s in starts if (s - r) % h < M)
        nc = sum(1 for s in starts if (s - r) % h < M and ((s - r) % h) % 9 == 0)
        Ns.append(n); Ncs.append(nc)
    return max(Ns) - min(Ns), max(Ncs) - min(Ncs)


for a in (2, 3, 4):
    rN, rNc = arc_ranges(a)
    assert rN <= 7 and rNc <= 12, (a, rN, rNc)
    print(f"    NUMERIC-INT a={a}: range N_w*={rN} (<=7), range Nc0={rNc} (<=12)")
ok("[E] audit arc ranges a=2,3,4 under S_a: N<=7, Nc0<=12 (exact)")

# Tot_phi: residue-class counts of b in [0,a) differ by <=1 over the 9 classes.
for a in range(2, 201):
    cnt = [sum(1 for b in range(a) if b % 9 == r) for r in range(9)]
    assert max(cnt) - min(cnt) <= 1
for a in range(2, 121):
    tot = [0] * 9
    for s in occ_starts_S(a):
        tot[s % 9] += 1
    assert max(tot) - min(tot) <= 5, (a, tot)
ok("[E] audit Tot_phi: per-offset residue counts differ <=1 (a<=200); "
   "Tot range <=5 for a=2..120 (exact; parametric proof in note)")

# Distinct (L-1)-mers at a=2,3 and the Sec.6.2 recovery decoder at a=2,3.
def decoder_check(a):
    S, g = family(a)
    h, L = len(S), len(g)
    p1, p2 = 490 * a + 20, 490 * a + 37
    SS = S + S
    mers = set()
    for r in range(h):
        W = SS[r:r + L - 1]
        mers.add(W)
        d = W.index(Kmark)
        assert d <= 489 and d + 24 <= L - 1
        rmod = (54 - d) % 490
        # first K must be the aligned one: no earlier marker in W
        assert all(W[i:i + 24] != Kmark for i in range(d))
        t1 = (20 - rmod) % 490
        cands1 = [t for t in range(t1, L - 1, 490) if W[t] == 'C']
        if cands1:
            assert len(cands1) == 1
            cand = (p1 - cands1[0]) % h
        else:
            t2 = (37 - rmod) % 490
            cands2 = [t for t in range(t2, L - 1, 490) if W[t] == 'A']
            if cands2:
                assert len(cands2) == 1
                cand = (p2 - cands2[0]) % h
            else:
                cc = [c for c in range(p2 - 490, p1 + 1) if c % 490 == (rmod - 1) % 490]
                assert len(cc) == 1
                cand = (cc[0] - (L - 1)) % h
        assert cand == r, (a, r, cand)
    assert len(mers) == h
    ok(f"[E] audit a={a}: all {h} cyclic (L-1)-mers distinct; "
       "marker/site recovery decoder recovers every r (exact)")


decoder_check(2)
decoder_check(3)

# Lag gaps Delta=0 for a=2,3 (context only in guard5; direct recomputation).
def Rcount(X, t, aa, bb):
    n = len(X)
    XX = X + X
    return Fr(sum(1 for i in range(n) if XX[i] == aa and XX[i + t] == bb), n)


for a in (2, 3):
    S, g = family(a)
    g0 = len(S) - len(g)
    for s in range(1, 9):
        for aa in 'ACGT':
            for bb in 'ACGT':
                assert Rcount(S, g0 + s, bb, aa) == Rcount(g, s, bb, aa)
ok("[E] audit lag: Delta_{s,a,b}=0 for s=1..8, all letters, a=2,3 (context)")

# ---------------- [F] w* parametric arithmetic + variance polynomials ----------------
for a in range(2, 201):
    F = Fr(2 * a + 1, 490 * a)
    f = Fr(2 * a + 3, 490 * (a + 1))
    assert F - f == Fr(1, 490 * a * (a + 1))
    assert B_of_F(F) == 9
    assert f <= Fr(1, 210) and F >= Fr(1, 512)
# Parametric integer forms (whole content for all a>=2):
# 2/F=980a/(2a+1): >256 iff 468a-256>0; <=512 iff 44a+512>0 (coeffs >0).
assert 468 > 0 and 468 * 2 - 256 > 0 and 44 > 0
# f<=1/210 iff 70(a-2)>=0; F>=1/512 iff 512(2a+1)-490a=534a+512>0.
assert 70 * (2 - 2) == 0 and 512 * 2 - 490 > 0
# Full cond: 459/(10M)<=50/L iff 4000<=41L ([D]).  Full mean poly:
# 4(L-8)^2-49L = 4L^2-113L+256 >0 at L=980, vertex 113/8<980.
assert 4 * 980 ** 2 - 113 * 980 + 256 > 0 and 113 < 8 * 980
# Colour-0 cond numerator 17/2100+3/50=143/2100; <=1/L iff 16800<=813L.
assert Fr(17, 2100) + Fr(3, 50) == Fr(143, 2100)
assert 813 * 21 >= 16800
# Colour-0 mean: 36/m0^2<=2916/(L-8)^2<=4/L iff 4L^2-2980L+256>=0.
assert 4 * 980 ** 2 - 2980 * 980 + 256 > 0 and 2980 < 8 * 980
# Arc meets <=3 blocks: 4 blocks need >=982 starts >498.
assert 2 * 490 + 2 > 498
ok("[F] audit w*: gap=1/(490a(a+1)), B=9, f<=1/210, F>=1/512 (grid a<=200 "
   "+ parametric forms); cond/mean variance polys positive at L>=980")

# ---------------- [G] gates, shifts, runtime ----------------
assert 3 * (3 + 1) <= 4 * 3                       # 3(u+1)<=4u, u>=3
assert 2 ** 48 >= 25 * 2 ** 40                    # Psi_2(u+1) scale shift
assert 25 * 2 ** 48 <= 2 ** 54                    # general-delta shift-2
assert 2 ** 54 >= 8 * 10 ** 15                    # general-delta gate
assert 4 ** 9 == 262144 and 4 ** 9 <= 23 * 11857  # tensor absorbed, L>=11857
assert 225 ** 2 * 11856 <= 24500 ** 2 < 225 ** 2 * 11857   # E* boundary
assert 9 * 4 * 4 ** 9 == 36 * 4 ** 9              # mode-wise tensor ops
assert 36 * 4 ** 9 <= 36 * 23 * 11857
assert 59 ** 18 < 2 ** 107 and 62 ** 18 < 2 ** 108  # integer-size constants
# One-time preprocessing absorbed above the gate at its smallest point
# L=18,u=3 (ceil log2 18 = 5): gate n*L exceeds 4^9 by a large factor,
# and grows with L,u (monotone); below gate only O(L) is spent.
n_gate_min = 10 ** 7 * 18 * (3 + 1 + 5 + 1)
assert n_gate_min * 18 > 4 ** 9
ok("[G] audit gates/runtime: C_G=4*10^7 form, 2^48>=25*2^40, 2^54 shift, "
   "4^9<=23*11857, tensor 36*4^9, E* boundary 11856/11857")

print("OK: all guard5 audit checks passed")
