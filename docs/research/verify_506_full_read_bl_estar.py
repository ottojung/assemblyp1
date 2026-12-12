#!/usr/bin/env python3
"""Exact verifier for the E* inhabitation note (full-read-bl-estar-506.md).

Standard library and fractions only; exact integer/Fraction arithmetic;
no randomness; no floating point in any decision (floats are never used).
Checks:
  [A] guard4 facts re-checked (channel/lag constants, E* boundary
      11856/11857, ln2<1 via e>8/3, the Section 5.4 defect-family
      Delta_1 at b=22);
  [B] the block template Q/P (identical radius-8 site neighbourhoods,
      marker occurrences in every two-block word, per-block 9-mer
      equality Q vs P, lag site-variations s=1..9 zero and s=10 exact);
  [C] small instances a=2,3 of S_a=Q^a P, g_a=Q^(a-1) P: E9, Delta=0
      (s<=8), the lag-10 gap formula, W_block=68/h, distinct
      (L-1)-mers, primitivity, unique P block and aligned markers;
  [D] the certified parameter a0=447556 (letter gap below
      1/(250 sqrt L), minimal for this template) by exact squaring;
  [E] the lag-10 rejection arithmetic at a0 (tau and Bernstein
      exponent) from the certified scale 5*2^40 * h^4 u/(52500 L).
"""
from collections import Counter
from fractions import Fraction as Fr
from math import gcd


def ok(msg):
    print("[ok] " + msg)


def kcounts(X, k):
    X2 = X + X
    return Counter(X2[i:i + k] for i in range(len(X)))


def lag_counts(X, t):
    X2 = X + X
    n = len(X)
    return Counter((X2[i], X2[i + t]) for i in range(n))


def is_periodic(X):
    return any(X[i:] + X[:i] == X for i in range(1, len(X)))


def occ_list(word, pat):
    return [i for i in range(len(word) - len(pat) + 1)
            if word[i:i + len(pat)] == pat]


# ---------------------------------------------------------------- [A]
lam = Fr(14, 15)
assert lam * lam == Fr(196, 225)
# E* boundary (guard4 Corollary 6.4): 98/(225L) >= 1/(250 sqrt L)
# iff 24500^2 >= 225^2 L; exact transition at 11856/11857.
assert 225 * 225 * 11856 <= 24500 * 24500 < 225 * 225 * 11857
ok("[A] lambda^2=196/225; guard4 E* boundary 225^2*11856<=24500^2<225^2*11857 (exact)")
# ln 2 < 1 because e > 1+1+1/2+1/6 = 8/3 > 2 (all further terms positive).
e_partial = Fr(1) + Fr(1) + Fr(1, 2) + Fr(1, 6)
assert e_partial == Fr(8, 3) and e_partial > 2
ok("[A] ln2<1 via e>8/3>2 (exact partial sum; next terms positive)")
# Lag debiased values: M diagonal 59/56, off-diagonal -1/56.
Mdiag, Moff = Fr(59, 56), Fr(-1, 56)
vals = {Mdiag * Mdiag, Mdiag * Moff, Moff * Moff}
assert vals == {Fr(3481, 3136), Fr(-59, 3136), Fr(1, 3136)}
assert max(vals) - min(vals) == Fr(3540, 3136) <= 2
# E[M(a,Y)^2 | clean letter c] = sum_y K(y,c) M(a,y)^2, match/cross cases.
# and (19/20)(1/56)^2 + (1/60)(59/56)^2 + 2*(1/60)(1/56)^2 otherwise.
em2_match = Fr(19, 20) * Fr(59 * 59, 56 * 56) + 3 * Fr(1, 60) * Fr(1, 56 * 56)
em2_cross = (Fr(19, 20) * Fr(1, 56 * 56) + Fr(1, 60) * Fr(59 * 59, 56 * 56)
             + 2 * Fr(1, 60) * Fr(1, 56 * 56))
assert em2_match == Fr(3307, 3136) and em2_cross == Fr(59, 3136)
assert Fr(3307, 3136) ** 2 < 4
ok("[A] lag values {3481,-59,1}/3136, range<=2, E[M^2]<=3307/3136, square<4 (exact)")
# Guard4 Section 5.4 defect family at b=22 (contrast re-check):
# S_b: alternating AC, defects 0101->0011 at starts 0, b-2, 2b-2.
# T_b: defects at 0, b-2.  Lag letter-equality Delta_1 = 4/(3L).
b = 22
Ldb, Hdb = 2 * b, 3 * b


def defect_word(n, starts):
    w = [('A' if i % 2 == 0 else 'C') for i in range(n)]
    for d in starts:
        seg = ['A', 'A', 'C', 'C']  # 0011 on even start (background 0101)
        for j in range(4):
            w[(d + j) % n] = seg[j]
    return ''.join(w)


Sb = defect_word(Hdb, [0, b - 2, 2 * b - 2])
Tb = defect_word(Ldb, [0, b - 2])
g0db = Hdb - Ldb


def eq_rate(X, t):
    X2 = X + X
    n = len(X)
    return Fr(sum(1 for i in range(n) if X2[i] == X2[i + t]), n)


assert eq_rate(Sb, g0db + 1) - eq_rate(Tb, 1) == Fr(4, 3 * Ldb)
ok("[A] guard4 defect family b=22: Delta_1(eq)=4/(3L)=1/33 (exact re-check)")

# ---------------------------------------------------------------- [B]
# Template Q (length 490 over {A,C}): obtained from the MI note's template
# (verify_506_full_read_bl_mi.py [J]) by overwriting positions
# 29..45 except 37 with Q[12..28] except 20 (so the radius-8 neighbourhood
# of site q2=37 equals that of q1=20 except at the centre).  Every property
# used below is checked directly on this final string; the provenance is
# not load-bearing.
QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCAAACAAAACCCCCACCCAACACAACCACCCACCCAAACACC'
        'ACAAAAACAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAA'
        'ACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAA'
        'CCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCC'
        'ACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAA'
        'CCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCC'
        'ACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')
Mblk = len(QSTR)
q1, q2 = 20, 37
assert Mblk == 490 and set(QSTR) <= {'A', 'C'}
assert QSTR.count('A') == 242 and QSTR.count('C') == 248
assert QSTR[q1] == 'A' and QSTR[q2] == 'C'
Plist = list(QSTR)
Plist[q1] = 'C'
Plist[q2] = 'A'
PSTR = ''.join(Plist)
assert PSTR.count('A') == 242 and PSTR.count('C') == 248
assert [i for i in range(Mblk) if QSTR[i] != PSTR[i]] == [q1, q2]
# Site spacing: radius-8 neighbourhoods inside the block, sites >8 apart,
# no site in the first 8 or last 8 offsets (crossing windows are common).
assert q1 - 8 >= 0 and q2 + 8 < Mblk and q2 - q1 == 17 > 8
assert all(QSTR[i] == PSTR[i] for i in list(range(8)) + list(range(Mblk - 8, Mblk)))
assert PSTR[:8] == QSTR[:8] and PSTR[-8:] == QSTR[-8:]
ok("[B] template: M=490, A/C counts 242/248, sites 20(A)/37(C), spacing/prefix/suffix (exact)")
# Identical radius-8 neighbourhoods except the centre; radius 9 also
# identical for this template (hence lag-9 / order-10 do not separate).
for t in range(-9, 10):
    if t != 0:
        assert QSTR[q1 + t] == QSTR[q2 + t], t
ok("[B] radius-<=9 neighbourhoods of q1,q2 identical except centre (exact; radius 8 is used)")
# Marker K=Q[54:78] occurrences in every two-block word that occurs in
# S_a or g_a (QQ, QP, PQ; PP never occurs in these sequences).  Starts
# below 490 must be exactly [54]; full lists are aligned starts.
Kmark = QSTR[54:78]
assert len(Kmark) == 24 and PSTR[54:78] == Kmark
for name, word in [('QQ', QSTR + QSTR), ('QP', QSTR + PSTR),
                   ('PQ', PSTR + QSTR), ('QPQ', QSTR + PSTR + QSTR)]:
    occ = occ_list(word, Kmark)
    assert all(o % Mblk == 54 for o in occ), (name, occ)
    assert [o for o in occ if o < Mblk] == [54], (name, occ)
ok("[B] marker K occurs only at aligned starts 54 mod 490 in QQ,QP,PQ,QPQ (exact)")
# Per-block 9-mer contributions by starting block are the same for Q and P,
# whichever block follows (crossing windows see only the common prefix).
def block9(block, nxt):
    WW = block + nxt
    return Counter(WW[i:i + 9] for i in range(Mblk))


fq = block9(QSTR, QSTR)
assert block9(PSTR, QSTR) == fq
assert block9(QSTR, PSTR) == fq
assert block9(PSTR, PSTR) == fq
# Order-10 per-block equality also holds for this template (radius 9
# identical); order-11 differs (remark only, not used).
def blockk(block, nxt, k):
    WW = block + nxt
    return Counter(WW[i:i + k] for i in range(Mblk))


assert blockk(PSTR, QSTR, 10) == blockk(QSTR, QSTR, 10)
assert blockk(QSTR, PSTR, 10) == blockk(QSTR, QSTR, 10)
assert blockk(PSTR, PSTR, 10) == blockk(QSTR, QSTR, 10)
assert blockk(PSTR, QSTR, 11) != blockk(QSTR, QSTR, 11)
ok("[B] per-block 9-mer (and 10-mer) contributions Q==P for every following block (exact)")
# Lag site variations: Site_s(v) = sum_j e_(Q[q_j-s],v_j)+e_(v_j,Q[q_j+s]).
def site_vec(vs, s):
    c = Counter()
    for q, v in zip((q1, q2), vs):
        c[(QSTR[q - s], v)] += 1
        c[(v, QSTR[q + s])] += 1
    return c


for s in range(1, 10):
    assert site_vec(('C', 'A'), s) == site_vec(('A', 'C'), s), s
d10 = {kk: site_vec(('C', 'A'), 10).get(kk, 0) - site_vec(('A', 'C'), 10).get(kk, 0)
       for kk in set(site_vec(('C', 'A'), 10)) | set(site_vec(('A', 'C'), 10))}
d10 = {kk: vv for kk, vv in d10.items() if vv != 0}
assert d10 == {('C', 'A'): 1, ('A', 'A'): -1, ('A', 'C'): 1, ('C', 'C'): -1}, d10
# neighbours at s=10: site1 (A,A), site2 (C,A) (the finite input to Lemma L10)
assert (QSTR[q1 - 10], QSTR[q1 + 10]) == ('A', 'A')
assert (QSTR[q2 - 10], QSTR[q2 + 10]) == ('C', 'A')
ok("[B] lag site-variations vanish for s=1..9; s=10 D={CA:+1,AA:-1,AC:+1,CC:-1} (exact)")

# ---------------------------------------------------------------- [C]
for aval in (2, 3):
    gg = QSTR * (aval - 1) + PSTR
    SS = QSTR * aval + PSTR
    LL, hh = len(gg), len(SS)
    g0 = hh - LL
    assert (LL, hh, g0) == (aval * Mblk, (aval + 1) * Mblk, Mblk)
    assert LL < hh < 2 * LL and gcd(LL, hh) == Mblk
    # Order 1 and order 9 frequencies equal (E9).
    for ch in 'ACGT':
        assert Fr(gg.count(ch), LL) == Fr(SS.count(ch), hh)
    cg9, cs9 = kcounts(gg, 9), kcounts(SS, 9)
    for w in set(cg9) | set(cs9):
        assert Fr(cs9.get(w, 0), hh) == Fr(cg9.get(w, 0), LL), w
    # Delta_{s,a,b}=0 for s=1..8 (all letter pairs, exact fractions).
    for s in range(1, 9):
        lg = lag_counts(gg, s)
        lS = lag_counts(SS, g0 + s)
        for aa in 'ACGT':
            for bb in 'ACGT':
                assert Fr(lS.get((bb, aa), 0), hh) == Fr(lg.get((bb, aa), 0), LL), (s, aa, bb)
    # Lag-10 gap formula: Delta_{10,A,C} = R_S(g0+10;C,A)-R_g(10;C,A)
    # = -1/(490*a*(a+1)); also (C,A)-ordered lag counts differ by D above.
    lg10 = lag_counts(gg, 10)
    lS10 = lag_counts(SS, g0 + 10)
    assert Fr(lS10.get(('C', 'A'), 0), hh) - Fr(lg10.get(('C', 'A'), 0), LL) \
        == -Fr(1, Mblk * aval * (aval + 1))
    assert Fr(lS10.get(('A', 'A'), 0), hh) - Fr(lg10.get(('A', 'A'), 0), LL) \
        == Fr(1, Mblk * aval * (aval + 1))
    # Distinct cyclic (L-1)-mers of S; both words primitive.
    mers = {(SS + SS)[i:i + LL - 1] for i in range(hh)}
    assert len(mers) == hh
    assert not is_periodic(SS) and not is_periodic(gg)
    # Marker aligned, P block unique in both words.
    assert [i for i in range(hh) if (SS + SS)[i:i + 24] == Kmark] \
        == [54 + i * Mblk for i in range(aval + 1)]
    assert [i for i in range(hh) if (SS + SS)[i:i + Mblk] == PSTR] == [aval * Mblk]
    assert [i for i in range(LL) if (gg + gg)[i:i + Mblk] == PSTR] == [(aval - 1) * Mblk]
    # W_block = 68/h (missing blocks have length g0=490).
    SS2 = SS + SS
    Bvecs = []
    for i in range(hh):
        win = SS2[i:i + Mblk]
        Bvecs.append((win.count('A'), win.count('C'), win.count('G'), win.count('T')))
    mean = [Fr(sum(v[j] for v in Bvecs), hh) for j in range(4)]
    Wblock = sum(sum((Fr(v[j]) - mean[j]) ** 2 for j in range(4)) for v in Bvecs) / hh
    assert Wblock == Fr(68, hh), (aval, Wblock)
    print(f"    NUMERIC-INT a={aval}: L={LL} h={hh} W_block={Wblock} (exact)")
ok("[C] a=2,3: E9, Delta(s<=8)=0, lag-10 gap formula, W=68/h, distinct (L-1)-mers, "
   "primitive, unique P, aligned markers (exact)")

# ---------------------------------------------------------------- [D]
# Letter gap = lambda^2 * 68/h < 1/(250 sqrt L), with L=490a, h=490(a+1).
# Squaring (both sides positive): gap^2 * 62500 * L < 1.
def letter_below(a):
    LL, hh = a * Mblk, (a + 1) * Mblk
    gap = Fr(196, 225) * Fr(68, hh)
    return gap * gap * 62500 * LL < 1


a0 = 447556
assert letter_below(a0) and not letter_below(a0 - 1)
L0, h0 = a0 * Mblk, (a0 + 1) * Mblk
assert (L0, h0) == (219302440, 219302930)
assert L0 >= 11857 and L0 < h0 < 2 * L0 and gcd(L0, h0) == Mblk
# The squared ratio is const * a/(a+1)^2 = const/(a+2+1/a); the denominator
# increments by 1 - 1/(a(a+1)) > 0, so letter_below(a) is monotone in a.
# Exact check of the increment formula at the boundary (proof is algebraic).
for a in (a0 - 1, a0):
    inc = (Fr(a + 3) + Fr(1, a + 1)) - (Fr(a + 2) + Fr(1, a))
    assert inc == 1 - Fr(1, a * (a + 1)) > 0
print(f"    NUMERIC-INT a0={a0} L0={L0} h0={h0} letter-gap^2*62500*L0="
      f"{(Fr(196,225)*Fr(68,h0))**2*62500*L0} (exact Fraction<1)")
ok("[D] certified a0=447556 minimal for this template; L0=219302440, h0=219302930 (exact)")

# ---------------------------------------------------------------- [E]
# Lag-10 rejection at a0 from n >= 5*2^40 * N*, N* >= h^4 u/(52500 L)
# (imported X5(2) at B>=h, guard4 Section 1.1).  Put K = 5*2^40*h^4/(52500 L)
# so n >= K*u.  gap10 = 1/(490*a0*(a0+1)).
gap10 = Fr(1, Mblk * a0 * (a0 + 1))
Kscale = Fr(5 * (1 << 40) * h0 ** 4, 52500 * L0)
# tau condition: tau=8 sqrt(u/n) <= gap/2  <=>  256 u <= n gap^2;
# using n>=K*u it suffices 256 <= K*gap^2.
assert Kscale * gap10 * gap10 >= 256
# Bernstein exponent >= n*gap^2/36 >= K*u*gap^2/36; need >= (u+1) ln2,
# and ln2<1, (u+1)/u<=4/3 for u>=3; suffices K*gap^2/36 >= 4/3.
assert Kscale * gap10 * gap10 / 36 >= Fr(4, 3)
# Denominator bound used: d=gap/2 <= 1/2, so 8+(4/3)d <= 9 (in fact <<9).
assert gap10 / 2 <= Fr(1, 2)
print(f"    NUMERIC-INT K*gap10^2 at a0 = {Kscale*gap10*gap10} (exact Fraction)")
ok("[E] lag-10 at a0: tau<=gap/2 and Bernstein exponent>=(u+1)ln2 from n>=5*2^40*N* (exact)")

print("OK: all estar checks passed")
