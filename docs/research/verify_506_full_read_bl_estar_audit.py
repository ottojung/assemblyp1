#!/usr/bin/env python3
"""Independent exact audit verifier for the E* inhabitation note.

Audited note (off-branch, read from the object store):
docs/research/full-read-bl-estar-506.md at 35488e54 and
docs/research/verify_506_full_read_bl_estar.py at fec3f65a of
origin/research/506-s49-estar-20261212.  This script imports nothing
from the shipped verifier and rebuilds every check from the guard4
definitions.  Standard library and fractions.Fraction only; exact
integer/Fraction arithmetic; no randomness; no floating point.

Blocks:
  [A] channel inverse, lambda, guard4 lag constants, E* 11856/11857
      boundary, ln2<1, guard4 defect family at b=22, Bernstein pieces;
  [B] the length-490 template from scratch (sites, radius-9
      neighbourhoods, marker, per-block orders 1/9/10/11, lag
      Common/Site decomposition for s=1..10), plus the MI provenance
      relation read from verify_506_full_read_bl_mi.py on this branch;
  [C] instances a=2,3,4 of S_a=Q^aP, g_a=Q^(a-1)P: orders 1..9,
      Delta_{s<=9}=0, exact lag-10 vector, W_block=68/h, distinct
      (L-1)-mers, the Lemma 4.2 decoder run on every window,
      primitivity, unique P, aligned markers, and (a=2,3) the
      de Bruijn graph of the L-spectrum as one forced cycle;
  [C2] every 3-block Q/P word: block-attribution formulas (orders
      <=10, lags t=k*490+s, s<=10) against brute force;
  [D] a0=447556 by an integer quadratic solve, boundary failure at
      a0-1, monotonicity identity, L0/h0;
  [E] lag-10 threshold/Bernstein arithmetic at a0 from
      n >= 5*2^40 * h^4 u/(52500 L) (the X5(2) lower bound).
"""
import re
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from math import gcd, isqrt
from pathlib import Path


def ok(msg):
    print("[ok] " + msg, flush=True)


# ---------------------------------------------------------------- [A]
# Channel at eps=1/20: K(c,y)=19/20 if y=c else 1/60.  Rebuild M=K^-1
# by exact 4x4 inversion check (M diag 59/56, off-diag -1/56).
K = [[Fr(19, 20) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
Mmat = [[Fr(59, 56) if i == j else Fr(-1, 56) for j in range(4)] for i in range(4)]
for i in range(4):
    assert sum(K[i]) == 1
    for j in range(4):
        assert sum(K[i][t] * Mmat[t][j] for t in range(4)) == (1 if i == j else 0)
lam = 1 - Fr(4, 3) * Fr(1, 20)
assert lam == Fr(14, 15) and lam * lam == Fr(196, 225)
ok("[A] K rows sum to 1, K*M=I for M=(59/56,-1/56), lambda=14/15, lambda^2=196/225 (exact)")

# Guard4 E* range boundary: lambda^2/(2L) >= 1/(250 sqrt L)
# iff 24500^2 >= 225^2 L; exact transition 11856/11857.
assert 225 * 225 * 11856 == 600210000 <= 24500 * 24500 == 600250000
assert 600250000 < 225 * 225 * 11857 == 600260625
ok("[A] guard4 boundary 225^2*11856<=24500^2<225^2*11857 (exact integers)")

# ln2<1: e > 1+1+1/2+1/6 = 8/3 > 2 (remaining series terms positive).
ep = Fr(1) + Fr(1) + Fr(1, 2) + Fr(1, 6)
assert ep == Fr(8, 3) > 2
ok("[A] ln2<1 via e>8/3>2 (exact)")

# Lag debiased products: values, range, E[M(a,Y)^2|clean] both cases
# computed as explicit sums over Y, and the Bernstein variance bound.
vals = {Mmat[a][y] * Mmat[b][z] for a in range(4) for b in range(4)
        for y in range(4) for z in range(4)}
assert vals == {Fr(3481, 3136), Fr(-59, 3136), Fr(1, 3136)}
assert max(vals) - min(vals) == Fr(3540, 3136) <= 2
for clean_match in (True, False):
    # a fixed target letter; clean letter = a (match) or !=a (cross).
    em2 = sum(K[0 if clean_match else 1][y] * Mmat[0][y] ** 2 for y in range(4))
    assert em2 == (Fr(3307, 3136) if clean_match else Fr(59, 3136)), em2
assert Fr(3307, 3136) ** 2 < 4
# Bernstein denominator at d<=1/2: 2*4+(2/3)*2*d <= 8+2/3 = 26/3 < 9.
assert 8 + Fr(4, 3) * Fr(1, 2) == Fr(26, 3) < 9
ok("[A] lag values/range, E[M^2|clean]=3307/3136 or 59/3136, Var<4, Bernstein denom<9 (exact)")

# Guard4 Section 5.4 defect family at b=22: Delta_1^{eq}=4/(3L).
b = 22


def defect_word(n, starts):
    w = ['A' if i % 2 == 0 else 'C' for i in range(n)]
    for d in starts:
        for j, ch in enumerate('AACC'):
            w[(d + j) % n] = ch
    return ''.join(w)


Sb = defect_word(3 * b, [0, b - 2, 2 * b - 2])
Tb = defect_word(2 * b, [0, b - 2])


def eq_rate(X, t):
    X2, n = X + X, len(X)
    return Fr(sum(1 for i in range(n) if X2[i] == X2[i + t]), n)


assert eq_rate(Sb, b + 1) - eq_rate(Tb, 1) == Fr(4, 3 * (2 * b)) == Fr(1, 33)
ok("[A] guard4 defect family b=22: Delta_1(eq)=4/(3L)=1/33 (exact rebuild)")

# ---------------------------------------------------------------- [B]
QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCAAACAAAACCCCCACCCAACACAACCACCCACCCAAACACC'
        'ACAAAAACAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAA'
        'ACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAA'
        'CCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCC'
        'ACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAA'
        'CCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCC'
        'ACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')
M0 = len(QSTR)
q1, q2 = 20, 37
_pl = list(QSTR)
_pl[q1], _pl[q2] = 'C', 'A'
PSTR = ''.join(_pl)
assert M0 == 490 and set(QSTR) <= {'A', 'C'}
assert QSTR.count('A') == 242 and QSTR.count('C') == 248
assert (QSTR[q1], QSTR[q2], PSTR[q1], PSTR[q2]) == ('A', 'C', 'C', 'A')
assert [i for i in range(M0) if QSTR[i] != PSTR[i]] == [q1, q2]
assert PSTR.count('A') == 242 and PSTR.count('C') == 248
# Sites: >=9 from each end (so radius-9 windows and order-10 crossing
# windows stay inside one block / the common prefix-suffix), 17 apart,
# none in offsets 0..8 or M0-9..M0-1.
assert q1 >= 9 and M0 - q2 > 9 and q2 - q1 == 17
assert PSTR[:9] == QSTR[:9] and PSTR[-9:] == QSTR[-9:]
assert all(QSTR[q1 + t] == QSTR[q2 + t] for t in range(-9, 10) if t != 0)
ok("[B] template: 490, 242A/248C, sites 20(A)/37(C) swapped in P, common 9-prefix/suffix, radius<=9 equal (exact)")

Kmark = QSTR[54:78]
assert len(Kmark) == 24 and PSTR[54:78] == Kmark


def occ_all(word, pat):
    out, i = [], word.find(pat)
    while i != -1:
        out.append(i)
        i = word.find(pat, i + 1)
    return out


for name, word in [('QQ', QSTR + QSTR), ('QP', QSTR + PSTR), ('PQ', PSTR + QSTR),
                   ('QPQ', QSTR + PSTR + QSTR), ('PP', PSTR + PSTR)]:
    o = occ_all(word, Kmark)
    assert all(x % M0 == 54 for x in o), (name, o)
    assert [x for x in o if x < M0] == [54], (name, o)
ok("[B] marker K only at starts 54 mod 490 in QQ,QP,PQ,QPQ (PP also aligned, unused) (exact)")


def blockk(X, Y, k):
    W = X + Y
    return Counter(W[i:i + k] for i in range(M0))


base9 = blockk(QSTR, QSTR, 9)
for X in (QSTR, PSTR):
    for Y in (QSTR, PSTR):
        assert blockk(X, Y, 9) == base9
        assert blockk(X, Y, 10) == blockk(QSTR, QSTR, 10)
        assert blockk(X, Y, 1) == blockk(QSTR, QSTR, 1)
# order 11: the P-first-block contribution differs somewhere.
diff11 = sum((blockk(PSTR, QSTR, 11) - blockk(QSTR, QSTR, 11)).values())
assert diff11 > 0 and blockk(PSTR, QSTR, 11) != blockk(QSTR, QSTR, 11)
ok("[B] per-block orders 1,9,10 identical for Q/P x Q/P; order-11 P-block differs (exact)")


def common_site(s):
    common = Counter()
    for o in range(M0):
        op = (o + s) % M0
        if o not in (q1, q2) and op not in (q1, q2):
            common[(QSTR[o], QSTR[op])] += 1

    def site(vs):
        c = Counter()
        for q, v in zip((q1, q2), vs):
            c[(QSTR[q - s], v)] += 1
            c[(v, QSTR[q + s])] += 1
        return c

    return common, site


for s in range(1, 11):
    common, site = common_site(s)
    # offset partition: neither-endpoint offsets + first-endpoint site
    # offsets {q1,q2} + second-endpoint origin offsets {q1-s,q2-s}.
    assert sum(common.values()) == M0 - 4
    assert len({q1, q2, q1 - s, q2 - s}) == 4
    assert sum(common.values()) + sum(site(('A', 'C')).values()) == M0
    if s <= 9:
        assert site(('C', 'A')) == site(('A', 'C')), s
common10, site10 = common_site(10)
D10 = {kk: site10(('C', 'A'))[kk] - site10(('A', 'C'))[kk]
       for kk in set(site10(('C', 'A'))) | set(site10(('A', 'C')))}
D10 = {kk: vv for kk, vv in D10.items() if vv}
assert D10 == {('C', 'A'): 1, ('A', 'A'): -1, ('A', 'C'): 1, ('C', 'C'): -1}, D10
assert (QSTR[q1 - 10], QSTR[q1 + 10], QSTR[q2 - 10], QSTR[q2 + 10]) == ('A', 'A', 'C', 'A')
ok("[B] lag decomposition: Site_P=Site_Q for s=1..9; s=10 D={CA:+1,AA:-1,AC:+1,CC:-1} (exact)")

# Provenance vs the MI template on this branch (non-load-bearing):
# estar Q = MI Q overwritten on 29..45 except 37 by MI Q shifted by -17;
# the MI template has swapped-mixed neighbourhoods and differing 9-mers.
mi_text = (Path(__file__).parent / "verify_506_full_read_bl_mi.py").read_text()
seg = mi_text[mi_text.index("QSTR = ("):mi_text.index("Mblk = len(QSTR)")]
Qmi = ''.join(re.findall(r"'([AC]+)'", seg))
assert len(Qmi) == 490 and Qmi[q1] == 'A' and Qmi[q2] == 'C'
assert all(QSTR[i] == Qmi[i] for i in range(M0) if not (29 <= i <= 45))
assert all(QSTR[i] == Qmi[i - 17] for i in range(29, 46) if i != 37)
assert QSTR[37] == Qmi[37] == 'C'
for s in range(1, 9):
    assert Qmi[q1 - s] != Qmi[q1 + s]
    assert Qmi[q2 - s] == Qmi[q1 + s] and Qmi[q2 + s] == Qmi[q1 - s]
_pm = list(Qmi)
_pm[q1], _pm[q2] = 'C', 'A'
assert blockk(''.join(_pm), Qmi, 9) != blockk(Qmi, Qmi, 9)
ok("[B] provenance: estar Q is MI Q with offsets 29..45 (except 37) overwritten by the q1 neighbourhood (exact)")

# ---------------------------------------------------------------- [C]
def kmer_counts(X, k):
    X2 = X + X
    return Counter(X2[i:i + k] for i in range(len(X)))


def lag_counts(X, t):
    X2 = X + X
    return Counter((X2[i], X2[i + t]) for i in range(len(X)))


def is_primitive(X):
    return (X + X).find(X, 1) == len(X)


def decode_Lminus1(W, a):
    """Lemma 4.2 decoder: recover the start r (mod h) from W alone."""
    h = (a + 1) * M0
    L = a * M0
    p1, p2 = a * M0 + q1, a * M0 + q2
    d = W.find(Kmark)
    assert d >= 0
    rmod = (54 - d) % M0
    hits = [o for o in range((q1 - rmod) % M0, len(W), M0) if W[o] == 'C']
    if hits:
        assert len(hits) == 1
        return (p1 - hits[0]) % h, 1
    hits = [o for o in range((q2 - rmod) % M0, len(W), M0) if W[o] == 'A']
    if hits:
        assert len(hits) == 1
        return (p2 - hits[0]) % h, 2
    cmod = (rmod - 1) % M0
    cand = [c for c in range(p2 - M0, p1 + 1) if c % M0 == cmod]
    assert len(cand) == 1
    return (cand[0] - (L - 1)) % h, 3


for aval in (2, 3, 4):
    g = QSTR * (aval - 1) + PSTR
    S = QSTR * aval + PSTR
    L, h = len(g), len(S)
    assert (L, h) == (aval * M0, (aval + 1) * M0) and L < h < 2 * L
    # Orders 1..9 (E_9 plus all lower orders by direct enumeration).
    for k in range(1, 10):
        cg, cs = kmer_counts(g, k), kmer_counts(S, k)
        for w in set(cg) | set(cs):
            assert Fr(cs.get(w, 0), h) == Fr(cg.get(w, 0), L), (aval, k, w)
    # Delta_s = 0 for s=1..9 (s=9 included: zero-gap remark), all letters.
    for s in range(1, 10):
        lg, lS = lag_counts(g, s), lag_counts(S, M0 + s)
        for aa in 'ACGT':
            for bb in 'ACGT':
                assert Fr(lS.get((bb, aa), 0), h) == Fr(lg.get((bb, aa), 0), L), (aval, s, aa, bb)
    # Lag-10: exact vector for every ordered letter pair.
    lg10, lS10 = lag_counts(g, 10), lag_counts(S, M0 + 10)
    for aa in 'ACGT':
        for bb in 'ACGT':
            expect = Fr(-D10.get((bb, aa), 0), M0 * aval * (aval + 1))
            got = Fr(lS10.get((bb, aa), 0), h) - Fr(lg10.get((bb, aa), 0), L)
            assert got == expect, (aval, aa, bb, got, expect)
    # Distinct (L-1)-mers + decoder on every window + case counts.
    S2 = S + S
    mers = {(S2)[i:i + L - 1] for i in range(h)}
    assert len(mers) == h
    cases = Counter()
    for r in range(h):
        dec, case = decode_Lminus1(S2[r:r + L - 1], aval)
        assert dec == r, (aval, r, dec)
        cases[case] += 1
    assert cases[1] == L - 1 and cases[2] == 17 and cases[3] == M0 - 16, cases
    # Primitivity, unique P, aligned markers.
    assert is_primitive(S) and is_primitive(g)
    assert occ_all(S + S, PSTR)[:1] == [aval * M0] and \
        [i for i in occ_all(S + S, PSTR) if i < h] == [aval * M0]
    assert [i for i in occ_all(g + g, PSTR) if i < L] == [(aval - 1) * M0]
    assert [i for i in occ_all(S + S, Kmark) if i < h] == [54 + i * M0 for i in range(aval + 1)]
    # W_block by direct recount of every length-490 missing block.
    cnts = []
    SS2 = S + S
    for i in range(h):
        w490 = SS2[i:i + M0]
        cnts.append((w490.count('A'), w490.count('C'), w490.count('G'), w490.count('T')))
    mean = [Fr(sum(v[j] for v in cnts), h) for j in range(4)]
    Wblock = sum(sum((Fr(v[j]) - mean[j]) ** 2 for j in range(4)) for v in cnts) / h
    assert Wblock == Fr(68, h), (aval, Wblock)
    print(f"    NUMERIC-INT a={aval}: L={L} h={h} W_block={Wblock} decoder cases={dict(sorted(cases.items()))} (exact)")
ok("[C] a=2,3,4: orders1..9, Delta(s<=9)=0, lag-10 vector, W=68/h, distinct (L-1)-mers, decoder all r, primitive, unique P (exact)")

# De Bruijn fibre graph at a=2,3: vertices are the distinct (L-1)-mers,
# edges the L-mers of the spectrum; successor map must be one h-cycle.
for aval in (2, 3):
    S = QSTR * aval + PSTR
    L, h = aval * M0, (aval + 1) * M0
    S2 = S + S
    succ = {}
    for i in range(h):
        wL = S2[i:i + L]
        pre, suf = wL[:-1], wL[1:]
        assert pre not in succ
        succ[pre] = suf
    assert len(succ) == h and set(succ.values()) == set(succ)
    start = S2[:L - 1]
    cur, seen = start, 0
    while True:
        cur = succ[cur]
        seen += 1
        if cur == start:
            break
        assert seen <= h
    assert seen == h
ok("[C] a=2,3: (L-1)-mer de Bruijn graph of the spectrum is a single cycle; Eulerian circuit forced (exact)")

# --------------------------------------------------------------- [C2]
# Every 3-block Q/P word: attribution formulas vs brute force.
# Orders <=10: total count = 3 * blockk(Q,Q,k).
for seq in product((QSTR, PSTR), repeat=3):
    X = ''.join(seq)
    for k in (1, 9, 10):
        expect = Counter({w: 3 * c for w, c in blockk(QSTR, QSTR, k).items()})
        assert kmer_counts(X, k) == expect, (k,)
    nQ = seq.count(QSTR)
    nP = 3 - nQ
    for s in range(1, 11):
        common, site = common_site(s)
        pred = Counter()
        for kk, v in common.items():
            pred[kk] += 3 * v
        for kk, v in site(('A', 'C')).items():
            pred[kk] += nQ * v
        for kk, v in site(('C', 'A')).items():
            pred[kk] += nP * v
        pred = Counter({kk: v for kk, v in pred.items() if v})
        for kkshift in (0, 1, 2):
            assert lag_counts(X, kkshift * M0 + s) == pred, (s, kkshift)
ok("[C2] all 8 three-block words: order<=10 and lag t=k*490+s (s<=10,k<=2) attribution formulas match brute force (exact)")

# ---------------------------------------------------------------- [D]
# Letter gap squared condition in integers:
# ((196/225)*68/(490(a+1)))^2 * 62500 * (490a) < 1
#   <=> C0 * a/(a+1)^2 < 1 with C0 = 36252160/81 (exact simplification).
C0 = Fr(196, 225) ** 2 * Fr(68, 490) ** 2 * 62500 * 490
assert C0 == Fr(36252160, 81)
def letter_below(a):
    return C0 * a < (a + 1) ** 2

# Monotonicity (all a>=1): a/(a+1)^2 strictly decreases, equivalently
# a(a+2)^2-(a+1)^3 = a^2+a-1 > 0.
for a in (1, 2, 3, 447555, 447556):
    assert a * (a + 2) ** 2 - (a + 1) ** 3 == a * a + a - 1 > 0
    assert Fr(a, (a + 1) ** 2) > Fr(a + 1, (a + 2) ** 2)
# Independent solve: 81(a+1)^2-36252160a = 81a^2-36251998a+81 > 0;
# larger root via integer sqrt of the discriminant.
Bq, Aq = 36251998, 81
Ddisc = Bq * Bq - 4 * Aq * 81
sq = isqrt(Ddisc)
assert sq * sq <= Ddisc < (sq + 1) * (sq + 1)
a0 = (Bq + sq) // (2 * Aq) + 1
assert letter_below(a0) and not letter_below(a0 - 1) and not letter_below(a0 - 2)
assert a0 == 447556, a0
L0, h0 = a0 * M0, (a0 + 1) * M0
assert (L0, h0) == (219302440, 219302930)
assert L0 >= 11857 and L0 < h0 < 2 * L0 and gcd(L0, h0) == M0
ratio0 = (Fr(196, 225) * Fr(68, h0)) ** 2 * 62500 * L0
assert ratio0 == Fr(16224871720960, 16224888728169) < 1
assert (Fr(196, 225) * Fr(68, h0 - M0)) ** 2 * 62500 * (L0 - M0) > 1
print(f"    NUMERIC-INT a0={a0} L0={L0} h0={h0} letter-gap^2*62500*L0={ratio0} (exact Fraction<1)")
ok("[D] a0=447556 minimal by integer quadratic solve; L0=219302440; fails at a0-1 (exact)")

# ---------------------------------------------------------------- [E]
gap10 = Fr(1, M0 * a0 * (a0 + 1))
Kscale = Fr(5 * (1 << 40) * h0 ** 4, 52500 * L0)  # n >= Kscale*u via X5(2) at B'>=h0
Kg = Kscale * gap10 * gap10
assert Kg >= 256
assert Kg / 36 >= Fr(4, 3)
assert gap10 / 2 <= Fr(1, 2)
assert 8 + Fr(4, 3) * (gap10 / 2) < 9
# (u+1)/u <= 4/3 for u>=3: 4/3-(u+1)/u = (u-3)/(3u) >= 0 (checked at u=3..6
# as instances of the displayed identity).
for u in (3, 4, 5, 6):
    assert Fr(4, 3) - Fr(u + 1, u) == Fr(u - 3, 3 * u) >= 0
print(f"    NUMERIC-INT K*gap10^2 at a0 = {Kg} (exact Fraction)")
ok("[E] lag-10 at a0: K*gap^2>=256, K*gap^2/36>=4/3, Bernstein denom<9 (exact)")

print("OK: all estar-audit checks passed")
