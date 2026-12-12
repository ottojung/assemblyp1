#!/usr/bin/env python3
"""Independent re-audit verifier for the repaired guard5 note (repairs R1-R4
and the Section 6.2 spliced-interval splice).

Repaired objects audited (not on this branch, cited by commit in the note):
docs/research/full-read-bl-guard5-506.md and
docs/research/verify_506_full_read_bl_guard5.py on
origin/research/506-s49-g5fix-20261212 (note 042034b6, verifier ccb5bf6e).

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.  The spliced
enumeration below is re-derived here (segment excesses over the 2a/9 resp.
2(a-1)/9 baselines) and validated against direct cyclic-string brute force;
it does not copy the shipped verifier's fluctuation functions.
"""
from fractions import Fraction as Fr


def ok(msg):
    print(f"[ok] {msg}")


# ---------------- [A] R1/R2: case-(iii) boundary and scale shift ----------------
# gap_full >= lambda^2 * W_block >= (196/225)*(1/(2L)) = 98/(225L) for primitive
# S in C_506 with L < h < 2L (guard4 Lemma 4.1: W_block >= 1/h).  Case (iii)
# threshold is 1/(250*sqrt(L)).  Squaring the (positive) comparison:
#   98/(225L) >= 1/(250*sqrt(L))  iff  (98/(225L))^2 >= 1/(250^2 * L).
assert Fr(14, 15) ** 2 == Fr(196, 225)
assert Fr(196, 225) * Fr(1, 2) == Fr(98, 225)
assert 225 ** 2 * 11856 <= 24500 ** 2 < 225 ** 2 * 11857
assert 24500 ** 2 // 225 ** 2 == 11856
for L_ in (11856, 11857):
    lhs = Fr(98, 225 * L_)
    assert (lhs * lhs >= Fr(1, 250 ** 2 * L_)) == (L_ <= 11856)
# Scale for the imported Psi_2(u+1) cases: guard4 needs 5*2^40*N*(2^{-(u+1)});
# N*(2^{-(u+1)}) <= 5*N*(2^-u) (monotonicity plus shift-2), and 2^48 >= 25*2^40.
assert 5 * 2 ** 40 * 5 == 25 * 2 ** 40
assert 2 ** 48 >= 25 * 2 ** 40
ok("[A] R2 boundary/scale: 225^2*11856<=24500^2<225^2*11857 (case (iii) holds "
   "at L=11856, fails at 11857 as a bound); 2^48>=25*2^40 (exact)")

# ---------------- [B] R3: Lemma 2.2 factors (direct bound and crude 62) ----------------
# Integer tensor N has diagonal 59 and off-diagonal -1, so one mode's output is
# a 4-term sum with absolute coefficients 59,1,1,1: triangle factor 62.
# Direct window-sum bound: after k modes an entry is a sum over the per-read
# windows (at most L of them, counting multiplicity) of products of k factors
# of absolute value at most 59, hence at most L*59^k; the crude triangle bound
# is L*62^k.  Final numerators |S_i| <= 59^9*L (direct) resp. 62^9*L (crude).
assert 59 + 1 + 1 + 1 == 62
assert (59 ** 9) ** 2 == 59 ** 18 and (62 ** 9) ** 2 == 62 ** 18
assert 59 ** 18 < 2 ** 107 and 62 ** 18 < 2 ** 108
assert (59 ** 18).bit_length() <= 107 and (62 ** 18).bit_length() <= 108
assert 4 ** 9 == 262144 and 4 ** 9 <= 23 * 11857
for L_ in range(18, 2001):
    assert L_ - 8 <= L_                       # full windows M = L-8
    assert -(-(L_ - 8) // 9) <= L_            # colour-0 windows m0 = ceil((L-8)/9)
ok("[B] R3 Lemma 2.2: triangle factor 62=59+1+1+1; 59^18<2^107 and "
   "62^18<2^108 (direct resp. crude additive bit constants, both O(1)); "
   "4^9<=23*11857 (exact)")

# ---------------- [C] R4: negation of the Theorem S3 disjunction ----------------
# Atoms: e9, estar, gapge (gap_full >= 1/(250 sqrt(L))), mi (MI at u+3),
# mif/mi0 (some differing w satisfies MI*_F resp. MI*_0).
# Definitional constraints: E* is a sub-class of E_9 with letter gap below the
# threshold (so gapge is false on E*); MI and MI* each require a differing
# coordinate/pattern, hence are false on E_9 where every gap is 0.
for bits in range(64):
    e9 = bool(bits & 1); estar = bool(bits & 2); gapge = bool(bits & 4)
    mi = bool(bits & 8); mif = bool(bits & 16); mi0 = bool(bits & 32)
    if estar and not e9:
        continue
    if estar and gapge:
        continue
    if e9 and (mi or mif or mi0):
        continue
    covered = (e9 and not estar) or ((not e9) and mi) or gapge or mif or mi0
    open_class = estar or ((not e9) and (not mi) and (not gapge)
                           and (not mif) and (not mi0))
    assert open_class == (not covered), bits
    # L <= 11856 regime: case (iii) always holds and E* is empty, so the
    # open class (with its L>=11857 qualifier removed) is empty there.
    if gapge and not estar:
        assert not open_class, bits
ok("[C] R4 open class: negation of (i)-(v) is exactly the Section 7.3 class "
   "on every constrained atom assignment; empty when gapge holds (L<=11856) (exact)")

# ---------------- [D] template: w* starts by direct cyclic brute force ----------------
QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACC'
        'ACAAAAACAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAA'
        'ACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAA'
        'CCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCC'
        'ACCACCAAAAACAAACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAA'
        'CCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCC'
        'ACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')
# Template data taken from the shipped verifier; length/site/offset asserts
# below fail loudly on any transcription slip.
assert len(QSTR) == 490, len(QSTR)
q1, q2 = 20, 37
assert QSTR[q1] == 'A' and QSTR[q2] == 'C'
Pl = list(QSTR); Pl[q1] = 'C'; Pl[q2] = 'A'; PSTR = ''.join(Pl)
assert PSTR[:8] == QSTR[:8]
wstar = 'AACCCCCAC'

def lin_offsets(block, nxt, pat):
    WW = block + nxt
    return [i for i in range(490) if WW[i:i + 9] == pat]

for nxt, tag in ((QSTR, 'Q'), (PSTR, 'P')):
    assert lin_offsets(QSTR, nxt, wstar) == [122, 208], tag
    assert lin_offsets(PSTR, nxt, wstar) == [18, 122, 208], tag
OQ, OP = [122, 208], [18, 122, 208]

def cyclic_starts(word, pat):
    WW = word + word[:len(pat) - 1]
    return [i for i in range(len(word)) if WW[i:i + 9] == pat]

def formula_starts_S(a):
    out = []
    for b in range(a):
        out += [490 * b + o for o in OQ]
    out += [490 * a + o for o in OP]
    return out

def formula_starts_g(a):
    out = []
    for b in range(a - 1):
        out += [490 * b + o for o in OQ]
    out += [490 * (a - 1) + o for o in OP]
    return out

brute_starts = {}
for a in range(2, 21):
    S_a = QSTR * a + PSTR
    g_a = QSTR * (a - 1) + PSTR
    cs = cyclic_starts(S_a, wstar)
    cg = cyclic_starts(g_a, wstar)
    assert cs == formula_starts_S(a), a
    assert cg == formula_starts_g(a), a
    brute_starts[(a, 'S')] = cs
    brute_starts[(a, 'g')] = cg
ok("[D] template: w* offsets Q=[122,208], P=[18,122,208] for either next "
   "block; cyclic brute starts match the block formula for a=2..20 (exact)")

# ---------------- [E] spliced counts by unwrapped distance; counterexample ----------------
# For clean start r (0<=r<H) and canonical occurrence s, the unwrapped
# representative in [r, r+H) is at distance d = (s-r) mod H.  Then
#   T(r)  = #{occ : d % 9 == 0}                 (spliced interval [r, r+H))
#   Nc0(r)= #{occ : d % 9 == 0, d < L-8}        (colour-0 starts in the read)
#   E(r)  = T(r) - Nc0(r)                        (excluded tail)
def spliced_values(starts, H, Lreads):
    Mloc = Lreads - 8
    tvals, nvals = [], []
    for r in range(H):
        cT = cN = 0
        for s0 in starts:
            d = (s0 - r) % H
            if d % 9 == 0:
                cT += 1
                if d < Mloc:
                    cN += 1
        tvals.append(cT); nvals.append(cN)
    return tvals, nvals

spliced_brute = {}
for a in range(2, 21):
    for tag, H_ in (('S', (a + 1) * 490), ('g', a * 490)):
        tv, nv = spliced_values(brute_starts[(a, tag)], H_, a * 490)
        if a <= 12:
            spliced_brute[(a, tag)] = (tv, nv)
        ev = [t_ - n_ for t_, n_ in zip(tv, nv)]
        assert min(ev) >= 0
        assert max(tv) - min(tv) <= 3, (a, tag)
        if tag == 'S':
            assert max(nv) - min(nv) <= 11 and max(ev) <= 7, (a, tag)
        else:
            assert max(nv) - min(nv) <= 4 and max(ev) <= 1, (a, tag)

# Exact counterexample to the canonical identity, S_2 at r=125 (phi=8).
starts2 = brute_starts[(2, 'S')]
t2, n2 = spliced_values(starts2, 3 * 490, 2 * 490)
tot8 = sum(1 for s0 in starts2 if s0 % 9 == 8)
E125 = t2[125] - n2[125]
assert 125 % 9 == 8 and n2[125] == 1 and tot8 == 1 and t2[125] == 2 and E125 == 1
assert tot8 - E125 == 0 != n2[125]
# Mechanism: canonical start 122 wraps to 1592 in [125, 1595); 1592%9 == 125%9
# although 122%9 == 5, because H % 9 == 3 shifts the residue.
assert 122 in starts2 and (122 + 1470) % 9 == 125 % 9 and 122 % 9 == 5
assert 1470 % 9 == 3 and 122 + 1470 - 125 >= 2 * 490 - 8
print("    COUNTEREXAMPLE (exact, spliced identity): S_2 r=125: Nc0=1, "
      "canonical total_8=1, spliced T=2, E=1; canonical-E=0 != 1")
ok("[E] spliced counterexample S_2,r=125 (Nc0=1, Tot_8=1, T=2, E=1) and "
   "brute ranges a=2..20: T<=3, Nc0<=11(S)/<=4(g), E_S<=7, E_g<=1 (exact, evidence)")

# ---------------- [F] segment residue-count formula ----------------
def seg_formula(start, length, target):
    return length // 9 + (1 if ((target - start) % 9) < (length % 9) else 0)

test_lengths = list(range(0, 131)) + [189, 190, 191, 999, 1000]
for length in test_lengths:
    for smod in range(9):
        start = 1000 + smod
        for target in range(9):
            brute = sum(1 for b in range(start, start + length) if b % 9 == target)
            assert brute == seg_formula(start, length, target), (length, smod, target)
ok("[F] segment formula floor(N/9)+extra: brute-validated for N<=130 and "
   "N in {189,190,191,999,1000}, all residues (exact)")

# ---------------- [G] parametric spliced fluctuation (own derivation) ----------------
# Rederivation.  490 = 4 (mod 9) and 4 is invertible mod 9 (inverse 7), so for
# fixed offset o each segment condition is b == t (mod 9) for a unique t.
# A segment of length N with start residue s0 contributes
#   count = N//9 + extra(N mod 9, s0, t),   and   count - N/9 = excess(N mod 9, s0, t)
# with excess = -(N mod 9)/9 + extra.  Summing the two Q-segments (low b<B with
# the +H representative, high b>B) the floors telescope to (total length)/9,
# leaving only residues mod 9 and the R-region flags o >= R for the current
# block.  Baselines: S_a 2a/9 (case B<a: segments total a-1 per offset, hence
# the -2/9 correction; case B=a: segments total a per offset), g_a 2(a-1)/9
# (case B<a-1: segments total a-2 per offset, hence -2/9; case B=a-1: a-1).
def inv4(x):
    return (7 * x) % 9

for x in range(9):
    assert (4 * inv4(x)) % 9 == x % 9

def excess(nmod, smod, target):
    return Fr(-nmod, 9) + (1 if ((target - smod) % 9) < nmod else 0)

def fluct_S(alpha, beta, rho, fq, fp, caseP):
    if not caseP:
        rmod = (4 * beta + rho) % 9
        hmod = (4 * ((alpha + 1) % 9)) % 9
        eta = (alpha - 1 - beta) % 9          # (a-B-1) mod 9
        fl = Fr(-2, 9)                        # baseline 2(a-1)/9 -> 2a/9
        for o in OP:                          # P block b=a > B: plain representative
            if (4 * alpha + o) % 9 == rmod:
                fl += 1
        for idx, o in enumerate(OQ):
            fl += excess(beta, 0, inv4((rmod - o - hmod) % 9))
            fl += excess(eta, (beta + 1) % 9, inv4((rmod - o) % 9))
            if fq[idx]:
                if (4 * beta + o) % 9 == rmod:
                    fl += 1
            elif (4 * beta + o + hmod) % 9 == rmod:
                fl += 1
        return fl
    rmod = (4 * alpha + rho) % 9              # B = a (the P block)
    hmod = (4 * ((alpha + 1) % 9)) % 9
    fl = Fr(0)
    for o in OQ:                              # all Q blocks are low (b < B)
        fl += excess(alpha, 0, inv4((rmod - o - hmod) % 9))
    for idx, o in enumerate(OP):
        if fp[idx]:
            if (4 * alpha + o) % 9 == rmod:
                fl += 1
        elif (4 * alpha + o + hmod) % 9 == rmod:
            fl += 1
    return fl

def fluct_G(alpha, beta, rho, fq, fp, caseP):
    am1 = (alpha - 1) % 9                     # (a-1) mod 9; P block index a-1
    hmod = (4 * alpha) % 9                    # H = 490a
    if not caseP:
        rmod = (4 * beta + rho) % 9
        eta = (alpha - 2 - beta) % 9          # (a-B-2) mod 9
        fl = Fr(-2, 9)                        # baseline 2(a-2)/9 -> 2(a-1)/9
        for o in OP:
            if (4 * am1 + o) % 9 == rmod:
                fl += 1
        for idx, o in enumerate(OQ):
            fl += excess(beta, 0, inv4((rmod - o - hmod) % 9))
            fl += excess(eta, (beta + 1) % 9, inv4((rmod - o) % 9))
            if fq[idx]:
                if (4 * beta + o) % 9 == rmod:
                    fl += 1
            elif (4 * beta + o + hmod) % 9 == rmod:
                fl += 1
        return fl
    rmod = (4 * am1 + rho) % 9                # B = a-1 (the P block)
    fl = Fr(0)
    for o in OQ:
        fl += excess(am1, 0, inv4((rmod - o - hmod) % 9))
    for idx, o in enumerate(OP):
        if fp[idx]:
            if (4 * am1 + o) % 9 == rmod:
                fl += 1
        elif (4 * am1 + o + hmod) % 9 == rmod:
            fl += 1
    return fl

# Validate the fluctuation formulas against brute T(r), a=2..12, all r.
for a in range(2, 13):
    for tag in ('S', 'g'):
        tv, _nv = spliced_brute[(a, tag)]
        H_ = (a + 1) * 490 if tag == 'S' else a * 490
        for r in range(H_):
            B_, R_ = divmod(r, 490)
            fq = [o >= R_ for o in OQ]
            fp = [o >= R_ for o in OP]
            if tag == 'S':
                fl = fluct_S(a % 9, B_ % 9, R_ % 9, fq, fp, B_ == a)
                assert Fr(tv[r]) - Fr(2 * a, 9) == fl, (a, tag, r)
            else:
                fl = fluct_G(a % 9, B_ % 9, R_ % 9, fq, fp, B_ == a - 1)
                assert Fr(tv[r]) - Fr(2 * (a - 1), 9) == fl, (a, tag, r)
ok("[G] own spliced fluctuation formulas match brute T(r) for a=2..12, "
   "both truths, all r (exact)")

# Finite superset enumeration: every (alpha, beta, rho) and every pair of
# R-region flag tuples that actually occur (Cartesian product is a superset
# of the pairs realised by a single R).  Per alpha the baseline is constant,
# so fluct range = T range for that alpha.
fq_opts = sorted(set(tuple(o >= R for o in OQ) for R in range(490)))
fp_opts = sorted(set(tuple(o >= R for o in OP) for R in range(490)))
assert len(fq_opts) == 3 and len(fp_opts) == 4
for alpha in range(9):
    valsS, valsG = [], []
    for beta in range(9):
        for rho in range(9):
            for fq in fq_opts:
                for fp in fp_opts:
                    valsS.append(fluct_S(alpha, beta, rho, fq, fp, False))
                    valsS.append(fluct_S(alpha, beta, rho, fq, fp, True))
                    valsG.append(fluct_G(alpha, beta, rho, fq, fp, False))
                    valsG.append(fluct_G(alpha, beta, rho, fq, fp, True))
    assert max(valsS) - min(valsS) <= 3, (alpha, max(valsS) - min(valsS))
    assert max(valsG) - min(valsG) <= 3, (alpha, max(valsG) - min(valsG))
ok("[G] spliced-T range <=3 for both truths, every a (own residue-superset "
   "enumeration over a mod 9, exact)")

# ---------------- [H] excluded tail (all a) and sigma_0^2 <= 5/L ----------------
for a in range(2, 501):
    assert (490 * (a + 1)) - (490 * a - 8) == 498     # tail length H-(L-8)
# An interval of 498 consecutive positions meets at most 3 blocks of length
# 490: checked over the offset mod 490 (the only freedom, by periodicity);
# meeting 4 blocks would contain two full interior blocks (>= 982 positions).
max_touch = 0
for t in range(490):
    touched = (t + 497) // 490 - t // 490 + 1
    max_touch = max(max_touch, touched)
assert max_touch <= 3 and 2 * 490 + 2 > 498
# At most one of the touched blocks is P (one P block per cycle, both truths
# for S_a); per-block occurrence counts are 2 (Q) and 3 (P) from [D].
for nblocks in range(0, max_touch + 1):
    for hasP in (False, True):
        if hasP and nblocks == 0:
            continue
        cnt = (3 + 2 * (nblocks - 1)) if hasP else 2 * nblocks
        assert cnt <= 7
ok("[H] excluded tail: length 498 all a, touches <=3 blocks, <=1 P, so "
   "E(r)<=7<=8 and range(E)<=7 for every a (exact)")

# Nc0 = T - E, so range(Nc0) <= range(T) + range(E) <= 3 + 7 = 10 <= 11 <= 12.
assert 3 + 7 <= 11 <= 12
# f_{w*} under S_a: (2a+3)/(490(a+1)) <= 1/210 iff 70a >= 140 iff a >= 2.
for a in range(2, 501):
    assert 210 * (2 * a + 3) <= 490 * (a + 1)
# Colour-0 conditional part: ((17/10)(1/210) + 3/50)/m0 = (143/2100)/m0 <= 1/L.
# Using m0 >= (L-8)/9 this is 1287/(2100(L-8)) <= 1/L iff 16800 <= 813L.
assert Fr(17, 10) * Fr(1, 210) + Fr(3, 50) == Fr(143, 2100)
assert 813 * 980 >= 16800
# Mean part: Var(Nc0/m0) <= (range/2)^2/m0^2 <= 36/m0^2 <= 4/L for L >= 980,
# i.e. 4(L-8)^2 - 2916L = 4L^2 - 2980L + 256 >= 0; positive at 980, vertex < 980.
assert 4 * 980 * 980 - 2980 * 980 + 256 > 0
assert 2980 < 8 * 980
ok("[H] spliced bound: Nc0 range <=10<=11<=12 under S_a, all a; "
   "sigma_0^2 <= 1/L + 4/L = 5/L <= 20/L for L>=980 (exact)")

print("OK: all guard5 re-audit checks passed")
