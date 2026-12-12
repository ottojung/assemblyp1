#!/usr/bin/env python3
"""Finite verifier for docs/research/full-read-bl-guard3-506.md (#506 guard3).

Standard library only; exact Fraction/integer arithmetic in every decision.
Decimal printouts are labelled NUMERIC. No randomness, no Monte Carlo.
"""
from collections import Counter
from fractions import Fraction

def ok(msg):
    print("[ok] " + msg)

# ---------- [A] channel and elementary constants ----------
K = {(a, a): Fraction(19, 20) for a in range(4)}
for a in range(4):
    for b in range(4):
        if a != b:
            K[(a, b)] = Fraction(1, 60)
assert all(sum(K[(a, b)] for b in range(4)) == 1 for a in range(4))
ok("K rows sum to 1")

Mt = [[59 if a == b else -1 for b in range(4)] for a in range(4)]  # 56*M
for a in range(4):
    for c in range(4):
        s = sum(K[(a, y)] * Mt[c][y] for y in range(4))
        assert s == (56 if a == c else 0)
ok("sum_y K(a,y)*Mtilde(c,y) = 56*[a=c]  (M = K^{-1}, Mtilde = 56M)")

EM2_match = sum(K[(0, y)] * Fraction(Mt[0][y], 56) ** 2 for y in range(4))
EM2_mis = sum(K[(1, y)] * Fraction(Mt[0][y], 56) ** 2 for y in range(4))
assert EM2_match == Fraction(3307, 3136), EM2_match
assert EM2_mis == Fraction(59, 3136), EM2_mis
ok("E[M^2|match] = 3307/3136, E[M^2|mismatch] = 59/3136 (exact)")

alpha = Fraction(59, 56)
assert alpha ** 9 < Fraction(17, 10)
assert alpha ** 18 < 3
assert alpha ** 32 < 6
ok("alpha^9 < 17/10, alpha^18 < 3, alpha^32 < 6 (exact integers)")

lam = Fraction(14, 15)
assert lam ** 9 > Fraction(1, 2)
assert lam ** 16 > Fraction(33, 100)
assert lam ** 32 > Fraction(1, 10)
ok("lambda^9 > 1/2, lambda^16 > 33/100, lambda^32 > 1/10 (exact)")

# e bounds: partial sum to j=12 plus geometric tail (1/13!)/(1-1/14) bound
import math
partial = sum(Fraction(1, math.factorial(j)) for j in range(13))
tail = Fraction(1, math.factorial(13)) * Fraction(14, 13)
assert Fraction(27, 10) < partial
assert partial + tail < Fraction(14, 5)
ok("2.7 < e < 2.8 (exact partial sum + geometric tail)")

# ln 2 bracket via 2*atanh(1/3) series
def ln2_bracket(terms=25):
    s = Fraction(0)
    for j in range(terms):
        s += Fraction(1, 3 ** (2 * j + 1) * (2 * j + 1))
    s *= 2
    # tail <= 2 * (1/3)^(2t+1)/(2t+1) * 1/(1-1/9)
    tail = 2 * Fraction(1, 3 ** (2 * terms + 1) * (2 * terms + 1)) * Fraction(9, 8)
    return s, s + tail

lo, hi = ln2_bracket()
assert Fraction(693147, 1000000) < lo and hi < Fraction(693148, 1000000)
assert lo * Fraction(73, 50) > 1  # 1/ln2 < 73/50
ok("ln2 in (0.693147, 0.693148); 1/ln2 < 73/50 (exact atanh series)")

# ln(2L)/L <= 1 pieces: 2L <= e^L via (2.7)^L >= 2L, ratio argument spot-checked
assert Fraction(27, 10) ** 2 >= 4
for L in range(2, 501):
    assert Fraction(27, 10) ** L >= 2 * L
ok("(27/10)^L >= 2L for L=2..500 (exact; ratio 2.7L/(L+1)>1 extends it)")

# ---------- [B] the exceptional pair E9: L=400, h=600 ----------
def runs_word(spec):
    return ''.join(ch * n for ch, n in spec)

S = runs_word([('A', 150), ('C', 120), ('A', 80), ('C', 110), ('A', 70), ('C', 70)])
T = runs_word([('A', 80), ('C', 120), ('A', 120), ('C', 80)])
assert len(S) == 600 and len(T) == 400
ok("E9 pair lengths: |S| = 600 = 3L/2, |T| = L = 400")

def rotations_distinct(w):
    n = len(w)
    return len({w[i:] + w[:i] for i in range(n)}) == n

assert rotations_distinct(T)
ok("T primitive (400 distinct rotations)")

def cyclic_kmers(w, k):
    n = len(w)
    b = w.encode()
    ext = b + b[:k - 1]
    return Counter(ext[i:i + k] for i in range(n))

mers399 = cyclic_kmers(S, 399)
assert len(mers399) == 600 and set(mers399.values()) == {1}
ok("S: all 600 cyclic 399-mers distinct => singleton L-fibre, S in C506")

# T primitive => own-length fibre singleton automatic at h=L; S primitive:
assert rotations_distinct(S)
ok("S primitive (600 distinct rotations)")

for j in range(1, 72):
    cs = cyclic_kmers(S, j)
    ct = cyclic_kmers(T, j)
    keys = set(cs) | set(ct)
    assert all(cs.get(w, 0) * 400 == ct.get(w, 0) * 600 for w in keys), j
ok("orders 1..71: c_j(S)*L == c_j(T)*h for every window (exact)")

cs72 = cyclic_kmers(S, 72)
ct72 = cyclic_kmers(T, 72)
w72 = b'A' + b'C' * 70 + b'A'
assert cs72.get(w72, 0) == 1 and ct72.get(w72, 0) == 0
ok("order 72: c(A C^70 A) is 1 in S, 0 in T (first difference)")

# UM (order 1) already included above; print population values
fA_S = Fraction(S.count('A'), 600)
fA_T = Fraction(T.count('A'), 400)
assert fA_S == fA_T
print("    NUMERIC f_A(S) = f_A(T) = %.4f" % float(fA_T))

# ---------- [C] Psi_9 constants ----------
LAM = 10 ** 4        # linear-9 threshold multiplier
LAM1 = 256           # UM threshold multiplier
C_G = 10 ** 6        # completeness constant
C0 = 2 ** 40         # soundness constant (main regime)
C0s = 2 ** 44        # small-L variant
SIG9 = 200           # Var(T_{r,w}) <= SIG9*(f+1/L)  (note derivation)
SIG1 = Fraction(3, 10)  # completeness-only: Var(count_a) <= SIG1*L when h=L (clean count deterministic)

# completeness denom: (2*A9/3)*sqrt(2*LAM/C_G) <= 1  (A9 <= 17/10)
lhs = Fraction(34, 30) ** 2 * Fraction(2 * LAM, C_G)
assert lhs <= 1
ok("Psi9 completeness: Bernstein linear term <= (f+1/L) (exact)")

expo_coef = Fraction(LAM, 2 * SIG9 + 1)
assert expo_coef >= 24
ok("Psi9 completeness exponent >= 24*(u+B_w); union over supp(g) <= 2^-u")

# REPAIRED (audit b6abac8c, F1): X5(2) gives n >= C0*L^3*u/52500 at B>=L
# (B^4/L >= L^3), NOT L^4.  With the crude phi <= 3u bound,
# tau_w^2 <= LAM*3*52500/(C0*L^3) and (gap/2)^2 >= 1/(64*L^4), so
# tau_w < gap/2 needs LAM*3*52500*64*L < C0 (factor L included).
assert LAM * 3 * 52500 * 64 * 10 < C0
assert LAM * 3 * 52500 * 64 * 11 > C0
assert Fraction(LAM * 3 * 52500 * 64 * 18, C0) == Fraction(221484375, 134217728)
ok("Psi9 crude soundness margin FAILS for L>=11 (factor L; ratio at L=18 exact)")

# sharp small-count sufficient condition (Lemma 3.2 gcd form, Sec. 3.4):
# tau_w < gap_w/2 follows from 16*LAM*52500*(c+1)*(u+B_w) < C0*u*d^2,
# c = c9(w;g), d = gcd(L,h).  At c=1, d=2, u=3 this is B_w <= 782.
assert 16 * LAM * 52500 * 2 * (3 + 782) < C0 * 3 * 4
assert 16 * LAM * 52500 * 2 * (3 + 783) > C0 * 3 * 4
# Bernstein-exponent part (E) for c <= 1000, d >= 1 (Sec. 3.4 crude bounds):
# C0*d^2 >= 1680000*(400*(c+2)+1) suffices; check the endpoint c=1000, d=1.
assert C0 >= 1680000 * (400 * 1002 + 1)
ok("sharp MI: (T) threshold B_w<=782 at c=1,d=2,u=3; (E) holds for c<=1000 (exact)")

# soundness UM threshold part: tau1^2 <= LAM1*52500/(C0 L^4) < (7/(60 L^2))^2
# (the L cancels here: tau1^2 = LAM1*u/(nL), n >= C0*L^3*u/52500)
assert LAM1 * 52500 * 3600 < 49 * C0
ok("Psi soundness (UM tau): tau_1 < gap/2 at C0 = 2^40 (exact)")

# UM exponent with the corrected universal variance bound Var(X_a/L) <= 1/4
# (Lemma 3.1 repaired, block [I]): exponent >= 294*C0*u/(945000000*L).
# Sufficient for exponent >= (u+1)*ln2 (ln2 < 73/50) when L <= 100000, u>=3
# (u/(u+1) is increasing, worst case u=3; exact check at L=100000, u=3 plus
# the displayed monotonicity in the note).
assert Fraction(294 * C0 * 3, 945000000 * 100000) >= Fraction(4 * 73, 50)
ok("UM exponent (corrected Var<=1/4): sufficient for L<=100000, u>=3 (exact)")

# UM completeness exponent: LAM1/(2*SIG1 + small) >= (u+2)ln2 coefficient
assert Fraction(LAM1, 1) / (2 * SIG1 + Fraction(1, 10)) > 100
ok("Psi UM completeness exponent >= 100u (exact)")

# phi <= 3u pieces: 2/e <= 20/27 ; (73/50)*(20/27+1) + 3/2 <= 9/2
assert Fraction(73, 50) * (Fraction(20, 27) + 1) + Fraction(3, 2) <= Fraction(9, 2)
ok("phi bound: (f+1/L)(u+B_w) <= 3u for u>=3 (exact pieces)")

# gate absorbs the 4^9 tensor sweep: 36*4^9 <= C_G * 18^2 * 3 <= nL at gate
assert 36 * 4 ** 9 <= C_G * 18 * 18 * 3
ok("gate: 4^9 sweep absorbed at n >= C_G L(u+lnL), L>=18 (exact)")

# small-L variant: the crude phi<=3u check FAILS from L=8 once the factor L
# from n >= C0s*L^3*u/52500 is included (audit F1) ...
LAMs = 10 ** 5
assert LAMs * 3 * 52500 * 160000 * 7 < 1089 * C0s   # (33/400)^2 = 1089/160000
assert LAMs * 3 * 52500 * 160000 * 8 > 1089 * C0s
assert lam ** 16 > Fraction(33, 100)
ok("small-L crude margin FAILS from L=8 (factor L, exact)")

# ... but the sharp bound rescues it: F_w = 1/L on supp_{L-1}(g), so
# (F_w+1/L)(u+B_w) = (2/L)(u+B_w) and the factor L cancels.  Clean gap
# >= 1/(2L^2) (half >= 1/(4L^2)): tau < gap/2 iff
# LAMs*2*52500*(u+B_w)*16 < C0s*u.  B_w = ceil(log2(2L)) <= 6 for L<=17;
# worst case u=3 ((u+B_w)/u decreasing in u).  Loop over all L=2..17.
def ceil_log2(x):
    return (x - 1).bit_length()
for L in range(2, 18):
    Bw = ceil_log2(2 * L)
    assert LAMs * 2 * 52500 * (3 + Bw) * 16 < C0s * 3
    # lambda-form gap/2 >= 33/(400 L^2) (audit form) also holds, factor ~9 weaker:
    assert LAMs * 2 * 52500 * (3 + Bw) * 160000 < 1089 * C0s * 3
assert alpha ** 16 < 3
ok("small-L sharp Psi_{L-1}: tau < gap/2 for all L=2..17 at C0s=2^44 (exact loop)")
# small-L soundness Bernstein exponent >= 1000u (Sec. 3.3 crude denominators):
# exponent >= C0s*u/(52500*16*13*L) >= 1000u for L<=17.
assert C0s >= 52500 * 16 * 13 * 17 * 1000
assert Fraction(LAMs * 2, 18) >= 10000  # completeness exponent coeff (Sec. 3.3)
ok("small-L exponents: completeness coeff>=10000, soundness >=1000u (exact)")

# (3307/3136)^16 < 3 (variance ingredient for k<=16)
assert Fraction(3307, 3136) ** 16 < 3
assert Fraction(3307, 3136) ** 9 < Fraction(17, 10)
assert 3 * Fraction(59, 3136) < Fraction(3, 50)
ok("(3307/3136)^9 < 17/10, ^16 < 3; 3*59/3136 < 3/50 (exact)")

# UM completeness variance ingredient (h=L only): noise var <= 19L/400.
# (The former 49/225 hypergeometric term is FALSE for arbitrary h: block [I].)
assert Fraction(19, 400) <= Fraction(3, 10)
ok("UM completeness noise var: 19/400 <= 3/10 (exact; h=L only)")

# packet-form constant (REPAIRED, audit F2): X2'(c) shift s'=u-t in [2,3)
# gives 5^{ceil(s'/2)} = 25, not 5.  C = 10^15 >= max(25*C0, 2*10^8*C_G).
assert 25 * C0 < 10 ** 15 and 2 * 10 ** 8 * C_G < 10 ** 15
ok("packet constant C = 10^15 dominates 25*C0 and 2*10^8*C_G (exact)")

# growing-order scaling ratio: (3307/3136)*(15/14)^2 > 121/100
assert Fraction(3307, 3136) * Fraction(15, 14) ** 2 > Fraction(121, 100)
ok("(3307/3136)*(15/14)^2 > 121/100 (exact; Sec. 6.2 ratio)")

# ---------- [D] fixed-k family instance, k=3 ----------
S3 = runs_word([('A', 4), ('C', 4), ('A', 5), ('C', 6), ('A', 6), ('C', 8)])
T3 = runs_word([('A', 4), ('C', 4), ('A', 6), ('C', 8)])
assert len(S3) == 33 and len(T3) == 22
for j in range(1, 4):
    cs = cyclic_kmers(S3, j)
    ct = cyclic_kmers(T3, j)
    assert all(cs.get(w, 0) * 22 == ct.get(w, 0) * 33 for w in set(cs) | set(ct)), j
ok("k=3 instance: orders 1..3 equal (L=22, h=33) (exact)")

mers21 = cyclic_kmers(S3, 21)
assert len(mers21) == 33 and set(mers21.values()) == {1}
assert rotations_distinct(S3) and rotations_distinct(T3)
ok("k=3 instance: S primitive, all 21-mers distinct; T primitive")

# ---------- [E] second-moment evidence (finite, exact) ----------
def clean_A9_counts(w, L=400):
    h = len(w)
    ext = w + w
    out = []
    A9 = 'A' * 9
    for r in range(h):
        read = ext[r:r + L]
        out.append(sum(1 for x in range(L - 8) if read[x:x + 9] == A9))
    return out

for name, w in [('S', S), ('T', T)]:
    cs_ = clean_A9_counts(w)
    n_ = len(cs_)
    mean = Fraction(sum(cs_), n_)
    var = Fraction(sum(c * c for c in cs_), n_) - mean * mean
    print("    NUMERIC clean A9-count var under %s = %.6f (mean %.6f)" % (name, float(var), float(mean)))
    if name == 'S':
        varS = var
    else:
        varT = var
assert varS != varT
ok("clean A9-count variances differ exactly (second-moment evidence only)")

# ---------- [G] gap-growth route fails (Sec. 3.4): A^mC^m vs A^{m+1}C^{m+1} ----------
# Order-1 equal (p_A=1/2), F_{A9} -> 1/2, yet the A9 numerator is the constant
# 16 for every m>=9 (proved by counting in the note; instances rechecked here).
for m in (9, 50, 200):
    Ls, hs = 2 * m, 2 * m + 2
    gf = 'A' * m + 'C' * m
    Sf = 'A' * (m + 1) + 'C' * (m + 1)
    assert len(gf) == Ls and len(Sf) == hs
    assert rotations_distinct(gf)
    mers = cyclic_kmers(Sf, Ls - 1)  # (L-1)-mers distinct => Sf in C506(L)
    assert len(mers) == hs and set(mers.values()) == {1}
    assert Sf.count('A') * Ls == gf.count('A') * hs  # order-1 equality
    cg9 = cyclic_kmers(gf, 9)[b'A' * 9]
    cs9 = cyclic_kmers(Sf, 9)[b'A' * 9]
    assert cg9 == m - 8 and cs9 == m - 7
    assert abs(Ls * cs9 - hs * cg9) == 16  # numerator constant, gap = 16/(Lh)
ok("gap-growth family m=9,50,200: order-1 equal, F_A9->1/2, numerator 16 (exact)")
# The tau_upper^2/(gap/2)^2 ratio (n at the X5(2) lower-bound scale, u=3)
# grows linearly in m and exceeds 1 at m=100000 (pure integer arithmetic;
# the word family exists for every m by the counting proof in Sec. 3.4).
for m, expect_gt in ((9, False), (200, False), (100000, True)):
    Ls, hs = 2 * m, 2 * m + 2
    Bw = ceil_log2(2 * Ls)
    # tau^2 = LAM*(F+1/L)*(u+B)*52500/(C0*L^3*u), F+1/L = (m-7)/(2m) = (m-7)/Ls
    tau2 = Fraction(LAM * (m - 7) * (3 + Bw) * 52500, Ls * C0 * Ls ** 3 * 3)
    gap = Fraction(16, Ls * hs)
    ratio = tau2 / (gap / 2) ** 2
    assert (ratio > 1) == expect_gt, (m, float(ratio))
    if m == 200:
        print("    NUMERIC gap-growth family ratio at m=200 = %.6f" % float(ratio))
ok("gap-growth ratio exceeds 1 at m=100000 (exact); no F_w-growing gap lemma")

# ---------- [H] alternating-defect family (Sec. 3.4): arc variance Theta(1/L) ----------
# S = (AC)^{m+1} with positions 1,2 swapped (one AA and one CC adjacency,
# counts preserved).  Omitted-pair (h-L=2) A-counts: 2 once, 0 once, 1
# elsewhere => Var_arc = 2/h exactly.
for m in (50, 200):
    base = list('AC' * (m + 1))
    base[1], base[2] = base[2], base[1]
    Sw = ''.join(base)
    hh = len(Sw)
    assert Sw.count('A') == m + 1 and hh == 2 * m + 2
    assert rotations_distinct(Sw)
    mers = cyclic_kmers(Sw, hh - 2)  # (L-1)-mers, L = hh-2
    assert len(mers) == hh and set(mers.values()) == {1}
    ext = Sw + Sw
    arc_counts = [ext[i:i + hh - 2].count('A') for i in range(hh)]
    mean = Fraction(sum(arc_counts), hh)
    var = Fraction(sum(c * c for c in arc_counts), hh) - mean * mean
    assert var == Fraction(2, hh)
    print("    NUMERIC alt-defect arc var at h=%d = %.6f (2/h)" % (hh, float(var)))
ok("alt-defect family: S in C506(L), order-1 p=1/2, Var_arc = 2/h (exact)")

# ---------- [I] Lemma 3.1 UM variance bound is false for arbitrary h ----------
# Clean-window counts are ARC counts (contiguous), not hypergeometric samples.
# Counterexample word (arbitrary truth): A^300 C^300, L=400.
wI = 'A' * 300 + 'C' * 300
extI = wI + wI
countsI = [extI[i:i + 400].count('A') for i in range(600)]
meanI = Fraction(sum(countsI), 600)
varI = Fraction(sum(c * c for c in countsI), 600) - meanI * meanI
assert varI > Fraction(400, 4)  # exceeds the claimed hypergeometric bound L/4
assert Fraction(196, 225) * varI > Fraction(3 * 400, 10)  # Var(X_A) > 3L/10
print("    NUMERIC arc-count var (A^300C^300, L=400) = %.6f" % float(varI))
ok("Lemma3.1 UM bound false for arbitrary h (exact counterexample); h=L case unaffected")

# ---------- [F] composition bookkeeping ----------
assert 125 * C0 < 2 ** 4148
assert C0s < 2 ** 4148
assert 2 ** 4148 < 2 ** 4149
ok("125*2^40 < 2^4148 < 2^4149 (composition constants untouched)")

print("OK: all guard3 checks passed")
