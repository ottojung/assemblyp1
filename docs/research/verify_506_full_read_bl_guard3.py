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
SIG1 = Fraction(3, 10)  # Var(count_a) <= SIG1*L ; Var(xbar) <= SIG1/(nL)

# completeness denom: (2*A9/3)*sqrt(2*LAM/C_G) <= 1  (A9 <= 17/10)
lhs = Fraction(34, 30) ** 2 * Fraction(2 * LAM, C_G)
assert lhs <= 1
ok("Psi9 completeness: Bernstein linear term <= (f+1/L) (exact)")

expo_coef = Fraction(LAM, 2 * SIG9 + 1)
assert expo_coef >= 24
ok("Psi9 completeness exponent >= 24*(u+B_w); union over supp(g) <= 2^-u")

# soundness linear-9: tau^2 <= LAM*3*52500/(C0 L^4) < (1/(8 L^2))^2 = 1/(64 L^4)
assert LAM * 3 * 52500 * 64 < C0
ok("Psi9 soundness: tau_w < gap/2 at C0 = 2^40 (exact)")

# soundness UM: tau1^2 <= LAM1*52500/(C0 L^4) < (7/(60 L^2))^2
assert LAM1 * 52500 * 3600 < 49 * C0
ok("Psi soundness (UM): tau_1 < gap/2 at C0 = 2^40 (exact)")

# UM completeness exponent: LAM1/(2*SIG1 + small) >= (u+2)ln2 coefficient
assert Fraction(LAM1, 1) / (2 * SIG1 + Fraction(1, 10)) > 100
ok("Psi UM completeness exponent >= 100u (exact)")

# phi <= 3u pieces: 2/e <= 20/27 ; (73/50)*(20/27+1) + 3/2 <= 9/2
assert Fraction(73, 50) * (Fraction(20, 27) + 1) + Fraction(3, 2) <= Fraction(9, 2)
ok("phi bound: (f+1/L)(u+B_w) <= 3u for u>=3 (exact pieces)")

# gate absorbs the 4^9 tensor sweep: 36*4^9 <= C_G * 18^2 * 3 <= nL at gate
assert 36 * 4 ** 9 <= C_G * 18 * 18 * 3
ok("gate: 4^9 sweep absorbed at n >= C_G L(u+lnL), L>=18 (exact)")

# small-L variant soundness: LAMs*3*52500/C0s < (lambda^16/4)^2, lambda^16 > 33/100
LAMs = 10 ** 5
assert LAMs * 3 * 52500 * 160000 < 1089 * C0s  # (33/400)^2 = 1089/160000
assert lam ** 16 > Fraction(33, 100)
ok("small-L Psi_{L-1}: tau < gap/2 at C0 = 2^44 (exact)")

# (3307/3136)^16 < 3 (variance ingredient for k<=16)
assert Fraction(3307, 3136) ** 16 < 3
assert Fraction(3307, 3136) ** 9 < Fraction(17, 10)
assert 3 * Fraction(59, 3136) < Fraction(3, 50)
ok("(3307/3136)^9 < 17/10, ^16 < 3; 3*59/3136 < 3/50 (exact)")

# UM variance ingredient: 19/400 + 49/225 <= 3/10
assert Fraction(19, 400) + Fraction(49, 225) <= Fraction(3, 10)
ok("UM variance: 19/400 + 49/225 <= 3/10 (exact)")

# packet-form constant: C = 10^15 >= max(5*C0, 2*10^8*C_G)
assert 5 * C0 < 10 ** 15 and 2 * 10 ** 8 * C_G < 10 ** 15
ok("packet constant C = 10^15 dominates 5*C0 and 2*10^8*C_G (exact)")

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

# ---------- [F] composition bookkeeping ----------
assert 125 * C0 < 2 ** 4148
assert C0s < 2 ** 4148
assert 2 ** 4148 < 2 ** 4149
ok("125*2^40 < 2^4148 < 2^4149 (composition constants untouched)")

print("OK: all guard3 checks passed")
