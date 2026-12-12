#!/usr/bin/env python3
"""Exact verifier for the R_W residual note (issue #506, milestone 2).

Standard library and fractions.Fraction only; no randomness, no floats in
any decision.  Checks the finite template inputs and the exact rational
inequalities used in full-read-bl-rw-506.md.  The all-a statements are the
proofs in that note; brute-force instances at a=3,4 are finite evidence
that the block-attribution formulas and decoder hypotheses hold.
"""
from fractions import Fraction
from math import gcd

# --------------------------------------------------------------------------
# [A] Channel constants and the ln 2 bracket.
# K: diag 19/20, off 1/60.  M = K^{-1}: diag 59/56, off -1/56.
K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)] for i in range(4)]
Minv = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)] for i in range(4)]
for i in range(4):
    for j in range(4):
        assert sum(K[i][t] * Minv[t][j] for t in range(4)) == (1 if i == j else 0)
lam = Fraction(14, 15)
assert lam * lam == Fraction(196, 225)
# E[M(a,Y)^2 | clean = alpha] by enumeration over Y letters.
def e_sq(a, alpha):
    tot = Fraction(0)
    for y in range(4):
        p = Fraction(19, 20) if y == alpha else Fraction(1, 60)
        mv = Fraction(59, 56) if y == a else Fraction(-1, 56)
        tot += p * mv * mv
    return tot
assert e_sq(0, 0) == Fraction(3307, 3136)
assert e_sq(0, 1) == Fraction(59, 3136)
assert Fraction(3481, 3136) - Fraction(-59, 3136) < 2          # lag-product range
assert Fraction(3307, 3136) ** 2 < 4                            # Var(xi) < 4 bound input

def ln2_bracket(nterms=14):
    # ln 2 = 2 * sum_{k>=0} 1/((2k+1) 3^{2k+1})  (atanh(1/3) series).
    s = sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(nterms))
    # tail: sum_{k>=nterms} <= 1/(2*nterms+1) * (1/3)^{2*nterms+1} / (1-1/9)
    tail = Fraction(1, (2 * nterms + 1)) * Fraction(1, 3) ** (2 * nterms + 1) * Fraction(9, 8)
    return 2 * s, 2 * (s + tail)

lo2, hi2 = ln2_bracket()
assert Fraction(69, 100) < lo2 and hi2 < Fraction(7, 10), (lo2, hi2)
assert 8750 * Fraction(7, 10) == 6125                            # K0 <= 6125 input
print("[ok] [A] KM=I, lambda^2=196/225, E[M^2]={3307,59}/3136, lag range<2, "
      "69/100<ln2<7/10 by atanh(1/3) series with geometric tail (exact)")

# --------------------------------------------------------------------------
# Template: Q length 96 over {A,C} (encoded 0/1, embedded in ACGT as 0/1),
# P swaps the sites 49 (A->C) and 51 (C->A).  Marker K0 = Q[0:24].
QSTR = ("ACACACACCCACCACAACCCACCCACCAACAACACACACCCAACCACCCAACAACAAAACACCC"
        "AACCAACCCACCACACCCCACCCAAACACAAC")
assert len(QSTR) == 96
Q = [0 if c == "A" else 1 for c in QSTR]
M = 96
Q1, Q2, D = 49, 51, 2
assert Q[Q1] == 0 and Q[Q2] == 1
P = Q[:]
P[Q1], P[Q2] = 1, 0
assert [i for i in range(M) if Q[i] != P[i]] == [Q1, Q2]
assert sum(Q) == sum(P) == 53                                  # same letter counts
def tostr(X):
    return "".join("AC"[x] for x in X)
K0 = QSTR[0:24]
assert all(not (0 <= q < 24) for q in (Q1, Q2))                # marker avoids sites
for nm, W in (("QQ", QSTR + QSTR), ("QP", QSTR + tostr(P)), ("PQ", tostr(P) + QSTR)):
    occ = [i for i in range(len(W) - 23) if W[i:i + 24] == K0]
    assert occ == [0, 96], (nm, occ)
print("[ok] [B] template: M=96, sites 49/51 swapped A<->C, counts equal (53 C), "
      "diffs exactly {49,51}, marker Q[0:24] occurs in QQ/QP/PQ exactly at 0,96 (exact)")

# --------------------------------------------------------------------------
# [C] Block-attribution finite inputs over the 4-letter alphabet.
# A_XY(r): sum over o<M-r of e_{(X[o],Y[o+r])};  B_XY(r): sum over o>=M-r
# of e_{(X[o],Y[o+r-M])} (zero matrix for r=0).  Matrices are 4x4.
def zmat():
    return [[0] * 4 for _ in range(4)]
def madd(*ms):
    return [[sum(m[i][j] for m in ms) for j in range(4)] for i in range(4)]
def msub(a, b):
    return [[a[i][j] - b[i][j] for j in range(4)] for i in range(4)]
def mscale(c, m):
    return [[c * m[i][j] for j in range(4)] for i in range(4)]
def AB(X, Y, r):
    A = zmat(); B = zmat()
    for o in range(M - r):
        A[X[o]][Y[o + r]] += 1
    for o in range(M - r, M):
        B[X[o]][Y[o + r - M]] += 1
    return A, B

SP = {}
for r in range(M):
    Aqq, Bqq = AB(Q, Q, r)
    App, Bpp = AB(P, P, r)
    Aqp, Bqp = AB(Q, P, r)
    Apq, Bpq = AB(P, Q, r)
    sp_int = madd(msub(madd(Aqp, Apq), mscale(2, Aqq)),
                  msub(madd(Bqp, Bpq), mscale(2, Bqq)))
    sp_edge = madd(msub(madd(Aqp, Apq), mscale(2, Aqq)), msub(Bpp, Bqq))
    sp_g0 = madd(msub(App, Aqq), msub(madd(Bqp, Bpq), mscale(2, Bqq)))
    Dmat = msub(madd(Aqp, Apq), madd(App, Aqq))
    SP[r] = (sp_int, sp_edge, sp_g0, Dmat)

Emat = zmat()
Emat[0][0] = 1; Emat[0][1] = -1; Emat[1][0] = -1; Emat[1][1] = 1
for r in range(1, M):
    if r != D:
        assert SP[r][3] == zmat(), r
assert SP[D][3] == Emat and SP[D][2] == Emat                   # D(2)=Sp_g0(2)=E
maxabs = {}
for idx, nm in ((0, "Sp_int"), (1, "Sp_edge")):
    maxabs[nm] = max(abs(SP[r][idx][i][j]) for r in range(M) for i in range(4) for j in range(4))
maxabs["Sp_g0"] = max(abs(SP[r][2][i][j]) for r in range(1, M) for i in range(4) for j in range(4))
assert maxabs == {"Sp_int": 2, "Sp_edge": 2, "Sp_g0": 2}, maxabs
print("[ok] [C] attribution inputs: D(r)=0 for 1<=r<96, r!=2; D(2)=Sp_g0(2)="
      "[[1,-1],[-1,1]] on (A,C); max|Sp_int|=max|Sp_edge|=max|Sp_g0|=2 (exact)")

# Predicted K matrices at block count a, per the proved case split.
def predicted_K(a, s):
    J, r = divmod(s, M)
    sp_int, sp_edge, sp_g0, Dmat = SP[r]
    if J == 0:
        return madd(mscale(a, Dmat), mscale(-1, sp_g0))
    if J <= a - 2:
        return mscale(-1, sp_int)
    return mscale(-1, sp_edge)

def brute_K(a, s):
    S = Q * a + P
    g = Q * (a - 1) + P
    h, L, g0 = len(S), len(g), len(S) - len(g)
    CS = zmat(); Cg = zmat()
    for i, ch in enumerate(S):
        CS[ch][S[(i + g0 + s) % h]] += 1
    for i, ch in enumerate(g):
        Cg[ch][g[(i + s) % L]] += 1
    return [[a * CS[i][j] - (a + 1) * Cg[i][j] for j in range(4)] for i in range(4)]

for a in (3, 4):
    for s in range(1, a * M):
        assert predicted_K(a, s) == brute_K(a, s), (a, s)
print("[ok] [C2] block-attribution formulas == brute-force K for every lag at a=3,4 (exact)")

# --------------------------------------------------------------------------
# [D] Brute instances a=3,4: order-1 equal, all |Delta|<1/h, distinct
# (L-1)-mers, P occurs once in S and in g (primitivity argument input),
# W_block = 8/h.  (Gamma-small holds only at A0 in [E], not at a=3,4.)
for a in (3, 4):
    S = Q * a + P
    g = Q * (a - 1) + P
    h, L, g0 = len(S), len(g), len(S) - len(g)
    for x in range(4):
        assert Fraction(S.count(x), h) == Fraction(g.count(x), L)
    for s in range(1, L):
        K = predicted_K(a, s)
        for i in range(4):
            for j in range(4):
                assert abs(K[i][j]) < a                        # |Delta|=|K|/(a h) < 1/h
    SS = S + S
    mers = {tuple(SS[r:r + L - 1]) for r in range(h)}
    assert len(mers) == h
    assert [r for r in range(h) if SS[r:r + M] == P] == [a * M]
    GG = g + g
    assert [r for r in range(L) if GG[r:r + M] == P] == [(a - 1) * M]
    wins = []
    for r in range(h):
        w = SS[r:r + M]
        wins.append(tuple(w.count(x) for x in range(4)))
    mean = [Fraction(sum(w[x] for w in wins), h) for x in range(4)]
    W = sum(sum((Fraction(w[x]) - mean[x]) ** 2 for x in range(4)) for w in wins) / h
    assert W == Fraction(8, h), (a, W)
    print(f"    NUMERIC-INT a={a}: L={L} h={h} order1 equal, all |Delta|<1/h, "
          f"distinct (L-1)-mers {len(mers)}/{h}, P once in S and g, W_block=8/{h} (exact)")
print("[ok] [D] brute instances a=3,4 (exact; gamma-small is [E] at A0 only)")

# --------------------------------------------------------------------------
# [E] The certified parameters at A0: gamma inequality and all Delta bounds.
A0 = 31617
L0, h0 = A0 * M, (A0 + 1) * M
assert gcd(L0, h0) == M and L0 // M == A0 and h0 // M == A0 + 1
lam2 = lam * lam
def gamma_at(a):
    return lam2 * Fraction(8, (a + 1) * M)                     # order-1 equal: lambda^2 * 8/h
assert gamma_at(A0) ** 2 < Fraction(1, 62500 * A0 * M)         # < 1/(250 sqrt L0), squared
assert gamma_at(A0 - 1) ** 2 >= Fraction(1, 62500 * (A0 - 1) * M)  # A0 minimal for gamma
# Every case of the attribution at a=A0 has |K| < A0 entrywise.
worst = 0
for r in range(1, M):
    if r != D:
        m = max(abs(x) for row in SP[r][2] for x in row)
    else:
        m = A0 - 1
    worst = max(worst, m)
for r in range(M):
    worst = max(worst, max(abs(x) for row in SP[r][0] for x in row))
    worst = max(worst, max(abs(x) for row in SP[r][1] for x in row))
assert worst == A0 - 1 < A0
print(f"    NUMERIC-INT A0={A0} L={L0} h={h0} gamma={gamma_at(A0)} "
      f"(minimal a for gamma-small, exact); max|K| over cases = A0-1 (exact)")
print("[ok] [E] at A0: gamma_Let<1/(250 sqrt L) (squared exact), all |K|<A0 "
      "hence all |Delta|<1/h, gcd(L,h)=96 (exact)")

# Exact quantization counterexample at the pair: Delta_{2,A,A}=(A0-1)/(A0 h).
gap = Fraction(A0 - 1, A0 * h0)
assert 0 < gap < Fraction(1, h0) and gap >= Fraction(1, 2 * h0) and gap >= Fraction(1, 50 * h0)
assert (gap * h0).denominator != 1                            # not in (1/h)Z
assert (gap * A0 * h0) == A0 - 1                              # in (1/(L1 h))Z, L1=A0
print("[ok] [E2] Delta_{2,A,A}=(A0-1)/(A0 h): <1/h, >=1/(2h), not a multiple of 1/h, "
      "is the multiple A0-1 of 1/(L1 h) (exact)")

# --------------------------------------------------------------------------
# [F] FEAT-boundary extension constants (gap >= 1/(50h)) and the 11856 bound.
# Phi_BND(gamma) >= gamma^2/35 for gamma<=1 (denominator 32+(8/3)gamma<=104/3<35);
# T_B<=L (L>=18); M<=6125 L/h^4; h>L.  Ratio >= (gamma h)^2/(35*6125).
assert Fraction(1, 50 * 50 * 35 * 6125) > Fraction(1, 10 ** 9)  # =1/535937500 > kappa
assert 225 ** 2 * 11856 <= 24500 ** 2 < 225 ** 2 * 11857         # gamma/W>=1/h window
for Lv in (18, 100, 1000, L0):
    assert 16 * Lv <= 2 ** Lv                                    # samples; induction in note
print("[ok] [F] gap>=1/(50h) => Phi_BND/T_B >= kappa*M (ratio>=1/535937500>1e-9); "
      "225^2*11856<=24500^2<225^2*11857 (exact)")

# --------------------------------------------------------------------------
# [G] Rejection of the certified pair by the all-boundary-lag statistic at
# n >= 2^60 N*(B,L,2^-u), B>=h, u>=3, using only X5(2): N*>=h^4 u/(52500 L).
ceil_log2_16L = (16 * L0 - 1).bit_length()
TB3 = Fraction(7 + ceil_log2_16L, 3)                            # max of T_B(u)=(u+C)/u at u=3
tau_ratio = Fraction(256 * 52500 * L0, 1) * TB3 / (Fraction(2) ** 60 * h0 ** 4 * gap ** 2)
assert tau_ratio < 1                                            # tau_B <= gap/2
Phi = (gap / 2) ** 2 / (8 + Fraction(2, 3) * gap)
exp_const = Fraction(2) ** 60 * h0 ** 4 * Phi / (52500 * L0) * Fraction(3, 4)
assert exp_const > Fraction(7, 10)                              # >= (u+1) ln2 via u/(u+1)>=3/4
feat_ratio = (Phi / TB3) / (Fraction(1, 10 ** 9) * 6125 * Fraction(L0, h0 ** 4))
assert feat_ratio > 1                                           # FEAT at this pair (worst u=3)
print(f"    NUMERIC-INT ceil_log2(16L)={ceil_log2_16L} T_B(3)={TB3} tau_ratio<1, "
      f"exponent const>{Fraction(7,10)}, FEAT ratio>1 (exact Fractions)")
print("[ok] [G] boundary statistic: tau_B<=gap/2 and n*Phi_BND>=(u+1)ln2 at "
      "n>=2^60*h^4*u/(52500L); FEAT holds at the pair (exact)")

# --------------------------------------------------------------------------
# [H] Bookkeeping.
assert 25 * 2 ** 60 <= 2 ** 65
assert A0 > 2 and L0 > 11856
assert maxabs["Sp_int"] < A0 and maxabs["Sp_edge"] < A0 and maxabs["Sp_g0"] < A0
print("[ok] [H] 25*2^60<=2^65; A0>max|Sp|; L0>11856 (exact)")
print("OK: all R_W residual checks passed")
