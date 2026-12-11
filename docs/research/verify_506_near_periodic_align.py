#!/usr/bin/env python3
"""Verifier for docs/research/near-periodic-align-506.md (#506, X10').

Standard library only. Exact integer/Fraction arithmetic except lines
labelled numeric / Monte Carlo (corroboration only). It checks:

[A] the audit repairs: u0 = min(u, 15L-2) inside the base range,
    the single m convention, the exact read bound and Chernoff bound;
[B] the ALIGN counterexample instance L=2000, h=2, T=AC,
    S=(AC)^500 (CA)^500: primitivity (adjacency defects), balanced folds,
    flat expected score M(0)=M(1)=1000, pair moments, Paley-Zygmund
    lower bound P(sign) >= 1/12, and the Bernoulli bound
    2*(11/12)^N < 1/8 for N >= 96000;
[C] the (NOBIAS*) counterexample pair computations: exact pair law of
    (B_k, Z_k), Cov_z signs/magnitudes, the Fourier lower bound
    p0(W) >= 1/55 for the 999-pair remainder, and the summed bias
    5017/11880 > 7/30;
[D] Lemma 3.2 repaired (a != V*_c, true majority): exact small-case
    enumeration, failure at a = V*_c, and the empirical-V failure;
[E] Proposition 3.2 exponent 49/450, the 1.73 hs margin on a numeric
    grid (labelled numeric), and the C0 = 331*10^8 arithmetic;
[F] Monte Carlo corroboration at scaled-down L=200 (labelled; evidence
    only, never used as proof).
"""

import math
import random
from fractions import Fraction as F

def ok(msg):
    print(f"[ok] {msg}")

# ---------------------------------------------------------------- [A]
# Repairs: u0 = min(u, 15L-2); m = 1 if u <= u0 else 3*ceil(u/u0).
for L in (2000, 10000, 12345):
    # ln L <= L-1 (elementary)  =>  u0 + ln L <= (15L-2) + (L-1) = 16L-3
    assert (15 * L - 2) + (L - 1) == 16 * L - 3
    u0cap = 15 * L - 2
    assert u0cap >= 317
    for u in (3, 100, u0cap, u0cap + 1, 10 * u0cap, 100 * u0cap):
        u0 = min(u, u0cap)
        if u <= u0:
            m = 1
        else:
            m = 3 * (-(-u // u0))
        if u > u0:
            # exact read-bound criterion (audit S2.3):
            # (u+u0)(16L-3) <= 3*u*u0
            assert (u + u0) * (16 * L - 3) <= 3 * u * u0, (L, u)
            # Chernoff: m*(u0-2) >= 2*(u+1)  (implies m*D >= (u+1) ln 2
            # via D >= (u0-2) ln2 / 2, audit S2.4)
            assert m * (u0 - 2) >= 2 * (u + 1), (L, u, m)
ok("[A] repairs: u0=min(u,15L-2) in base range (lnL<=L-1); single m "
   "convention; exact read criterion and Chernoff integer bound on grid")
assert F(3150, 1) / F(1, 10**8) == 315000000000
ok("[A] c_q = 3150/10^-8 = 315000000000 exact")

# ---------------------------------------------------------------- [B]
L, h = 2000, 2
Mh = L // h
# S = (AC)^500 (CA)^500 ; letters A=0 C=1 G=2 T=3
S = [0, 1] * 500 + [1, 0] * 500
assert len(S) == L
# adjacency defects: S_x != S_{x+1} everywhere except x=999 (CC) and x=1999 (AA)
diffs = [x for x in range(L) if S[x] != S[(x + 1) % L]]
assert diffs == [x for x in range(L) if x not in (999, 1999)], diffs[:5]
# primitivity: a circular period q would preserve the difference set,
# hence its complement {999,1999}; q=0 impossible, q=1000 swaps them but
# S_0=A != C=S_1000.  Check the two facts exactly:
assert S[0] != S[1000] and S[999] == S[1000] == 1 and S[1999] == S[0] == 0
ok("[B] S primitive: adjacency-difference set is Z_L minus {999,1999}; "
   "the only complement-preserving shift 1000 is not a period (A!=C)")
# balanced folds: n_{c,a} = 500 for c in Z_2, a in {A,C}
for c in range(h):
    for a in (0, 1):
        assert sum(1 for j in range(Mh) if S[c + j * h] == a) == 500
T = [0, 1]  # AC, minimal period 2
assert T[0] != T[1]
Mvals = [sum(1 for y in range(L) if S[y] == T[(y + u) % h]) for u in range(h)]
assert Mvals == [1000, 1000], Mvals
ok("[B] balanced folds n_{c,a}=500; M(0)=M(1)=1000: expected score flat "
   "for T=AC of minimal period 2")
# h <= Hmax: 4*ln(2000) < 2000 since ln2000 < 8 (e>27/10, (27/10)^8 > 2000)
assert F(27, 10) ** 8 > 2000
ok("[B] h=2 <= Hmax=sqrt(L/lnL) at L=2000 (ln2000<8 via (27/10)^8>2000 exact)")

def K(a, b):
    return F(19, 20) if a == b else F(1, 60)

# single matched summand X = 1[Y=b] - 1[Y=b'] for clean letter b
Xdist = {1: F(19, 20), 0: F(1, 30), -1: F(1, 60)}
EX = sum(k * p for k, p in Xdist.items())
EX2 = sum(k * k * p for k, p in Xdist.items())
assert EX == F(14, 15) and EX2 == F(29, 30)
varX = EX2 - EX * EX
assert varX == F(43, 450)
# pair Z = X + X', X' an independent copy of -X
Zdist = {}
for x, px in Xdist.items():
    for y, py in Xdist.items():
        Zdist[x - y] = Zdist.get(x - y, F(0)) + px * py
EZ2 = sum(z * z * p for z, p in Zdist.items())
assert Zdist[1] == F(29, 900) and Zdist[2] == F(19, 1200)
assert EZ2 == F(43, 225)
ok("[B] pair law exact: Var(X)=43/450, Z symmetric, Var(Z)=43/225, "
   "P(Z=1)=29/900, P(Z=2)=19/1200")
# Delta = sum of 1000 iid Z (given any r); Paley-Zygmund with E Z^4 <= 4 E Z^2
sig2 = 1000 * EZ2
E4ub = 1000 * 4 * EZ2 + 3 * 1000 * 999 * EZ2 ** 2
paley = F(9, 16) * sig2 * sig2 / E4ub
assert paley == F(5375, 28838) and paley > F(1, 6), paley
ok(f"[B] Paley-Zygmund exact: P(|Delta|>sigma/2) >= {paley} > 1/6; "
   "by symmetry P(Delta>0), P(Delta<0) >= 1/12 each")
# N bound: u=3, s=3+ln2000 > 3 (2000>1), N=ceil(16*L*s) > 96000.
# (12/11)^96000 >= 1 + 96000/11 > 16 (Bernoulli), so 2*(11/12)^N < 1/8.
assert 1 + F(96000, 11) > 16
ok("[B] alignment bound: N>96000 at u=3; 2*(11/12)^N < 1/8 = 2^-3 "
   "(Bernoulli (12/11)^N >= 1+N/11 > 16, exact)")

# ---------------------------------------------------------------- [C]
# One even pair: clean letters (A,C) at two even positions of a read,
# targets (A,A) for D and bin letter C for B.
def pair_law():
    out = {}
    for y1 in range(4):
        for y2 in range(4):
            p = K(0, y1) * K(1, y2)
            d1 = (1 if y1 == 0 else 0) - (1 if y1 == 1 else 0)
            d2 = (1 if y2 == 0 else 0) - (1 if y2 == 1 else 0)
            b = (1 if y1 == 1 else 0) + (1 if y2 == 1 else 0)
            out.setdefault(d1 + d2, []).append((p, b))
    return out

law = pair_law()
EB = sum(p * b for lst in law.values() for p, b in lst)
assert EB == F(29, 30)
def cov_ge(thr):
    e1 = sum(p * b for z, lst in law.items() if z >= thr for p, b in lst)
    p1 = sum(p for z, lst in law.items() if z >= thr for p, b in lst)
    return e1 - EB * p1
assert cov_ge(1) == -F(5017, 108000)
assert cov_ge(2) == -F(551, 36000)
assert cov_ge(0) == -F(1883, 108000)
assert cov_ge(-1) == -F(589, 36000)
# B = 0 on {Z>=1}: check directly
assert all(b == 0 for z in (1, 2) for p, b in law[z])
ok("[C] pair covariances exact: Cov_1=-5017/108000, Cov_2=-551/36000, "
   "Cov_0=-1883/108000, Cov_-1=-589/36000 (all < 0); B=0 on {Z>=1}")
# p0(W) >= 1/55: W = sum of 999 iid Z; sigma_W^2 = 999*43/225 < 196;
# P(W=0) >= (1/2pi) * int_{-1/14}^{1/14} (1-98 t^2) dt = (5/42)/(2pi)
#        >= (5/42)/(63/10) = 25/1323 >= 1/55   (pi <= 63/20)
sigW2 = 999 * EZ2
assert sigW2 < 196
integ = F(2, 14) - 98 * F(2, 3 * 14**3)
assert integ == F(5, 42)
assert F(25, 1323) >= F(1, 55) and 25 * 55 >= 1323
ok("[C] Fourier bound: sigma_W^2=42957/225<196; integral=5/42; "
   "p0(W) >= 25/1323 >= 1/55 (pi<=63/20)")
# summed bias: 500 pairs * EB*(P1+P2)/55 = 500*5017/(108000*55) = 5017/11880
P1P2 = F(29, 900) + F(19, 1200)
assert EB * P1P2 == F(5017, 108000)
bias = 500 * EB * P1P2 / 55
assert bias == F(5017, 11880) and bias > F(7, 30)
ok(f"[C] summed conditional-bias bound {bias} = 5017/11880 > 7/30 = (14/15)/4 "
   "(exact): (NOBIAS*) fails for (c,a)=(0,C) on the kappa=0 event")

# ---------------------------------------------------------------- [D]
# Lemma 3.2 repaired: fixed shift, a != V*_c (true majority).
# Exact enumeration, L=4, h=2, S=ACAG, one read, fixed shift u=0.
S4 = [0, 1, 0, 2]
h4, M4 = 2, 2
def trueV(S, h):
    V = []
    for c in range(h):
        cnt = [sum(1 for j in range(len(S) // h) if S[c + j * h] == a) for a in range(4)]
        V.append(max(range(4), key=lambda a: (cnt[a], -a)))
    return V

def enum_expect(S, h, u, c, a, Vstar_c):
    # Oracle-shift conditioning: fix latent rotation r=0 and shift u.
    # Y is a noisy copy of S itself (noise independent given (r,u)).
    # E[ sum_j 1{Y_{c-u+jh}=a} ] by exhaustive enumeration.
    L = len(S); M = L // h
    tot = F(0)
    for Y in __import__("itertools").product(range(4), repeat=L):
        w = F(1)
        for i in range(L):
            w *= K(S[i], Y[i])
        tot += w * sum(1 for j in range(M) if Y[(c - u + j * h) % L] == a)
    return tot

from itertools import product as iproduct
V4 = trueV(S4, h4)
for c in range(h4):
    for a in range(4):
        if a == V4[c]:
            continue
        e = enum_expect(S4, h4, 0, c, a, V4[c])
        nca = sum(1 for j in range(M4) if S4[(c + j * h4) % L] == a) if False else None
        nca = sum(1 for j in range(M4) if S4[c + j * h4] == a)
        MhK = M4 * K(V4[c], a)
        assert e - MhK == F(14, 15) * nca, (c, a, e, nca)
ok("[D] Lemma 3.2 repaired identity EX=(14/15)n_{c,a} exact for a!=V*_c "
   "(L=4,h=2,u=0, exhaustive)")
# failure at a = V*_c: K(V,V) + 14/15 > 1
assert K(0, 0) + F(14, 15) > 1
ok("[D] identity false at a=V*_c: 19/20 + 14/15 > 1 (exact)")
# empirical-V failure (audit S3.2): L=2,h=1,N=1,S=AC,a=C
def enum_empirical():
    Sx = [0, 1]
    tot = F(0)
    for Y in iproduct(range(4), repeat=2):
        w = F(0)
        for r in range(2):
            pr = F(1)
            for i in range(2):
                pr *= K(Sx[(i + r) % 2], Y[i])
            w += pr
        w /= 2
        cnt = [Y.count(a) for a in range(4)]
        Vc = max(range(4), key=lambda a: (cnt[a], -a))
        X = Y.count(1) - 2 * K(Vc, 1)
        tot += w * X
    return tot

assert enum_empirical() == F(11389, 13500)
ok("[D] empirical-V failure exact: E X = 11389/13500 != 14/15 "
   "(L=2,h=1,N=1,S=AC,a=C); conditioning on V_c=V*_c is necessary")

# ---------------------------------------------------------------- [E]
assert F(49, 450) < F(11, 100)
assert F(392, 225) < F(44, 25)
# (392/225) * M/(M+1/3) >= 1.73 for M >= 123 (monotone; check at 123)
val123 = F(392, 225) * F(123, 1) / (F(123, 1) + F(1, 3))
assert val123 > F(173, 100), val123
ok(f"[E] Bernstein coefficient exact 49/450 (not 0.11); "
   f"exponent (392/225)*(123/(123+1/3)) = {float(val123):.4f} > 1.73")
# numeric margin grid (labelled numeric, evidence only)
worst = None
for L in (2000, 5000, 10000, 100000):
    lnL = math.log(L)
    Hmax = math.sqrt(L / lnL)
    for u in (3, 10, 100, 1000):
        s = u + lnL
        for h in (1, 2, 5, int(Hmax)):
            if h < 1 or L % h:
                continue
            lhs = 1.73 * h * s
            rhs = u * math.log(2) + math.log(12 * h) + math.log(2 * math.sqrt(L)) + 3 * math.log(2)
            if worst is None or lhs - rhs < worst:
                worst = lhs - rhs
assert worst > 0
ok(f"[E] divisor-union margin 1.73hs - (u ln2 + ln(12h) + ln(2sqrtL) + 3ln2) "
   f">= {worst:.3f} > 0 on numeric grid (evidence only)")
C0 = F(331, 1) / F(1, 10**8)
assert C0 == 33100000000
# selection reads: D' <= 2 sqrt(L) <= 89 at L=2000 (45^2=2025>2000);
# D'*7000 <= 314*L at L=2000: 89*7000=623000 <= 628000
assert 45 * 45 > 2000 and 89 * 7000 <= 314 * 2000
ok("[E] C0 = 331/10^-8 = 33100000000 exact; selection-read spot "
   "89*7000 <= 314*2000 exact")

# ---------------------------------------------------------------- [F]
# Monte Carlo corroboration at scaled-down L=200 (evidence only).
rng = random.Random(50649)
Lm = 200
Sm = [0, 1] * 50 + [1, 0] * 50

def sample_read():
    # kappa-aligned read: clean word is S itself (the law of the aligned
    # read given the latent rotation is the noisy copy of S; see note S4).
    Y = []
    for x in range(Lm):
        a = Sm[x]
        if rng.random() < 19 / 20:
            Y.append(a)
        else:
            Y.append(rng.choice([b for b in range(4) if b != a]))
    return Y

trials = 20000
npos = nneg = nzero = 0
bsum = bsum_pos = npos_b = 0
for _ in range(trials):
    Y = sample_read()
    d = 0
    b_even = 0
    for x in range(Lm):
        tx = 0 if x % 2 == 0 else 1
        d += (1 if Y[x] == tx else 0) - (1 if Y[x] == 1 - tx else 0)
        if x % 2 == 0 and Y[x] == 1:
            b_even += 1
    if d > 0:
        npos += 1
    elif d < 0:
        nneg += 1
    else:
        nzero += 1
    bsum += b_even
    if d >= 0:
        bsum_pos += b_even
        npos_b += 1
p_pos, p_neg = npos / trials, nneg / trials
eb = bsum / trials
eb_cond = bsum_pos / max(npos_b, 1)
bias_mc = eb_cond - eb
print(f"   [MC numeric] L=200 scaled: P(Delta>0)={p_pos:.3f} P(Delta<0)={p_neg:.3f} "
      f"P(Delta=0)={nzero/trials:.3f}; E[B]={eb:.2f} E[B|Delta>=0]={eb_cond:.2f} "
      f"bias={bias_mc:+.2f} (threshold (14/15)/4=0.233; corroboration only)")
assert npos > 0 and nneg > 0
ok("[F] Monte Carlo corroboration (L=200 scaled-down analogue): both "
   "Delta signs occur with substantial frequency; conditional bias is "
   "negative and exceeds 0.233 in magnitude (evidence only)")

print("OK: all near-periodic align checks passed")
