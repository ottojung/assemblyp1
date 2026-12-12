#!/usr/bin/env python3
"""Exact verifier for near-periodic-literal-506.md (issue #506, milestone 2).

Standard library only; integers and Fraction; no floats, no Monte Carlo.
Checks finite arithmetic and small instances only; the analytical
statements are the arguments in the note.
"""
from fractions import Fraction
from math import gcd

fails = []

def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        fails.append(msg)

def is_primitive(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0:
            if all(word[i] == word[i % d] for i in range(n)):
                return False
    return True

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

print("[A] toolbox")
# e >= 163/60 >= 27/10 by partial sums of the exponential series
e_partial = sum(Fraction(1, 1) / Fraction(1, 1) for _ in [0])  # placeholder replaced below
import math as _m
s = Fraction(0)
for k in range(6):
    s += Fraction(1, _m.factorial(k))
ok(s >= Fraction(27, 10), f"[A] e >= 163/60 >= 27/10 (partial sum = {s})")
ok(27**7 >= 2**10 * 10**7, "[A] ln2 <= 7/10: 27^7 >= 2^10*10^7")
# ln 2000 <= 125/16 via e^(125/16) >= (27/10)^7 * (1097/512) >= 2000
ok(Fraction(27, 10)**7 * Fraction(1097, 512) >= 2000,
   "[A] ln2000 <= 125/16: (27/10)^7*(1097/512) >= 2000")
# L >= 256 ln L at L=2000 from the bracket above (equality), monotone for L>e in text
ok(Fraction(2000) >= 256 * Fraction(125, 16), "[A] 2000 = 256*(125/16) >= 256 ln2000 (bracket)")

print("[B] Q1: imported tilt cell (marginal-fix Sec.8) arithmetic and gates")
ok(Fraction(469, 54) - Fraction(209, 25) == Fraction(439, 1350),
   "[B] tilt: 469/54 - 209/25 = 439/1350 per read (both centres, imported bounds)")
tau_cell = Fraction(439, 1350) * Fraction(15, 14)
ok(tau_cell == Fraction(439, 1260) and tau_cell > Fraction(1, 48),
   f"[B] tilt in z units = {tau_cell} > 1/48 (P1-style slack fails in general)")
# gates on the tilt cell: bin0 counts [500,500,0,0] tied => (P-M1) fails;
# global top frequency f* = 1/2 => decline condition (i) fires:
# g = M(3/4 - f* - 1/60) - (3/2)sqrt(M ln(4h*)/2) > 0 since first term = 1000*14/60
ok(Fraction(3, 4) - Fraction(1, 2) - Fraction(1, 60) == Fraction(14, 60),
   "[B] tilt cell: f*=1/2, M(3/4-f*-1/60)=700/3 > (3/2)*39 >= (3/2)sqrt(1500) (39^2=1521>=1500>=M ln8/2 via ln8<=3)")
ok(39 * 39 >= 1500, "[B] 39^2 = 1521 >= 1500 (sqrt bound, exact)")

print("[C] Q1: residual-gate family at L=2000 (h*=2, T=AC)")
L = 2000
M = 1000
even = ['A'] * 800 + ['C'] * 200          # bin0 at class 0
odd = ['A'] * 700 + ['C'] * 100 + ['G'] * 200  # bin1 at class 0
S = [''] * L
S[0::2] = even
S[1::2] = odd
S = ''.join(S)
ok(is_primitive(S), "[C] S primitive (no proper period divides)")
a = [even.count(x) for x in 'ACGT']
b = [odd.count(x) for x in 'ACGT']
ok(a == [800, 200, 0, 0] and b == [700, 100, 200, 0], f"[C] folds a={a}, b={b}")
MT0 = a[0] + b[1]
MT1 = a[1] + b[0]
ok(MT0 == 900 and MT1 == 900 and MT0 - MT1 == 0, f"[C] M_T(0)={MT0}, M_T(1)={MT1}, Delta*=0 (not(P-Delta*), not QM since E=0)")
ok(a[0] - a[1] == 600 and b[0] - max(b[1:]) == 500,
   "[C] (P-M1) holds at both classes (unique majorities, margins 600 and 500)")
Dtot = (M - a[0]) + (M - b[0])
ok(Dtot == 500, f"[C] exact folded total D = {Dtot} >= 2")
fstar = Fraction(max(a[0], b[0]), M)
ok(fstar == Fraction(4, 5) and Fraction(3, 4) - fstar - Fraction(1, 60) < 0,
   "[C] global top f*=4/5 in both bins: decline condition (i) fails (first term negative)")
# Lemma M fails: max mu + sqrt(500) > 750, sqrt(500) > 22 since 22^2=484<500
mu_max = Fraction(M, 60) + Fraction(14, 15) * 800
ok(mu_max == Fraction(2290, 3) and mu_max + 22 > Fraction(3 * M, 4) and 22 * 22 < 500,
   "[C] Lemma M fails: max mu = 2290/3, +sqrt(500) > 2290/3+22 > 750 = 3M/4")
ok(a != b, "[C] fold profile not class-invariant (a != b)")
# centre bars at p=(1/2,1/2): off entries >= 100; crude literal tilt bound
nbar0 = [Fraction(a[i] + b[i], 2) for i in range(4)]
off_min = min(nbar0[1], nbar0[2])
ok(off_min == 100, f"[C] centre bars (p=1/2): bin0={nbar0}, min off entry = {off_min}")
# tilt_z <= (15/14)*sqrt(M/4)*(sqrt(p0)+sqrt(p1)) <= (15/14)*sqrt(M/2) = 15 sqrt(L)/28 < 675/28 < 25
ok(45 * 45 >= 2000 and Fraction(15 * 45, 28) < 25 and off_min - Fraction(15 * 45, 28) > Fraction(3, 2),
   "[C] crude tilt bound: |zeta-nbar| <= 15 sqrt(L)/28 < 675/28 < 25 < 100-3/2, so zeta_off > 3/2 (population total != 1: decline)")
# lag disagreements: strict minimum at h=2 (clean-tuple realisability input, imported Z_h formula at L=2000)
ndis = {}
for h in [d for d in divisors(L) if d < L and d <= 16]:
    ndis[h] = sum(1 for x in range(L) if S[x] != S[(x + h) % L])
ok(ndis[2] == min(ndis.values()) and list(ndis.values()).count(ndis[2]) == 1,
   f"[C] lag disagreements {ndis}: strict unique minimum at h*=2")

print("[D] Q1: Theorem T(tau=1/48) inequalities (grid h=1..5000, M0=max(7h,118))")
tau = Fraction(1, 48)
bad = []
for h in range(1, 5001):
    M0 = max(7 * h, 118)
    Dbar = 2 * h + Fraction(22, 21) + 3 * h * tau
    checks = [
        Fraction(31, 112) * M0 + 2 * tau + Fraction(1, 16) * M0 < Fraction(11, 14) * M0,
        Fraction(12, 7) + tau + (3 * h - 1) * (Fraction(2, 3) + tau) == Dbar,
        (M0 - Dbar) / h - tau > Fraction(12, 7),
        Fraction(M0, 2) > Dbar,
        Fraction(17 * M0 + 24, 42) > Dbar,
        Fraction(5, 16) * M0 + Fraction(3, 4) > Dbar,
        (h - 1) * Fraction(11, 16) / (M0 - 2) < Fraction(3, 28),
        (Fraction(33, 16) * h + Fraction(1, 21)) / (M0 - 2) < Fraction(5, 16),
    ]
    if not all(checks):
        bad.append(h)
ok(not bad, f"[D] all Theorem T(1/48) inequalities on grid h=1..5000 (bad={bad[:5]})")
ok(3 * Fraction(1, 2) > Fraction(2, 3) + tau and Fraction(1) > Fraction(2, 3) + tau,
   "[D] defect-pair identifications: 3p0>3/2>11/16 and 2p0>1>11/16 for p0>1/2 (11/16=2/3+1/48)")

print("[E] Q2: longer-genome witnesses")
# single-C family S = A^{h-1} C, h = L+1
L2 = 400
S2 = 'A' * L2 + 'C'
ok(len(S2) == 401 and is_primitive(S2), "[E] S=A^400 C (h=401=L+1) primitive")
wins = {(S2 + S2)[i:i + L2] for i in range(401)}
csum = sum(w.count('C') for w in wins)
# windows with multiplicity: recompute multiset sum directly
csum_ms = sum((S2 + S2)[i:i + L2].count('C') for i in range(401))
ok(len(wins) == 401 and csum_ms == 400,
   f"[E] 401 distinct length-400 windows, sum of C-counts = {csum_ms} = L*1 (singleton fibre by counting: rival has exactly one C)")
ok(Fraction(400, 401) >= Fraction(3, 4), "[E] rho=L/(L+1)=400/401 >= 3/4 (margin >=1/4 to threshold 1/2)")
# doubled family S = A^a C A^b C, b=8, length 2L (C506 membership imported: length-guard Lemma 4.1, audited)
L3 = 100
bpar = 8
apar = 2 * L3 - 2 - bpar
S3 = 'A' * apar + 'C' + 'A' * bpar + 'C'
ok(len(S3) == 2 * L3 and is_primitive(S3), "[E] doubled S=A^190 C A^8 C (h=200=2L) primitive")
csum3 = sum((S3 + S3)[i:i + L3].count('C') for i in range(2 * L3))
ok(csum3 == 2 * L3 and Fraction(L3 * 2, 2 * L3) == 1,
   f"[E] doubled: sum of C-counts over 2L windows = {csum3} = L*2, rho = L*2/(2L) = 1 (interior)")
# seed bound algebra: K<=L, h*<=sqrt(L), M>=16 lnL via L>=256 lnL
ok(Fraction(2000) >= 256 * Fraction(125, 16), "[E] seed: 2000 >= 256 ln2000 (bracket); L/lnL increasing for L>e (text)")
ok(44 * 44 <= 2000, "[E] seed: L^{-1/2} <= 1/44 for L>=2000 (Kh*exp(-M/8) <= L^{-1/2})")
# consensus Bernstein coefficient bounds
ok(Fraction(225, 196 * 60) < Fraction(1, 20) and Fraction(225 * 3, 196) <= (Fraction(1, 20) - Fraction(225, 196 * 60)) * 2000,
   "[E] consensus: Var(z_i) <= (225/196)(L/60+3) <= L/20 for L>=2000 (coefficient + constant, linear)")
ok(Fraction(480, 208) == Fraction(30, 13) and Fraction(30, 13) >= 2,
   "[E] consensus exponent >= (30/13)s >= 2s at N>=16Ls, dev 1/4 (union over letters -> 0 as s->oo)")
ok(4 * 2000 + Fraction(4, 15) * 2000 * 2000 <= Fraction(1, 3) * 2000 * 2000 and Fraction(16 * 12, 25) >= 2,
   "[E] argmax/top exponent: denom <= L^2/3 for L>=60, exponent >= (192/25)s >= 2s")

print("[F] Q3: completeness constants (exact-reference route, consensus 64Ls)")
ok(314 + 64 + 1 <= 384 and 2 * 45 + 12 <= 6 * 2000,
   "[F] reads: 314Ls + seeds + 64Ls <= 384Ls for L>=2000, s>=10 (2sqrt(L)<=90 at 2000; algebra in text)")
ok(384 * 10**8 == 38400000000, "[F] c_base = 384*10^8 at delta=2^-u")
ok(Fraction(384) * Fraction(11, 10) * 10**8 == 42240000000,
   "[F] general-delta constant 4.224*10^10 = 384*(11/10)*10^8 (t+lnL>=10)")
ok(3 * 384 * Fraction(17, 8) == 2448, "[F] amplification: 3*384*(17/8) = 2448 (reads <= 2448 L(u+lnL))")
ok(Fraction(1, 2) - Fraction(3, 29998) >= Fraction(1, 4),
   "[F] amplification error: (1/2-3/u0) >= 1/4 for u0=15L-2>=29998, so m*D >= (u+1)ln2 (algebra in text)")
ok(Fraction(15, 224) < Fraction(1, 2), "[F] alignment-fraction bias ratio at 64Ls: 15/224 < 1/2 (audit-repaired K*=ceil(hs))")

print("[G] composition constants")
ok(125 * 2448 * 10**8 < 2**45, "[G] 125*c_q(NP) = 125*2.448e11 < 2^45 <= 2^4148")
ok(125 * 384 * 10**8 < 2**43, "[G] 125*C0(NP slice, P1) < 2^43 <= 2^4148")
ok(7 <= 16, "[G] k+1 <= 7 <= 16 after hypothetical gated NP addition (union bound slack intact)")

if fails:
    print(f"FAILED: {len(fails)} checks")
    raise SystemExit(1)
print("OK: all near-periodic literal checks passed")
