#!/usr/bin/env python3
"""Independent exact verifier for docs/research/near-periodic-literal-audit-506.md.

Audits docs/research/near-periodic-literal-506.md (branch
research/506-s49-npnext-20261212, verifier e9dde9c5, note 534ffc2e).
Standard library only; integers and Fraction; no floats, no Monte Carlo.
Imports nothing from the audited verifier. Recomputes every key number
independently, including: the doubled-family (h=2L) de Bruijn structure
(structural loop/cycle check, no Euler enumeration), the both-bins
decline-condition-(i) check for the Sec.2.4 family, the fixed-centre vs
mixture tilt distinction, the Theorem T(1/48) inequality grid, the exact
Bernstein exponents for Sec.3, and the Sec.4 constants.
"""
from collections import Counter, defaultdict
from fractions import Fraction
import math

fails = []

def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        fails.append(msg)

def is_primitive(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and all(word[i] == word[i % d] for i in range(n)):
            return False
    return True

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

print("[A] toolbox (independent brackets)")
s = sum(Fraction(1, math.factorial(k)) for k in range(6))
ok(s == Fraction(163, 60) and s >= Fraction(27, 10), f"[A] e partial sum = {s} = 163/60 >= 27/10")
# e <= 1637/600: partial sum to k=4 is 65/24, tail k>=5 <= (1/120)*(1/(1-1/6)) = 1/100
ok(Fraction(65, 24) + Fraction(1, 100) == Fraction(1631, 600), "[A] e <= 65/24 + 1/100 = 1631/600 (geometric tail)")
e_hi = Fraction(1631, 600)
ok(e_hi * e_hi <= 8, "[A] e^2 <= 8 (1631^2 <= 8*600^2), hence ln8 >= 2")
ok(Fraction(27, 10) ** 3 >= 8, "[A] (27/10)^3 >= 8, hence ln8 <= 3")
ok(27**7 >= 2**10 * 10**7, "[A] ln2 <= 7/10: 27^7 >= 2^10*10^7")
ok(Fraction(27, 10)**7 * Fraction(1097, 512) >= 2000, "[A] ln2000 <= 125/16 via (27/10)^7*(1097/512) >= 2000")
ok(Fraction(2000) >= 256 * Fraction(125, 16), "[A] 2000 >= 256 ln2000 at L=2000 (bracket; L/lnL increasing for L>e in text)")
ok(e_hi**7 <= 2000, "[A] e^7 <= 2000 (1631^7 <= 2000*600^7), hence ln2000 >= 7")
ok(44 * 44 <= 2000, "[A] L^{-1/2} <= 1/44 for L>=2000")

print("[B] Q1: tilt cell arithmetic; fixed-centre vs mixture tilt")
ok(Fraction(469, 54) - Fraction(209, 25) == Fraction(439, 1350), "[B] 469/54 - 209/25 = 439/1350 (g-units, fixed centre)")
ok(Fraction(439, 1350) * Fraction(15, 14) == Fraction(439, 1260) and Fraction(439, 1260) > Fraction(1, 48),
   "[B] z-units 439/1260 > 1/48: conditional P1 slack fails in general")
# fixed-class means for entry (0,A) in the cell: M=1000, n(0)=500, n(1)=400
mu0 = Fraction(1000, 60) + Fraction(14, 15) * 500
mu1 = Fraction(1000, 60) + Fraction(14, 15) * 400
ok(mu0 - mu1 == Fraction(280, 3), "[B] mu(0)-mu(1) = 280/3 (n=500 vs 400)")
ok(Fraction(67, 720) * Fraction(280, 3) == Fraction(469, 54), "[B] class term >= (67/720)*(280/3) = 469/54 (Paley-Zygmund imported)")
ok(Fraction(43, 15) + Fraction(172, 75) + Fraction(3, 2) + Fraction(3, 2) + Fraction(1, 5) == Fraction(209, 25),
   "[B] noise bound 43/15+172/75+3/2+3/2+1/5 = 209/25 (mixture tilt = N0+N1: upper bound only, no lower bound)")
# gates: bin0 tied [500,500,0,0] => (P-M1) fails; bin0 f*=1/2 => condition (i) fires.
# sqrt(M ln8/2) <= sqrt(1500) < 39 since ln8<=3; first term 700/3.
ok(Fraction(3, 4) - Fraction(1, 2) - Fraction(1, 60) == Fraction(14, 60) and 1000 * Fraction(14, 60) == Fraction(700, 3)
   and Fraction(700, 3) > Fraction(3, 2) * 39 and 39 * 39 >= 1500,
   "[B] tilt cell outside residual: (P-M1) fails (tie) and (i) fires on bin0 (700/3 > (3/2)*39 >= (3/2)sqrt(M ln8/2))")

print("[C] Q1: Sec.2.4 family gates (both bins for (i)) and decline, L=2000 + m grid")
def family(m):
    M = 10 * m
    L = 2 * M
    even = ['A'] * (8 * m) + ['C'] * (2 * m)
    odd = ['A'] * (7 * m) + ['C'] * m + ['G'] * (2 * m)
    S = [''] * L
    S[0::2] = even
    S[1::2] = odd
    return ''.join(S), M, L, even, odd

S, M, L, even, odd = family(100)
ok(is_primitive(S), "[C] S primitive at L=2000 (m=100)")
a = [even.count(x) for x in 'ACGT']
b = [odd.count(x) for x in 'ACGT']
ok(a == [800, 200, 0, 0] and b == [700, 100, 200, 0], f"[C] folds a={a}, b={b}")
ok(a[0] + b[1] == 900 and a[1] + b[0] == 900, "[C] M_T(0)=M_T(1)=900, Delta*=0: not(P-Delta*), not QM (E=0)")
ok(a[0] - a[1] == 600 and b[0] - max(b[1:]) == 500, "[C] (P-M1) both classes, margins 600/500")
ok((M - a[0]) + (M - b[0]) == 500, "[C] exact folded total D=500")
ok(a != b, "[C] fold not class-invariant (a != b)")
# condition (i) per bin: g_c = M(3/4 - f_c - 1/60) - (3/2)sqrt(M ln8/2) > 0 ?
# bin0 f=4/5: first term negative. bin1 f=7/10: first term M/30; sqrt term >= (3/2)sqrt(M) using ln8>=2.
f0 = Fraction(a[0], M)
f1 = Fraction(b[0], M)
ok(f0 == Fraction(4, 5) and Fraction(3, 4) - f0 - Fraction(1, 60) < 0, "[C] bin0: f*=4/5, first term of (i) negative")
ok(f1 == Fraction(7, 10) and Fraction(3, 4) - f1 - Fraction(1, 60) == Fraction(1, 30),
   "[C] bin1: f*=7/10 (NOT 4/5), first term of (i) = M/30")
# g1 <= 0 iff M/30 <= (3/2)sqrt(M ln8/2); suffices M/30 <= (3/2)sqrt(M) (ln8>=2) iff sqrt(M) <= 45 iff M <= 2025
ok(45 * 45 == 2025 and M <= 2025, "[C] bin1: (i) fails at M=1000 since M/30 <= (3/2)sqrt(M) iff M<=2025 (ln8>=2)")
ok(all(10 * m <= 2025 for m in range(100, 201)), "[C] visible family range: (i) fails for m=100..200 (M<=2000<=2025); FAILS for m>=211 in general")
# Lemma M (v): max_kappa mu_kappa alone exceeds 3M/4: coeff 1/60 + (14/15)(4/5) = 229/300 > 3/4
ok(Fraction(1, 60) + Fraction(14, 15) * Fraction(4, 5) == Fraction(229, 300) and Fraction(229, 300) > Fraction(3, 4),
   "[C] (v) fails for all M: max mu = 229M/300 > 3M/4 already (sqrt term unnecessary)")
mu_max = Fraction(M, 60) + Fraction(14, 15) * 800
ok(mu_max == Fraction(2290, 3) and Fraction(2290, 3) + 22 > 750 and 22 * 22 < 500,
   "[C] (v) at L=2000: max mu = 2290/3, +sqrt(500)>22 exceeds 750")
# centre bars any p: bin0 C entry >= M/10; tilt bound (15/14)sqrt(M/2) <= 675/28 at L=2000
ok(45 * 45 >= 2000 and Fraction(15 * 45, 28) == Fraction(675, 28), "[C] tilt bound <= 15 sqrt(L)/28 <= 675/28 (45^2>=2000)")
ok(Fraction(1, 10) * M - Fraction(675, 28) > Fraction(3, 2), "[C] zeta_{0,C} > 0.1M - 675/28 > 3/2 (decline, any p)")
# general m decline margin: m - (15/14)sqrt(5m) > 3/2 for m=100..200 (square both sides at grid points)
bad_m = [m for m in range(100, 201) if not (Fraction(m) - Fraction(3, 2)) ** 2 >= Fraction(225, 196) * 5 * m]
ok(not bad_m, f"[C] decline margin (m-3/2)^2 >= (225/196)*5m on grid m=100..200 (bad={bad_m[:3]})")
for mm in (101, 150, 200):
    Sm, Mm, Lm, _, _ = family(mm)
    ok(is_primitive(Sm), f"[C] S primitive at m={mm} (L={Lm})")
# clean-tuple Z_h strict min at h=2 over Hdiv={1,2,4,5,8,10,16}: Z_h affine increasing in D_h.
alpha = Fraction(59, 56)
beta = Fraction(-1, 56)
def pair_val(y, z):
    tot = Fraction(0)
    for aa in range(4):
        for bb in range(4):
            if aa == bb:
                continue
            tot += (alpha if aa == y else beta) * (alpha if bb == z else beta)
    return tot
idx = {c: i for i, c in enumerate('ACGT')}
same = pair_val(0, 0)
diff = pair_val(0, 1)
ok(diff - same == Fraction(225, 196), "[C] clean Z_h per-position step = (alpha-beta)^2 = 225/196 > 0 (affine in D_h)")
ndis = {}
zh = {}
for h in [d for d in divisors(L) if d < L and d <= 16]:
    ndis[h] = sum(1 for x in range(L) if S[x] != S[(x + h) % L])
    zh[h] = L * same + ndis[h] * (diff - same)
ok(ndis[2] == min(ndis.values()) and list(ndis.values()).count(ndis[2]) == 1,
   f"[C] D_h disagreements {ndis}: strict min at 2")
ok(zh[2] == min(zh.values()) and list(zh.values()).count(zh[2]) == 1, "[C] clean Z_h strict min at h*=2 (realisable pair (2,AC))")

print("[D] Q1: Theorem T(1/48) inequalities (independent grid h=1..5000)")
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
ok(not bad, f"[D] all 8 Theorem T(1/48) inequalities on grid h=1..5000 at M0=max(7h,118) (bad={bad[:5]})")
ok(Fraction(50 * 118, 112) > 2 * tau, "[D] Step1 gap 50M/112 > 2tau at M=118")
ok(3 * Fraction(1, 2) > Fraction(2, 3) + tau and Fraction(1) > Fraction(2, 3) + tau,
   "[D] pair identifications: 3p0>3/2>11/16, 2p0>1>11/16 for p0>1/2 (11/16=2/3+1/48)")
ok(15 * 11 * 28 < 3 * 16 * 116, "[D] case (iv) small-h: 15*11/(16*116) < 3/28 (4620<5568)")
ok((Fraction(33, 16) * 16 + Fraction(1, 21)) / 116 < Fraction(5, 16), "[D] case (v) small-h bound < 5/16")
ok(Fraction(37, 48) - Fraction(10, 21) > 0, "[D] case (ii) linear difference at h=1: 37/48-10/21>0")
ok(Fraction(1, 8) * 4 - Fraction(25, 84) > 0, "[D] case (iii) exact difference h/8-25/84 > 0 at h=4")

print("[E] Q2: witnesses A^LC and doubled family")
# Witness A counts argument (BOTH letters needed): sum_A = L*(#A), sum_C = L*(#C)
for LL in (400, 2000):
    SA = 'A' * LL + 'C'
    hA = LL + 1
    wins = [(SA + SA)[i:i + LL] for i in range(hA)]
    sumA = sum(w.count('A') for w in wins)
    sumC = sum(w.count('C') for w in wins)
    ok(is_primitive(SA) and len(set(wins)) == hA and sumA == LL * LL and sumC == LL * 1,
       f"[E] A^{LL}C: primitive, {hA} distinct windows, sumA={sumA}=L^2, sumC={sumC}=L (rival: a_T=L, c_T=1 => singleton)")
ok(Fraction(400, 401) >= Fraction(3, 4), "[E] rho=L/(L+1)>=3/4 (L>=3)")
# seed exponent pieces
ok(Fraction(2000) >= 256 * Fraction(125, 16), "[E] L>=256 lnL bracket at 2000 (M>=16 lnL follows; monotonicity in text)")
# Bernstein recomputed: Var(z_i)<=(225/196)(L/60+3)<=L/20 at L=2000 (linear in L)
ok(Fraction(225, 196 * 60) < Fraction(1, 20) and Fraction(225 * 3, 196) <= (Fraction(1, 20) - Fraction(225, 196 * 60)) * 2000,
   "[E] Var(z_i) <= L/20 for L>=2000 (225/11760<1/20, constant absorbed)")
# range width 15L/14; Bernstein exponent at dev 1/4, N=16Ls: (N/16)/(L/10+5L/28) = 140s/39
ok(Fraction(1, 10) + Fraction(5, 28) == Fraction(39, 140) and Fraction(140, 39) >= 2,
   "[E] consensus Bernstein exponent = 140s/39 >= 2s at N>=16Ls, dev 1/4 (range 15L/14)")
# top-frequency Hoeffding: freq in [0,1], dev 1/10, exponent 2N/100 >= (8/25)s
ok(2 * Fraction(16, 100) == Fraction(8, 25), "[E] top/argmax Hoeffding exponent >= (8/25)s -> infinity in s")

def doubled_structural(L, b=8):
    a = 2 * L - 2 - b
    S = 'A' * a + 'C' + 'A' * b + 'C'
    if len(S) != 2 * L or not is_primitive(S):
        return False, "len/primitive"
    w2 = S + S
    E = Counter(w2[i:i + L] for i in range(2 * L))
    V = defaultdict(Counter)
    for edge, mult in E.items():
        V[edge[:-1]][edge[1:]] += mult
    v0 = 'A' * (L - 1)
    if V[v0].get(v0, 0) != a - L + 1:
        return False, "loop mult"
    exits = [(w, m) for w, m in V[v0].items() if w != v0]
    if len(exits) != 1 or exits[0][1] != 1:
        return False, "exit"
    for v, d in V.items():
        if v != v0 and (len(d) != 1 or list(d.values())[0] != 1):
            return False, "other outdegree"
    # follow G' (loops deleted) from v0 exit: must visit every vertex exactly once and return
    cur = exits[0][0]
    seen = [v0]
    while cur != v0:
        if cur in seen:
            return False, "cycle repeat"
        seen.append(cur)
        nxt = list(V[cur].items())
        if len(nxt) != 1:
            return False, "follow"
        cur = nxt[0][0]
    if len(seen) != len(V) or set(seen) != set(V):
        return False, "coverage"
    csum = sum(w.count('C') for w in E.elements())
    if csum != 2 * L:
        return False, "C-sum"
    return True, f"vertices={len(V)} loops={a-L+1}"

for LL in (100, 1000, 2000):
    good, info = doubled_structural(LL)
    ok(good, f"[E] doubled h=2L membership structural check at L={LL}: {info} (G' simple cycle + loops at v0 => singleton fibre)")

print("[F] Q3: completeness constants (N=2448L(u+lnL), c_q=2.448e11)")
ok((Fraction(14002, 314)) ** 2 <= 2000, "[F] selection 314Ls: 2*7001 <= 314 sqrt(L) at L=2000 ((14002/314)^2<=2000)")
ok(Fraction(3) * (6 * 2000 - 1) >= 2, "[F] base total: ceil excess s+2 <= 6Ls for s>=3, L>=2000 (314+64+6=384)")
ok(314 + 64 + 6 == 384 and 384 * 10**8 == 38400000000, "[F] N_base=384L(u0+lnL), c_base=3.84e10 at delta=2^-u0")
ok(Fraction(384) * Fraction(11, 10) * 10**8 == 42240000000, "[F] general-delta 4.224e10 (t+lnL>=10: t>=3, lnL>=7)")
ok(3 * 384 * Fraction(17, 8) == 2448, "[F] amplification reads 3*384*(17/8)=2448")
ok(15 * 2000 - 2 == 29998 and Fraction(1, 2) - Fraction(3, 29998) >= Fraction(1, 4),
   "[F] u0=15L-2>=29998; (1/2-3/u0)>=1/4 so mD>=(u+1)ln2 for u>u0 (algebra)")
# alignment at N=64Ls with ceil: K*<=hs+1<=2hs (hs>=1); bias/((7/30)N) <= 2L/((7/30)64Ls)=15/(112s)<1/2 for s>=3
ok(Fraction(15, 112 * 3) < Fraction(1, 2), "[F] alignment bias ratio at 64Ls <= 15/(112s) < 1/2 (ceil-safe; shipped 15/224 without ceil)")
# alignment tail at N=64Ls: e*N*rho/K* <= 65*e*M*rho <= 65*3*10^-17 < 10^-14 (M*rho<=10^-17 imported); 10^-14<=2^-47
ok(65 * 3 * 10**-17 < 10**-14 and 2**47 >= 10**14, "[F] alignment tail at 64Ls: base <2^-47, (2^-47)^(hs)<=2^-(u+7)<=delta/8 (margin absorbs x4)")
ok(Fraction(2448) / Fraction(1, 10**8) == Fraction(2448 * 10**8), "[F] c_q = 2448/10^-8 = 2.448e11")

print("[G] composition constants")
ok(125 * 2448 * 10**8 < 2**45, "[G] 125*c_q = 3.06e13 < 2^45")
ok(125 * 384 * 10**8 < 2**43, "[G] 125*C0,slice = 4.8e12 < 2^43")
ok(7 <= 16, "[G] hypothetical k=6: k+1<=7<=16 (union-bound slack intact)")

if fails:
    print(f"FAILED: {len(fails)} checks")
    raise SystemExit(1)
print("OK: all near-periodic literal audit checks passed")
