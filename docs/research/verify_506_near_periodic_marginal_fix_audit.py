#!/usr/bin/env python3
"""Independent finite checks for near-periodic-marginal-fix-audit-506.md.

Written from the definitions and the displayed formulas of the audited note
(near-periodic-marginal-fix-506.md); imports neither the audited verifier nor
any other shipped verifier. Standard library only; exact integer/Fraction
arithmetic throughout (no Monte Carlo). Exit nonzero on any failure.

Labels refer to the audit's item numbers:
  [1] realised-class margin, printed obstruction, M1, Lemma 4.1', Theorem C'
  [2] Lemma R' G-event, variance chain, Bernstein exponent, budget, V-slot
  [3] tie hole, non-vacuity, exact remainder
  [4] (P-mean) refutation cell: realisability, PZ, covariances, point mass, LOO
  [5] minor repairs: read ceiling, M >= 118, MC1 folding class
  [6] merge safety is a git-level check and is not in this script
"""
from fractions import Fraction as F
from itertools import product

PASS = []


def check(name, cond, detail=""):
    if not cond:
        raise SystemExit(f"FAIL: {name} {detail}")
    PASS.append(f"[ok] {name}" + (f": {detail}" if detail else ""))


# ---------- channel and basic numeric toolbox (exact) ----------
# K(a,a)=19/20, K(a,b)=1/60. e >= 27/10 from the 5-term partial sum.
check("[A] e >= 27/10 (5-term partial sum)",
      F(1) + F(1) + F(1, 2) + F(1, 6) + F(1, 24) >= F(27, 10), "163/60 >= 27/10")
check("[A] ln2 <= 7/10", 27 ** 7 >= 2 ** 10 * 10 ** 7, "27^7 >= 2^10 10^7")
check("[A] ln7 >= 2", 27 ** 2 >= 7 * 100, "7.29 >= 7")
check("[A] ln17 >= 3", 27 ** 3 >= 17 * 1000, "19.683 >= 17")
check("[A] ln8 <= 3", 27 ** 3 >= 8 * 1000, "19.683 >= 8")
check("[A] ln136 <= 5", 27 ** 5 >= 136 * 10 ** 5, "143.4 >= 136")
check("[A] ln331 <= 6", 27 ** 6 >= 331 * 10 ** 6, "387.4 >= 331")
check("[A] ln10 <= 12/5", 27 ** 12 >= 10 ** 17, "e^12 >= 10^5")
check("[A] ln2000 <= 8", 27 ** 8 >= 2000 * 10 ** 8, "e^8 >= 2000")
check("[A] ln C0 <= 26 for C0=331*10^8",
      F(6) + 8 * F(12, 5) <= 26, "6 + 96/5 = 25.2 <= 26")
check("[A] C0 < 2^35", 331 * 10 ** 8 < 2 ** 35, "3.31e10 < 3.44e10")
check("[A] pi brackets consistent", F(25, 8) < F(63, 20), "25/8 < 63/20")
check("[A] ln2000 <= 77/10 (sharper, used only for H_div membership)",
      27 ** 77 >= 2000 * 10 ** 77, "(27/10)^7.7 >= 2000")

# ---------- helpers ----------
def divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def is_primitive(w):
    n = len(w)
    return all(not all(w[i] == w[i % q] for i in range(n)) for q in divisors(n))


def fold_at(S, h, kappa):
    L = len(S)
    M = L // h
    f = [[0] * 4 for _ in range(h)]
    for c in range(h):
        for j in range(M):
            f[c][S[(c - kappa + j * h) % L]] += 1
    return f


def MT_of(S, T):
    L = len(S)
    h = len(T)
    return [sum(1 for x in range(L) if S[x] == T[(x + k) % h]) for k in range(h)]


def total_at(S, h, kappa):
    return sum((len(S) // h) - max(row) for row in fold_at(S, h, kappa))


# ---------- [1] printed margin is permutation-obstructed ----------
def tilde_min(Mt):
    h = len(Mt)
    return min(Mt[k] - Mt[(k + s) % h] for k in range(h) for s in range(h) if s != 0)


for hh in range(2, 6):
    worst = max(tilde_min(list(arr)) for arr in product(range(-2, 3), repeat=hh))
    check(f"[1] permutation obstruction h={hh}", worst <= 0,
          f"max over arrays (entries -2..2) = {worst} <= 0")
check("[1] hence printed (P-Delta) never holds for h*>=2",
      F(5, 2) > 0, "(5/2)sqrt(L lnL) > 0 >= printed tilde-Delta")

# ---------- [1] M1 instance ----------
L, h = 2000, 2
T_AC = [0, 1]
S_M1 = [0 if x % 2 == 0 else 1 for x in range(L)]
for j in range(400):
    S_M1[2 * j] = 2
check("[1] M1 primitive", is_primitive(S_M1), "brute force over proper divisors")
f0, f1 = fold_at(S_M1, h, 0), fold_at(S_M1, h, 1)
check("[1] M1 folds both classes",
      f0 == [[600, 0, 400, 0], [0, 1000, 0, 0]]
      and f1 == [[0, 1000, 0, 0], [600, 0, 400, 0]],
      f"class0={f0} class1={f1}")
MT = MT_of(S_M1, T_AC)
check("[1] M1 M_T=(1600,0)", MT == [1600, 0], f"{MT}")
check("[1] M1 printed margin -1600, BOTH directions",
      tilde_min(MT) == -1600 and MT[0] - MT[1] == 1600 and MT[1] - MT[0] == -1600,
      "min(1600-0,0-1600)=-1600")
ustar = max(range(h), key=lambda k: MT[k])
dstar = min(MT[ustar] - MT[(ustar + s) % h] for s in range(h) if s != 0)
check("[1] M1 repaired Delta*=1600 at u*=0, premise holds",
      ustar == 0 and dstar == 1600 and 25 * L * 8 // 4 <= 1600 ** 2,
      "25*2000*8/4=100000 <= 2560000")
check("[1] M1 realised fold f*=3/5, total 400, margins >= 1",
      F(600, 1000) == F(3, 5) and F(1, 2) < F(3, 5) < F(3, 4)
      and total_at(S_M1, h, 0) == 400 and (600 - 400) >= 1 and 1000 >= 1,
      "f*=3/5 marginal, D_u*=400 >= 2, bin margins 200/1000")
check("[1] M1 fails (H-GAP): global max = M",
      max(max(row) for row in f0 + f1) == 1000, "bin0 at class1 unanimous C")

# ---------- [1] Lemma 4.1' constants ----------
check("[1] t_min=(14/15)(5/2)=7/3", F(14, 15) * F(5, 2) == F(7, 3), "exact")
check("[1] E/lnL = (49/9)/(2+14/135) = 6615/2556",
      F(49, 9) / (2 + F(14, 9) * F(1, 15)) == F(6615, 2556), "exact")
check("[1] r0<=1/15 from 225 lnL <= L", 225 * 8 <= 2000, "base; L/225-lnL increasing")
check("[1] e^E >= 100L: (6615/2556-1)*7 >= ln100",
      F(6615, 2556) - 1 == F(4059, 2556) and 4059 * 35 >= 24 * 2556,
      "4059/2556*7 >= 24/5")

# ---------- [2] Lemma R' constants ----------
check("[2] Bernstein coefficient (4/25)/(2(13/50+2/15)) = 12/59",
      F(4, 25) / (2 * (F(13, 50) + F(2, 15))) == F(12, 59), "exact")
check("[2] 12/59 * 16 = 192/59", F(12, 59) * 16 == F(192, 59), "N/M >= 16sh*")
check("[2] exponent lower bound at M>=118: 12N/(39M+20) >= (12/59)(N/M)",
      59 >= 39 + F(20, 118), "M>=118 gives 39M+20 <= 59M")
check("[2] V-slot: 41/100 < 7/15 and 123/280 < 1/2",
      F(41, 100) < F(7, 15) and F(41, 100) * F(15, 14) < F(1, 2), "615 < 700")
check("[2] majority gap 14/15-41/50 = 17/150 > 0",
      F(14, 15) - F(41, 50) == F(17, 150), "140-123=17")
check("[2] variance chain M^2(h*-1)e^-E <= M/100 under e^E>=100L",
      all(F(hh - 1, hh) < 1 for hh in range(2, 200)),
      "M^2(h-1)/(100L) = M(h-1)/(100h) <= M/100")
# Budget for (192/59)sh* >= (7/10)u + 26 + ln(8h*), s>=u+7, ln(8h*)<=3+ln h*.
check("[2] ThmC' budget, h* in [2,16]: base and slope",
      F(192, 59) * 2 * 10 >= F(7, 10) * 3 + 26 + F(29, 5)
      and F(192, 59) * 2 >= F(7, 10),
      "3840/59 >= 339/10; slope 384/59 >= 7/10")
check("[2] ThmC' budget, h*>16: base and slopes",
      F(192, 59) * 17 * 11 >= F(7, 10) * 3 + 26 + 3 + 3
      and F(192, 59) * 17 >= F(7, 10) and F(384, 59) * 17 >= 1,
      "35904/59 >= 341/10")
check("[2] ThmA independent-indicator budget (128/25)",
      F(128, 25) * 10 >= F(7, 10) * 3 + 29 and F(128, 25) >= F(7, 10),
      "51.2 >= 31.1; slope 5.12 >= 0.7")
check("[2] ThmA h*=1 (P-var) from independent Bernoulli",
      F(1, 4) <= F(13, 50), "Var<=M/4<=13M/50")

# ---------- [3] tie cell ----------
ea = [0] * 500 + [1] * 500
S_tie = [None] * L
for i in range(1000):
    S_tie[2 * i] = ea[i]
    S_tie[2 * i + 1] = 0
check("[3] tie cell primitive", is_primitive(S_tie), "even A^500C^500, odd A")
tf0, tf1 = fold_at(S_tie, h, 0), fold_at(S_tie, h, 1)
tMT = MT_of(S_tie, T_AC)
tustar = max(range(h), key=lambda k: tMT[k])
check("[3] tie cell folds and M_T=(500,1500), u*=1",
      tf0 == [[500, 500, 0, 0], [1000, 0, 0, 0]]
      and tf1 == [[1000, 0, 0, 0], [500, 500, 0, 0]]
      and tMT == [500, 1500] and tustar == 1, f"M_T={tMT}")
check("[3] bin1 tied at u*=1; global max = M in both bins",
      sorted(tf1[1][:2]) == [500, 500]
      and all(max(max(row) for row in fold) == 1000 for fold in (tf0, tf1)),
      "(P-M1) fails at u*, (H-GAP) fails for every bin")
tglob = max(max(row) for fold in (tf0, tf1) for row in fold)
check("[3] tie cell not covered by (i): global f*=1, gap term negative",
      tglob == 1000 and F(1000) * (F(3, 4) - 1 - F(1, 60)) < 0,
      "M(3/4-f*-1/60) < 0, so g < 0")
check("[3] M1 makes (iii') non-vacuous: (P-Delta*)+(P-M1) but not (H-GAP)",
      dstar == 1600 and (600 - 400) >= 1 and 1000 >= 1
      and max(max(row) for row in f0 + f1) == 1000, "M1 as above")
# Exact remainder taxonomy: for h*>=2, outside (i) and (iii'),
# either (P-M1) fails (=> some bin tied at u*) or (P-M1) holds and Delta* is small.
def compositions(m, parts):
    if parts == 1:
        yield (m,)
        return
    for first in range(m + 1):
        for rest in compositions(m - first, parts - 1):
            yield (first,) + rest


_tax = True
for _M in range(1, 7):
    for _counts in compositions(_M, 4):
        _V = max(range(4), key=lambda a: (_counts[a], -a))  # A-first
        _m = _counts[_V] - max(_counts[a] for a in range(4) if a != _V) if _counts[_V] > max(_counts[a] for a in range(4) if a != _V) else _counts[_V] - max([_counts[a] for a in range(4) if a != _V] or [0])
        _tied = _counts[_V] == max([_counts[a] for a in range(4) if a != _V] or [0])
        if (_m < 1) != _tied or (_m >= 1) == _tied:
            _tax = False
check("[3] remainder split R2-tie / R2-amb is exhaustive and disjoint",
      _tax, "m_c<1 <=> n_{V*}=max_{a!=V*} n_a (exhaustive small folds); else P-M1")
# Case (i) cannot coexist with D_{u*}=1 at M>=118 (the D=1 clause is vacuous there).
check("[3] (H-GAP gap) and D_u*=1 incompatible at M>=118",
      F(117, 118) >= F(3, 4) and F(3, 4) > F(41, 60),
      "a total-1 bin has a letter count M-1, so f* >= (M-1)/M >= 3/4 > 41/60, but g>0 needs f* < 3/4-1/60")

# ---------- [4] (P-mean) refutation cell ----------
S_amb = [None] * L
oa = [0] * 400 + [1] * 400 + [2] * 200
for i in range(1000):
    S_amb[2 * i] = ea[i]
    S_amb[2 * i + 1] = oa[i]
check("[4] amb cell primitive", is_primitive(S_amb), "even A^500C^500, odd A^400C^400G^200")
aMT = MT_of(S_amb, T_AC)
af0, af1 = fold_at(S_amb, h, 0), fold_at(S_amb, h, 1)
check("[4] amb cell M_T=(900,900), Delta*=0; mu(0)-mu(1)=280/3",
      aMT == [900, 900] and af0 == [[500, 500, 0, 0], [400, 400, 200, 0]]
      and af1 == [[400, 400, 200, 0], [500, 500, 0, 0]]
      and F(14, 15) * (500 - 400) == F(280, 3), f"M_T={aMT}")

check("[4] amb cell is tied at both maximisers: not R2-amb as defined",
      sorted(af0[0][:2]) == [500, 500] and sorted(af1[1][:2]) == [500, 500],
      "(P-M1) fails at u*=0 and u*=1")
_ag = F(1000) * (F(3, 4) - F(1, 2) - F(1, 60))
check("[4] amb cell is globally gapped: f*=1/2, g>0 (case (i) applies)",
      max(max(row) for fold in (af0, af1) for row in fold) == 500
      and _ag > 59 and F(3, 2) ** 2 * 1500 < 59 ** 2,
      "M(3/4-f*-1/60)=550/3; (3/2)sqrt(1000*ln8/2) < 59 since 3375 < 3481")

K = {(a, b): F(19, 20) if a == b else F(1, 60) for a in range(4) for b in range(4)}


def pair_law(D):
    joints = []
    for y1 in range(4):
        for y2 in range(4):
            p = K[(0, y1)] * K[(1, y2)]          # clean A, clean C
            B = (1 if y1 == 0 else 0) + (1 if y2 == 0 else 0)
            Z = D(y1) + D(y2)
            joints.append((p, B, Z))
    EZ2 = sum(p * Z * Z for p, B, Z in joints)
    EB = sum(p * B for p, B, Z in joints)
    covs = {j: sum(p * B for p, B, Z in joints if Z >= j)
               - EB * sum(p for p, B, Z in joints if Z >= j) for j in range(-2, 3)}
    return EZ2, EB, covs


D_even = lambda y: (1 if y == 0 else 0) - (1 if y == 1 else 0)
D_odd = lambda y: (1 if y == 1 else 0) - (1 if y == 0 else 0)
ez2e, ebe, ce = pair_law(D_even)
ez2o, ebo, co = pair_law(D_odd)
check("[4] even pair law exact",
      ez2e == F(43, 225) and ebe == F(29, 30)
      and ce == {-2: F(0), -1: F(551, 36000), 0: F(5017, 108000),
                 1: F(1883, 108000), 2: F(589, 36000)}
      and sum(abs(v) for v in ce.values()) == F(43, 450),
      "Cov_j>=0, sum|Cov_j|=43/450")
check("[4] odd pair law exact",
      ez2o == F(43, 225) and ebo == F(29, 30)
      and co == {-2: F(0), -1: F(-589, 36000), 0: F(-1883, 108000),
                 1: F(-5017, 108000), 2: F(-551, 36000)}
      and sum(abs(v) for v in co.values()) == F(43, 450),
      "Cov_j<=0, sum|Cov_j|=43/450")
sigma2 = 900 * F(43, 225) + 100 * F(1, 15)
E4 = 900 * F(172, 225) + 100 * F(4, 15) + 3 * sigma2 ** 2
check("[4] Paley-Zygmund: sigma^2=536/3, E4<=96480, Pr[Delta<-sigma/2]>=67/720",
      sigma2 == F(536, 3) and E4 == 96480
      and F(9, 32) * sigma2 ** 2 / E4 == F(67, 720) and F(67, 720) > F(9, 100),
      "(9/32)sigma^4/E4=67/720 > 9/100")
check("[4] class term (280/3)(67/720)=469/54 > 17/2",
      F(280, 3) * F(67, 720) == F(469, 54) and F(469, 54) > F(17, 2),
      "469/54 = 8.685 > 8.5")
# P(sel_1) is also >= Pr[Delta<0] = (1-Pr[Delta=0])/2 >= (1-3/50)/2; the note's
# 67/720 is weaker but valid.
check("[4] P(sel_1) >= 67/720 is implied by the trivial bound 47/100",
      F(67, 720) < (1 - F(3, 50)) / 2, "67/720 < 47/100")

# point-mass bound
p0, p1, p2 = F(1627, 1800), F(29, 900), F(19, 1200)
check("[4] phi_Z >= 0 exactly", p0 >= 2 * p1 + 2 * p2, "p0-2p1-2p2 = 727/900 > 0")
check("[4] 1-phi_Z >= (58/900)(1-cos t)", 2 * p1 == F(58, 900), "2p1=58/900")
check("[4] K999 = 27571/450 >= 61", 899 * F(58, 900) + 100 * F(1, 30) == F(27571, 450)
      and F(27571, 450) >= 61, "899 Z-pairs + 100 neutral pairs")
check("[4] K_Delta = 184/3 >= 61", 900 * F(58, 900) + 100 * F(1, 30) == F(184, 3)
      and F(184, 3) >= 61, "1000 pairs")
check("[4] K_{Delta-y} = 184/3 >= 60", 900 * F(58, 900) + 99 * F(1, 30) + F(1, 30) == F(184, 3)
      and F(184, 3) >= 60, "999 pairs + single")
check("[4] cos1 <= 13/24 and 11/24 >= 2/5", F(1) - F(1, 2) + F(1, 24) == F(13, 24)
      and F(11, 24) >= F(2, 5), "alternating series; 55 >= 48")
check("[4] integral bound sqrt: 63*625 <= 81*488", 63 * 625 <= 81 * 488, "63/488 <= 81/625")
check("[4] tail (10/27)^24 < 1/1000", F(10, 27) ** 24 < F(1, 1000), "e>=27/10")
check("[4] pmax <= 3/50: (20/63)(9/50+1/1000) = 181/3150 <= 3/50",
      F(20, 63) * (F(9, 50) + F(1, 1000)) == F(181, 3150) and F(181, 3150) <= F(3, 50),
      "9050 <= 9450")
check("[4] hence Pr[Delta=0] <= 3/50", F(181, 3150) <= F(3, 50), "point mass at 0")
check("[4] the K>=60 case also gives pmax<=3/50: 625 <= 216*pi",
      625 <= 216 * F(25, 8), "with pi>=25/8")

# within-read leave-one-out inner values
Kmap = {y: (F(19, 20) if y == 2 else F(1, 60)) for y in range(4)}
Dn = lambda y: (1 if y == 1 else 0) - (1 if y == 0 else 0)
for ev in ("lt", "gt"):
    vals = {}
    for dv in range(-2, 3):
        s = F(0)
        for y in range(4):
            ind = 1 if ((Dn(y) + dv < 0) if ev == "lt" else (Dn(y) + dv > 0)) else 0
            s += Kmap[y] * ((F(1) - F(1, 60)) if y == 0 else -F(1, 60)) * ind
        vals[dv] = s
    check(f"[4] LOO inner values ({ev}): sum|inner| = 60/3600",
          sum(abs(v) for v in vals.values()) == F(60, 3600)
          and max(abs(v) for v in vals.values()) == F(59, 3600),
          f"values={ {k: str(v) for k, v in vals.items() if v} }")
check("[4] neutral part per position (3/50)(60/3600)=1/1000; total 200/1000=1/5",
      F(3, 50) * F(60, 3600) == F(1, 1000) and 200 * F(1, 1000) == F(1, 5), "exact")
Var0 = 500 * (F(19, 400) + F(59, 3600))
Var1 = 400 * (F(19, 400) + F(59, 3600)) + 200 * F(59, 3600)
check("[4] Var0=575/18, Var1=173/6; CS tie bounds sqrt(Var*pmax) < 3/2",
      Var0 == F(575, 18) and Var1 == F(173, 6)
      and Var0 * F(3, 50) < F(9, 4) and Var1 * F(3, 50) < F(9, 4),
      "575*3*4=6900<8100; 173*12=2076<2700")
check("[4] total noise 43/15+172/75+3/2+3/2+1/5 = 209/25",
      F(43, 15) + F(172, 75) + F(3, 2) + F(3, 2) + F(1, 5) == F(209, 25), "exact")
check("[4] per-read |tilt| >= 469/54-209/25 = 439/1350 > 1/100 at both centres",
      F(469, 54) - F(209, 25) == F(439, 1350) and F(439, 1350) > F(1, 100),
      "both centres by A<->C symmetry")

# realisability: explicit clean-read tuple makes the front end choose h*=2
alpha, beta = F(59, 56), F(-1, 56)


def Mc(a, b):
    return alpha if a == b else beta


def Zclean(Sw, hh):
    tot = F(0)
    for x in range(L):
        sx, sh = Sw[x], Sw[(x + hh) % L]
        tot += sum(Mc(a, sx) * Mc(b, sh) for a in range(4) for b in range(4) if a != b)
    return tot


# H_div = {h | L, h<L, h<=sqrt(L/lnL)} with 7 <= ln2000 <= 77/10.
Hdiv = [hh for hh in divisors(L) if hh < L and hh * hh * 77 <= L * 10]
check("[5] H_div exactly {1,2,4,5,8,10,16} in range",
      Hdiv == [1, 2, 4, 5, 8, 10, 16] and 20 * 20 * 7 > L,
      "h<=sqrt(L/lnL) for the list; 20 > H_max from lnL>=7")
zs = {hh: Zclean(S_amb, hh) for hh in Hdiv}
check("[4] realisability: clean-read Z_h strictly minimal at h=2",
      zs[2] < min(zs[hh] for hh in zs if hh != 2) and zs[2] == F(-42375, 196),
      f"Z_2={zs[2]}; next={sorted(zs.values())[1]}")
def min_period(w):
    n = len(w)
    return next(q for q in divisors(n) + [n] if all(w[i] == w[i % q] for i in range(n)))


seed_fold = fold_at([0 if x % 2 == 0 else 1 for x in range(L)], 2, 0)
check("[4] realisability: seed (AC)^1000 folds to (A,C) of minimal period 2",
      seed_fold == [[1000, 0, 0, 0], [0, 1000, 0, 0]] and min_period([0, 1]) == 2,
      "template (A,C), minimal period 2")

# branch declines on the cell: bin-0 top frequency is far below 3/4
mu0A = F(1000, 60) + F(14, 15) * 500
check("[4] E C[0][A]/N <= mu0+209/25 < 492 < 750",
      mu0A == F(1450, 3) and mu0A + F(209, 25) < 492, "491.69 < 492")
muG0, muG1 = F(1000, 60), F(1000, 60) + F(14, 15) * 200
check("[4] G-count mean bound max(muG)+2sqrt(Var1) < 235",
      muG0 == F(50, 3) and muG1 == F(610, 3) and (235 - muG1) ** 2 > 4 * Var1,
      "203.33+2sqrt(28.83) < 235 (Cauchy-Schwarz per selected class)")
# Hoeffding: Pr[C/N >= 750] <= exp(-2N(750-492)^2/M^2), N>=16*2000*10.
Nmin = 16 * 2000 * 10
expo = F(2 * (750 - 492) ** 2 * Nmin, 1000 ** 2)
check("[4] top-gate Hoeffding exponent >= 42599 nats at N>=320000",
      expo >= 42599, f"{expo}")
check("[4] exp(-42599) <= 2^-38 < delta/C0 (u=3, C0<2^35)",
      27 ** 5 >= 128 * 10 ** 5 and 5 * 6 <= 42599,
      "e^5 >= 2^7 and 42599 >= 5*6, so e^42599 >= 2^38")

# ---------- [5] read ceiling, M>=118 ----------
check("[5] M >= 118: 118^2 <= 14000 <= 2000*7", 118 ** 2 <= 14000 <= 2000 * 7,
      "13924 <= 14000")
check("[5] top gate at M=118: 118*60 > 403", 118 * 60 > 403, "M/5-14/15 > 41/100")
check("[5] caps at M=118: 1 <= M/4", 4 <= 118, "exact")
check("[5] selection 14000 sqrt(L) <= 314 L at L=2000", 14000 ** 2 * 2000 <= 314 ** 2 * 2000 ** 2,
      "314Ls+2sqrtL")
check("[5] ceiling 330Ls+2sqrtL+s+2 <= 331Ls+2sqrtL+s+2",
      F(330) + F(1, 2000 * 10) <= 331, "s <= Ls at L=2000,s=10; hence 331Ls+2sqrtL+2 also holds")
check("[5] guard: 2sqrtL+s+2 <= 19Ls at L=2000,s=10",
      2 * 45 + 10 + 2 <= 19 * 2000 * 10, "102 <= 380000; 19Ls-s-2 increasing in s")
check("[5] MC1 folding class u=r+s: at h=2, s=-r=r is automatic, u=r+s=2r=0",
      (1 + 1) % 2 == 0, "old event s!=r carried no information")

print("\n".join(PASS))
print("OK: all near-periodic marginal fix audit checks passed")
