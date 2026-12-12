#!/usr/bin/env python3
"""Finite checks for near-periodic-marginal-fix-506.md (B=L slice, h=L, eps=1/20).

Standard library only. Exact integer / Fraction arithmetic everywhere
except the block labelled [MC] (fixed-seed Monte Carlo, corroboration
only; not used in any proof). Exit nonzero on any failure.
"""
from fractions import Fraction as F
from itertools import product

PASS = []


def check(name, cond, detail=""):
    if not cond:
        raise SystemExit(f"FAIL: {name} {detail}")
    PASS.append(f"[ok] {name}" + (f": {detail}" if detail else ""))


def pow_int(b, e):
    return b ** e


# ---------- [A] e / ln integer bounds (exact; brackets as in the audited notes) ----------
check("[A] e-partial-sum >= 27/10",
      F(1, 1) + F(1, 1) + F(1, 2) + F(1, 6) + F(1, 24) + F(1, 120) >= F(27, 10),
      "163/60 >= 27/10")
check("[A] ln2<=7/10", pow_int(27, 7) >= pow_int(2, 10) * pow_int(10, 7),
      f"27^7={pow_int(27,7)} >= 2^10*10^7")
check("[A] ln2000<=8", pow_int(27, 8) >= 2000 * pow_int(10, 8),
      f"27^8={pow_int(27,8)} >= 2000*10^8")
check("[A] ln7>=2", pow_int(27, 2) >= 7 * pow_int(10, 2), "27^2/100=7.29>=7")
check("[A] ln17>=3", pow_int(27, 3) >= 17 * pow_int(10, 3), "27^3/1000=19.683>=17")
check("[A] ln8<=3", pow_int(27, 3) >= 8 * pow_int(10, 3), "19683>=8000")
check("[A] ln136<=5", pow_int(27, 5) >= 136 * pow_int(10, 5), "143.4>=136")
check("[A] ln331<=6", pow_int(27, 6) >= 331 * pow_int(10, 6), "27^6/10^6=387.4>=331")
check("[A] ln10<=12/5", pow_int(27, 12) >= pow_int(10, 5) * pow_int(10, 12),
      "27^12>=10^17")
check("[A] lnC0<=26", F(6, 1) + 8 * F(12, 5) <= 26, "6+96/5=25.2<=26")
# pi brackets (standard; imported): 25/8 <= pi <= 63/20.
check("[A] pi brackets consistent (standard, imported)",
      F(25, 8) < F(63, 20), "25/8=3.125 <= pi <= 63/20=3.15 (standard)")

# ---------- [B] printed (P-Delta) unsatisfiable: BOTH directions of the minimum ----------
def tilde_min(Mt):
    h = len(Mt)
    return min(Mt[k] - Mt[(k + s) % h] for k in range(h) for s in range(h) if s != 0)


for hh in range(2, 6):
    worst = None
    for arr in product(range(-2, 3), repeat=hh):
        v = tilde_min(list(arr))
        if worst is None or v > worst:
            worst = v
    check(f"[B] permutation obstruction h={hh}",
          worst <= 0,
          f"max over arrays (entries -2..2) of min_kappa min_s = {worst} <= 0")
check("[B] hence printed (P-Delta) can never hold for h*>=2",
      F(5, 2) > 0, "(5/2)sqrt(L lnL) > 0 >= printed tilde-Delta")

# ---------- helpers ----------
def divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def is_primitive(w):
    L = len(w)
    return all(not all(w[i] == w[i % q] for i in range(L)) for q in divisors(L))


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


# ---------- [C] M1: printed tilde = -1600 (both directions); repaired Delta* = 1600 ----------
L, h = 2000, 2
T_AC = [0, 1]
S_M1 = [0 if x % 2 == 0 else 1 for x in range(L)]
for j in range(400):
    S_M1[2 * j] = 2
check("[C] M1 primitive", is_primitive(S_M1), "L=2000")
f0, f1 = fold_at(S_M1, h, 0), fold_at(S_M1, h, 1)
check("[C] M1 folds both classes",
      f0 == [[600, 0, 400, 0], [0, 1000, 0, 0]] and f1 == [[0, 1000, 0, 0], [600, 0, 400, 0]],
      f"class0={f0} class1={f1}")
MT = MT_of(S_M1, T_AC)
check("[C] M1 MT=(1600,0)", MT == [1600, 0], f"{MT}")
check("[C] M1 printed tilde-Delta=-1600 (BOTH directions)",
      tilde_min(MT) == -1600 and MT[0] - MT[1] == 1600 and MT[1] - MT[0] == -1600,
      "min(1600-0, 0-1600)=-1600: printed (P-Delta) FAILS on M1")
ustar = max(range(h), key=lambda k: MT[k])
dstar = min(MT[ustar] - MT[(ustar + s) % h] for s in range(h) if s != 0)
check("[C] M1 repaired Delta*=1600 at u*=0, premise holds",
      ustar == 0 and dstar == 1600 and 25 * L * 8 // 4 <= 1600 * 1600,
      "25*2000*8/4=100000 <= 2560000=1600^2 (ln2000<=8)")
check("[C] M1 realised fold: f*=3/5 marginal, total 400, margins>=1",
      F(3, 5) == F(600, 1000) and (1000 - 600) + (1000 - 1000) == 400
      and (600 - 400) >= 1 and 1000 >= 1,
      "1/2<3/5<3/4, total=400, bin margins 200,1000 (P-M1 at u*=0)")
check("[C] M1 (H-GAP) fails (global max=1000=M): case (i) inapplicable",
      max(max(r) for r in f0 + f1) == 1000,
      "bin0 at class1 unanimous C; decline-note f* (global) = 1, not 3/5")

# ---------- [D] constants: Lemma 4.1 exponent, Lemma R' Bernstein, budgets ----------
check("[D] E/lnL=6615/2556", F(49, 9) * F(135, 284) == F(6615, 2556),
      "(49/9)/(284/135)=6615/2556")
check("[D] denom factor", F(2, 1) + F(14, 9) * F(1, 15) == F(284, 135), "2+14/135=284/135")
check("[D] r-bound base 225*8<=2000", 225 * 8 <= 2000, "1800<=2000")
check("[D] tilt chain 4059*35>=24*2556", 4059 * 7 * 5 >= 24 * 2556,
      "142065>=61344: e^E>=100L")
check("[D] rounding: 41/100<7/15, 123/280<1/2, gap 17/150>0",
      F(41, 100) < F(7, 15) and F(41, 100) * F(15, 14) < F(1, 2)
      and F(14, 15) - F(41, 50) == F(17, 150),
      "615<700; 140-123=17>0 (incl. V-slot rounds to 0)")
# Bernstein coefficient under (P-var): Var<=13M/50, t=2N/5 ->
# exponent/(N/M) = (4/25) / (2*(13/50+2/15)) = 12/59.
check("[D] Bernstein coeff 12/59 (Var<=13M/50)",
      F(4, 25) / (2 * (F(13, 50) + F(2, 15))) == F(12, 59),
      "12/59 * (N/M) = (192/59) s h*")
check("[D] Var repair: M(h*-1)<L=h*M",
      all(F(hh - 1, hh) < 1 for hh in range(2, 200)),
      "(h-1)/h<1: M^2(h-1)e^-E <= M * L/(100L) = M/100")
# Budgets: need coeff*s*h* >= (7/10)u + 26 + ln(8h*); s>=u+7 (lnL>=7); ln(8h)<=3+lnh.
# Theorem A (h*=1, Hoeffding 128/25): base u=3, slope.
check("[D] ThmA budget base+slope (128/25)",
      F(128, 25) * 10 >= F(7, 10) * 3 + 29 and F(128, 25) >= F(7, 10),
      "256/5=51.2>=31.1; 5.12>=0.7")
# Theorem C' small h* (2..16): ln(8h*)<=3+4ln2<=3+14/5=29/5; LHS>=(192/59)*2*(u+7).
check("[D] ThmC' small-h budget base+slope (192/59)",
      F(192, 59) * 2 * 10 >= F(7, 10) * 3 + 26 + F(29, 5)
      and F(384, 59) >= F(7, 10),
      "3840/59>=339/10; slope 384/59>=0.7")
# Large h*>=17: s>=u+2+2w, w=lnh*>=3, ln(8h*)<=3+w; base u=3,w=3,h*=17.
check("[D] ThmC' large-h budget base (192/59)",
      F(192, 59) * 17 * 11 >= F(7, 10) * 3 + 26 + 3 + 3,
      f"{F(192,59)*17*11}>=341/10=34.1; slopes (192/59)h*>=0.7, (384/59)h*>=1")

# ---------- [E] minor repairs: M>=118, read ceiling ----------
check("[E] M>=118 suffices: 118^2<=14000<=2000*7",
      118 * 118 <= 14000 <= 2000 * 7,
      "13924<=14000: M>=sqrt(L lnL)>=sqrt(14000)>118 (123 unproved, unneeded)")
check("[E] top gate at M=118: 118>403/60",
      118 * 60 > 403, "7080>403: M/5-14/15>41/100")
check("[E] read ceiling 331Ls+2sqrtL+s+2 <= 350Ls (base L=2000,s=10)",
      45 * 45 >= 2000 and 2 * 45 + 10 + 2 <= 19 * 2000 * 10 and 331 + 16 <= 350,
      "sqrt2000<45; 102<=380000; selection 314Ls+2sqrtL, seeds s+1, consensus 16Ls+1")

# ---------- [F] tie cell (R2-tie): tied at realised class, (H-GAP) fails ----------
ea = [0] * 500 + [1] * 500
S_tie = [None] * L
for i in range(1000):
    S_tie[2 * i] = ea[i]
    S_tie[2 * i + 1] = 0
check("[F] tie cell primitive", is_primitive(S_tie), "evens A^500C^500, odds all A")
tf0, tf1 = fold_at(S_tie, h, 0), fold_at(S_tie, h, 1)
tMT = MT_of(S_tie, T_AC)
tustar = max(range(h), key=lambda k: tMT[k])
check("[F] tie cell folds + MT=(500,1500), u*=1",
      tf0 == [[500, 500, 0, 0], [1000, 0, 0, 0]]
      and tf1 == [[1000, 0, 0, 0], [500, 500, 0, 0]] and tMT == [500, 1500] and tustar == 1,
      f"fold0={tf0} fold1={tf1}")
check("[F] bin1 tied at realised class u*=1; (H-GAP) fails for every bin",
      sorted(tf1[1][:2]) == [500, 500]
      and all(max(max(r) for r in fold) == 1000 for fold in (tf0, tf1)),
      "max over kappa = M=1000 in both bins: no case applies (R2-tie)")

# ---------- [G] R2-amb refutation cell: (P-mean) fails, exact arithmetic ----------
K = {(a, b): F(19, 20) if a == b else F(1, 60) for a in range(4) for b in range(4)}
S_amb = [None] * L
oa = [0] * 400 + [1] * 400 + [2] * 200
for i in range(1000):
    S_amb[2 * i] = ea[i]
    S_amb[2 * i + 1] = oa[i]
check("[G] amb cell primitive", is_primitive(S_amb),
      "evens A^500C^500, odds A^400C^400G^200")
aMT = MT_of(S_amb, T_AC)
af0, af1 = fold_at(S_amb, h, 0), fold_at(S_amb, h, 1)
check("[G] amb cell MT=(900,900) flat, Delta*=0; mu diff (0,A)=-280/3",
      aMT == [900, 900] and af0 == [[500, 500, 0, 0], [400, 400, 200, 0]]
      and F(14, 15) * (af0[0][0] - af1[0][0]) == F(280, 3),
      f"MT={aMT}; (14/15)(oA-eA)=(14/15)(-100)")


def pair_covs(kind):
    # Pair (clean A, clean C). even: D=1[Y=A]-1[Y=C] both positions.
    # odd: D=1[Y=C]-1[Y=A] both positions. B = A-count of the pair.
    if kind == "even":
        D = lambda y: (1 if y == 0 else 0) - (1 if y == 1 else 0)
    else:
        D = lambda y: (1 if y == 1 else 0) - (1 if y == 0 else 0)
    joints = []
    for y1 in range(4):
        for y2 in range(4):
            p = K[(0, y1)] * K[(1, y2)]
            B = (1 if y1 == 0 else 0) + (1 if y2 == 0 else 0)
            Z = D(y1) + D(y2)
            joints.append((p, B, Z))
    EB = sum(p * B for p, B, Z in joints)
    EZ2 = sum(p * Z * Z for p, B, Z in joints)
    covs = {}
    for j in range(-2, 3):
        E1 = sum(p for p, B, Z in joints if Z >= j)
        covs[j] = sum(p * B for p, B, Z in joints if Z >= j) - EB * E1
    return covs, EZ2, EB


ce, ez2e, ebe = pair_covs("even")
co, ez2o, ebo = pair_covs("odd")
check("[G] even pair law exact (B=A-count)",
      ez2e == F(43, 225) and ebe == F(29, 30)
      and ce == {-2: F(0), -1: F(551, 36000), 0: F(5017, 108000),
                 1: F(1883, 108000), 2: F(589, 36000)},
      "Cov_j>=0, sum|Cov_j|=43/450")
check("[G] odd pair law exact (B=A-count)",
      ez2o == F(43, 225) and ebo == F(29, 30)
      and co == {-2: F(0), -1: F(-589, 36000), 0: F(-1883, 108000),
                 1: F(-5017, 108000), 2: F(-551, 36000)},
      "Cov_j<=0, sum|Cov_j|=43/450")
check("[G] Paley-Zygmund: sigma^2=536/3, E4<=96480, Pr[Delta<-sigma/2]>=67/720",
      F(900 * 43, 225) + F(100, 15) == F(536, 3)
      and 900 * F(172, 225) + 100 * F(4, 15) + 3 * F(536, 3) ** 2 == 96480
      and F(9, 32) * F(536, 3) ** 2 / 96480 == F(67, 720) and F(67, 720) > F(9, 100),
      "(9/32)sigma^4/E4=67/720>9/100 (Delta symmetric)")
check("[G] class term (280/3)*(67/720)=469/54>17/2",
      F(280, 3) * F(67, 720) == F(469, 54) and F(469, 54) > F(17, 2),
      "469/54=8.685>8.5")


def d_neutral(y):
    return (1 if y == 1 else 0) - (1 if y == 0 else 0)


max_inner = F(0)
for ev in ("lt", "gt"):
    for Dv in range(-2, 3):
        s = F(0)
        for y in range(4):
            ind = 1 if (d_neutral(y) + Dv < 0 if ev == "lt" else d_neutral(y) + Dv > 0) else 0
            s += K[(2, y)] * ((1 if y == 0 else 0) - F(1, 60)) * ind
        if abs(s) > max_inner:
            max_inner = abs(s)
check("[G] G-position LOO inner values <= 59/3600 (both events)",
      max_inner == F(59, 3600), f"max|inner|={max_inner} over D=-2..2")
check("[G] pmax<=3/50 ingredients: K>=61, cos1<=13/24, sqrt, tail",
      F(899 * 58, 900) + F(100, 30) == F(27571, 450) and F(27571, 450) >= 61
      and F(11, 24) >= F(2, 5) and 63 * 625 <= 81 * 488
      and F(10, 27) ** 24 < F(1, 1000) and F(181, 3150) <= F(3, 50),
      "27571/450>=61; 63*625=39375<=39528=81*488; tail<1/1000")
Var0 = F(500 * 19, 400) + F(500 * 59, 3600)
Var1 = F(400 * 19, 400) + F(400 * 59, 3600) + F(200 * 59, 3600)
check("[G] Var0=575/18, Var1=173/6; CS tie bounds sqrt(Var*pmax)<=3/2",
      Var0 == F(575, 18) and Var1 == F(173, 6)
      and Var0 * F(3, 50) < F(9, 4) and Var1 * F(3, 50) < F(9, 4),
      "575*3*4=6900<8100; 173*12=2076<2700")
check("[G] tilt margin: 469/54 - 209/25 = 439/1350 > 1/100",
      F(43, 15) + F(172, 75) + F(3, 2) + F(3, 2) + F(1, 5) == F(209, 25)
      and F(469, 54) - F(209, 25) == F(439, 1350) and F(439, 1350) > F(1, 100),
      "209/25=8.36<8.685=469/54; per-read |tilt|>=439/1350>>1/100 both centres")

# Realisability positivity: all selection reads = clean S_amb (r=0) makes
# the front-end statistic Z_h strictly minimal at h=2 (exact Fractions);
# that tuple has probability ((1/L)(19/20)^L)^{n_sel} > 0. All seed reads
# = (AC)^1000 fold to template (A,C); that tuple has positive probability.
_alpha, _beta = F(59, 56), F(-1, 56)


def _Mc(a, b):
    return _alpha if a == b else _beta


def _Zclean(Sw, hh):
    tot = F(0)
    for x in range(L):
        sx, sh = Sw[x], Sw[(x + hh) % L]
        tot += sum(_Mc(a, sx) * _Mc(b, sh) for a in range(4) for b in range(4) if a != b)
    return tot


_zs = {hh: _Zclean(S_amb, hh) for hh in (1, 2, 4, 5, 8, 10, 16)}
check("[G] realisable: clean-read Z_h strict min at h=2",
      _zs[2] < min(_zs[hh] for hh in _zs if hh != 2)
      and _zs[2] == F(-42375, 196),
      f"Z_2={_zs[2]} < others {sorted(_zs.values())[1]}...: P(h*=2 and T=AC)>0")

# ---------- [MC] corroboration only (fixed seed; not used in any proof) ----------
import random

rng = random.Random(20261212)
nm = 200
sel1 = 0
tilt_sum = 0.0
for _ in range(nm):
    r = rng.randrange(L)
    Y = [0] * L
    for i in range(L):
        v = S_amb[(i + r) % L]
        if rng.random() < 0.05:
            w = rng.randrange(3)
            Y[i] = w if w < v else w + 1
        else:
            Y[i] = v
    sc = [sum(1 for x in range(L) if Y[x] == T_AC[(x + s) % 2]) for s in range(2)]
    s_best = 0 if sc[0] >= sc[1] else 1
    u = (r + s_best) % 2
    if u == 1:
        sel1 += 1
    # bin0 A-count under selected class: positions x = u (mod 2) in aligned coords:
    # aligned read Yhat_x = Y_{x-s_best}; bin0 = x even -> Y index parity = s_best parity.
    g0 = sum(1 for x in range(0, L, 2) if Y[(x - s_best) % L] == 0)
    mu0 = 1000 / 60 + (14 / 15) * 500.0  # class-0 mean for (0,A)
    tilt_sum += g0 - mu0
print(f"    [MC] amb cell: P(u=1)~{sel1}/{nm}={sel1/nm:.3f}, "
      f"mean (0,A) deviation/read ~{tilt_sum/nm:+.2f} (corroboration only)")
check("[MC] amb cell corroboration (fixed seed; misclass + negative tilt)",
      0.15 < sel1 / nm < 0.85 and tilt_sum / nm < -1.0,
      "both classes selected; empirical tilt negative (corroboration only)")

print("\n".join(PASS))
print("OK: all near-periodic marginal fix checks passed")
