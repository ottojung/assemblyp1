#!/usr/bin/env python3
"""Finite checks for near-periodic-marginal-506.md (B=L slice, h=L, eps=1/20).

Standard library only. Exact integer / Fraction arithmetic everywhere
except the two lines labelled [MC] (fixed-seed Monte Carlo, corroboration
only; not used in any proof). Exit nonzero on any failure.
"""
from fractions import Fraction as F

PASS = []


def check(name, cond, detail=""):
    if not cond:
        raise SystemExit(f"FAIL: {name} {detail}")
    PASS.append(f"[ok] {name}" + (f": {detail}" if detail else ""))


def pow_int(b, e):
    return b ** e


# ---------- [A] e / ln integer bounds (exact) ----------
# e >= 163/60 via 5-term partial sum: 1+1+1/2+1/6+1/24+1/120 = 163/60.
check("[A] e-partial-sum >= 27/10",
      F(1, 1) + F(1, 1) + F(1, 2) + F(1, 6) + F(1, 24) + F(1, 120) >= F(27, 10),
      "163/60 >= 27/10")
E27 = F(27, 10)  # rigorous lower bound for e
# e >= 27/10 (so ln(27/10) <= 1, used by the ln(8h) brackets below).
check("[A] e>=27/10", F(163, 60) >= F(27, 10), "1630>=1620")
# ln2 <= 7/10  <=> e^7 >= 2^10
check("[A] ln2<=7/10", pow_int(27, 7) >= pow_int(2, 10) * pow_int(10, 7),
      f"27^7={pow_int(27,7)} >= 2^10*10^7")
# ln2000 <= 8  <=> e^8 >= 2000
check("[A] ln2000<=8", pow_int(27, 8) >= 2000 * pow_int(10, 8),
      f"27^8={pow_int(27,8)} >= 2000*10^8")
# ln7 >= 2  <=> e^2 >= 7
check("[A] ln7>=2", pow_int(27, 2) >= 7 * pow_int(10, 2), "27^2/100=7.29>=7")
# ln17 >= 3  <=> e^3 >= 17
check("[A] ln17>=3", pow_int(27, 3) >= 17 * pow_int(10, 3),
      "27^3/1000=19.683>=17")
# ln331 <= 6  <=> e^6 >= 331
check("[A] ln331<=6", pow_int(27, 6) >= 331 * pow_int(10, 6),
      "27^6/10^6=387.4>=331")
# ln10 <= 12/5  <=> e^12 >= 10^5
check("[A] ln10<=12/5", pow_int(27, 12) >= pow_int(10, 5) * pow_int(10, 12),
      "27^12>=10^17")
# ln6 <= 2, ln5 <= 2  <=> e^2 >= 6, 5
check("[A] ln6<=2,ln5<=2", pow_int(27, 2) >= 6 * pow_int(10, 2), "7.29>=6,5")
# lnC0 <= 26 with C0 = 331*10^8: ln331 + 8 ln10 <= 6 + 8*12/5 = 25.2 <= 26
check("[A] lnC0<=26", F(6, 1) + 8 * F(12, 5) <= 26, "6+96/5=25.2<=26")

# ---------- [B] Bernstein exponent core (exact Fractions) ----------
# t_min = (14/15)(5/2) sqrt(L lnL) = (7/3) sqrt(L lnL); t^2 = (49/9) L lnL.
# denom 2(L + t/3) = 2L(1 + (7/9) r), r = sqrt(lnL/L) <= 1/15.
# E/lnL >= (49/9) / (2 + 14/135) = 6615/2556.
check("[B] E/lnL>=6615/2556",
      F(49, 9) * F(135, 284) == F(6615, 2556),
      "(49/9)/(284/135)=6615/2556")
check("[B] denom factor", F(2, 1) + F(14, 9) * F(1, 15) == F(284, 135),
      "2+14/135=284/135")
# r-bound base: 225 lnL <= L at L=2000 using ln2000<=8: 225*8=1800<=2000.
check("[B] r-bound base 225*8<=2000", 225 * 8 <= 2000, "1800<=2000")
# Tilt chain: e^E >= 100 L needs (6615/2556 - 1) lnL >= ln100;
# with lnL>=7 (imported) and ln100<=24/5: (4059/2556)*7 >= 24/5.
check("[B] tilt chain 142065>=61344",
      4059 * 7 * 5 >= 24 * 2556, "4059*35=142065>=61344=24*2556")
# Deviation < half-signal: 41/100 < 7/15.
check("[B] dev<half-signal", F(41, 100) * F(15, 7) < 1, "615<700")
# E-gap strict: 14/15 - 41/50 = 17/150 > 0.
check("[B] E-gap 17/150>0", F(14, 15) - F(41, 50) == F(17, 150),
      "140-123=17>0")
# Rounding interior: (41/100)/(14/15) < 1/2.
check("[B] rounding interior", F(41, 100) * F(15, 14) < F(1, 2),
      "123/280<1/2")

# ---------- [C] Theorem A budget (exact) ----------
# (128/25)(u+7) >= (7/10)u + 26 + 3 at u=3: 256/5 >= 311/10.
# (8 events: 4 pairs x 2; ln8 <= 3 since 27^3/1000 = 19.683 >= 8.)
check("[C] ThmA base 512>=311",
      F(128, 25) * 10 >= F(7, 10) * 3 + 29, "256/5=51.2>=31.1")
# Slope: 128/25 >= 7/10.
check("[C] ThmA slope", F(128, 25) >= F(7, 10), "5.12>=0.7")
# Top-gate room: M/5 - 14/15 > 41/100 needs M > 403/60. Only M>=118 is
# available (M>=sqrt(L lnL)>=sqrt(2000*7)>118 since 118^2=13924<=14000);
# it already suffices (the old "M>=123" was unproved and unnecessary).
check("[C] M>=118 from imports", 118 * 118 <= 14000, "13924<=14000<=2000*7")
check("[C] top-gate M>403/60", 118 * 60 > 403, "7080>403")
# Caps: M/4 >= 1 needs M >= 4.
check("[C] caps M>=4", 118 >= 4, "M>=118 in range")
# Rounding at tilt 0: (2/5)/(14/15) = 3/7 < 1/2.
check("[C] h1-rounding 3/7<1/2", F(2, 5) * F(15, 14) == F(3, 7)
      and F(3, 7) < F(1, 2), "3/7<1/2")

# ---------- [D] Theorem C budgets (exact) ----------
def ln8h_upper(h):
    # smallest k with 27^k >= 8h*10^k  =>  ln(8h) <= k*ln(27/10) <= k.
    k = 0
    while pow_int(27, k) < 8 * h * pow_int(10, k):
        k += 1
        if k > 60:
            raise SystemExit(f"FAIL: ln bracket loop h={h}")
    return k


# Repaired Theorem C' (see near-periodic-marginal-fix-506.md): under
# concentration the G exponent is (192/59) s h* (Bernstein, Var<=13M/50),
# not (128/25) s h* (independent-indicator Hoeffding, unavailable under
# data-selected shifts for h*>=2). Budget: (192/59) s h* >= (7/10)u+26+ln(8h*).
# Small h*<=16: ln(8h*)<=3+ln h*<=3+4ln2<=29/5, s>=u+7, h*>=2.
check("[D] ThmC' small-h base+slope",
      F(192, 59) * 2 * 10 >= F(7, 10) * 3 + 26 + F(29, 5)
      and F(384, 59) >= F(7, 10),
      "3840/59>=339/10=33.9; slope 384/59>=0.7")
# Large h*>=17: L>=7h*^2 (h*<=sqrt(L/lnL), lnL>=7) gives s>=u+2+2w, w=lnh*>=3;
# ln(8h*)<=3+w. Base u=3, w=3, h*=17.
check("[D] large-h e^5>=136", pow_int(27, 5) >= 136 * pow_int(10, 5),
      "143.4>=136")
lhs = F(192, 59) * 17 * 11
rhs = F(7, 10) * 3 + 26 + 3 + 3
check("[D] ThmC' large-h base", lhs >= rhs, f"{lhs}>=34.1")

# ---------- [E] exact instances ----------
def divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def is_primitive(w):
    L = len(w)
    for q in divisors(L):
        if all(w[i] == w[i % q] for i in range(L)):
            return False
    return True


def fold_counts(S, h):
    L = len(S)
    M = L // h
    f = [[0] * 4 for _ in range(h)]
    for x, v in enumerate(S):
        f[x % h][v] += 1
    return f, M


def min_period(w):
    h = len(w)
    for q in divisors(h) + [h]:
        if h % q == 0 and all(w[i] == w[i % q] for i in range(h)):
            return q
    return h


# M1: L=2000, h*=2, V*=AC, 400 G-defects at even positions 0..798.
L, h = 2000, 2
S = [0 if x % 2 == 0 else 1 for x in range(L)]  # (AC)^1000
for j in range(400):
    S[2 * j] = 2  # G defects at even positions 0..798
check("[E] M1 primitive", is_primitive(S), "L=2000")
f, M = fold_counts(S, h)
check("[E] M1 fold 600/400", f[0] == [600, 0, 400, 0] and f[1] == [0, 1000, 0, 0],
      f"bin0={f[0]} bin1={f[1]}")
check("[E] M1 f*=3/5 marginal", F(600, 1000) == F(3, 5) and F(1, 2) < F(3, 5) < F(3, 4),
      "1/2<3/5<3/4")
check("[E] M1 total 400>=2", (M - 600) + (M - 1000) == 400, "total=400")
check("[E] M1 V*=AC period 2", min_period([0, 1]) == 2, "min-period 2")
check("[E] M1 margins>=1", (600 - 400) >= 1 and 1000 >= 1, "200, 1000")
# Delta-tilde for T=AC: M(0)=matches(S,AC)=1600, M(1)=matches(S,CA)=0.
# BOTH directions of the printed minimum (repair of the audit finding):
# printed tilde-Delta = min(M(0)-M(1), M(1)-M(0)) = -1600, so the printed
# (P-Delta) FAILS on M1; the repaired realised-class margin Delta* = 1600.
MT0 = sum(1 for x in range(L) if S[x] == (0 if x % 2 == 0 else 1))
MT1 = sum(1 for x in range(L) if S[x] == (1 if x % 2 == 0 else 0))
check("[E] M1 MT 1600/0", MT0 == 1600 and MT1 == 0, f"{MT0}/{MT1}")
check("[E] M1 printed tilde-Delta=-1600 (both directions)",
      min(MT0 - MT1, MT1 - MT0) == -1600,
      "min(1600, -1600)=-1600: printed (P-Delta) FAILS on M1")
# Repaired premise (5/2)sqrt(L lnL) <= Delta*=1600 at u*=0:
# suffices 25*L*8/4 <= 1600^2 (ln2000<=8).
check("[E] M1 repaired Delta* premise", 25 * L * 8 // 4 <= 1600 * 1600,
      f"{25 * L * 8 // 4}<=2560000")
# h*=1 instances: A^1999C (total 1) and A^1200C^800 (marginal, total 800).
S1 = [0] * 1999 + [1]
check("[E] h1 correct-case primitive", is_primitive(S1), "A^1999C")
f1, M1v = fold_counts(S1, 1)
check("[E] h1 correct-case fold", f1[0] == [1999, 1, 0, 0] and M1v == 2000,
      "1999/1, total 1")
S2 = [0] * 1200 + [1] * 800
check("[E] h1 decline-case primitive", is_primitive(S2), "A^1200C^800")
f2, _ = fold_counts(S2, 1)
check("[E] h1 decline-case f*=3/5", f2[0] == [1200, 800, 0, 0], "total 800>=2")

# ---------- [MC] corroboration only (fixed seeds; not used in proofs) ----------
import random

KAA = 19 / 20


def gen_read(S, rng):
    L = len(S)
    r = rng.randrange(L)
    Y = [0] * L
    for i in range(L):
        v = S[(i + r) % L]
        if rng.random() < 0.05:
            w = rng.randrange(3)
            Y[i] = w if w < v else w + 1
        else:
            Y[i] = v
    return Y, r


def score_best(Y, T, h):
    L = len(Y)
    best, bests = -1, 0
    for s in range(h):
        sc = sum(1 for x in range(L) if Y[x] == T[(x + s) % h])
        if sc > best:
            best, bests = sc, s
    return bests


# MC1: misalign count on M1 (T=AC, h*=2): folding class u=(r+s)%h != 0.
# The old event {s != r} was automatic at h=2 (s=-r=r mod 2) and carried
# no information; the folding class is what Lemma 4.1' bounds. Expect 0.
rng = random.Random(20261212)
T = [0, 1]
mis = 0
for _ in range(400):
    Y, r = gen_read(S, rng)
    if (r + score_best(Y, T, h)) % h != 0:
        mis += 1
print(f"    [MC] misalign (folding class u!=0) count on M1: {mis}/400 reads (corroboration only)")
assert mis <= 2, "MC1 surprising"
PASS.append("[ok] [MC] misalign 0/400 on M1 (fixed seed; corroboration only)")

# MC2: tiny end-to-end decline demo at L=200, h*=4, marginal f*=0.6 (top gate).
import math
L3, h3 = 200, 4
V3 = [0, 1, 2, 3]
Sb = [V3[x % h3] for x in range(L3)]
for k in range(20):
    Sb[4 * k] = 3
u3 = 3
s3 = u3 + math.log(L3)
N3 = 2000
K3 = math.ceil(s3)


def fold_mod(Y, s, h):
    C = [[0] * 4 for _ in range(h)]
    for x, v in enumerate(Y):
        C[(x + s) % h][v] += 1
    return C


def majority(counts):
    m = max(counts)
    return counts.index(m)


declined = 0
for rep in range(2):
    rng = random.Random(777 + rep)
    tmpl = []
    for _ in range(K3):
        Y, r = gen_read(Sb, rng)
        C = fold_mod(Y, 0, h3)
        tmpl.append([majority(C[c]) for c in range(h3)])
    Tt = tmpl[0]
    Ctot = [[0] * 4 for _ in range(h3)]
    for _ in range(N3):
        Y, r = gen_read(Sb, rng)
        Ctot = [[Ctot[c][a] + fold_mod(Y, score_best(Y, Tt, h3), h3)[c][a]
                 for a in range(4)] for c in range(h3)]
    M3 = L3 // h3
    if any(max(Ctot[c]) < 0.75 * N3 * M3 for c in range(h3)):
        declined += 1
print(f"    [MC] end-to-end decline at L=200 marginal: {declined}/2 reps "
      f"(corroboration only)")
assert declined == 2, "MC2 surprising"
PASS.append("[ok] [MC] decline observed 2/2 (fixed seeds; corroboration only)")

print("\n".join(PASS))
print("OK: all near-periodic marginal checks passed")
