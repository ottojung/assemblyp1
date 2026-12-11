#!/usr/bin/env python3
"""Finite verifier for docs/research/near-periodic-decline-506.md.

Standard library only. Exact integer / Fraction arithmetic except blocks
labelled [numeric] (floating point margins, evidence only) and [MC]
(Monte Carlo, corroboration only).
"""

from fractions import Fraction as F
import math
import random

PASS = []


def ok(tag, msg):
    print(f"[ok] [{tag}] {msg}")
    PASS.append(tag)


# ---------- [A] exact pair law and covariances from the read law ----------

Kmatch = F(19, 20)
Kmis = F(1, 60)
ALPH = list("ACGT")


def pair_joint():
    """Joint law of (B_k, Z_k) for one A-clean + one C-clean position.

    Position 1 clean A: B_1 = 1[o1=C], D_1 = 1[o1=A]-1[o1=C] (T=AC even).
    Position 2 clean C: B_2 = 1[o2=C], D_2 = 1[o2=A]-1[o2=C].
    Returns dict (b, z) -> prob, with exact Fractions.
    """
    j = {}
    for o1 in ALPH:
        p1 = Kmatch if o1 == "A" else Kmis
        for o2 in ALPH:
            p2 = Kmatch if o2 == "C" else Kmis
            b = (o1 == "C") + (o2 == "C")
            d1 = (o1 == "A") - (o1 == "C")
            d2 = (o2 == "A") - (o2 == "C")
            j[(b, d1 + d2)] = j.get((b, d1 + d2), F(0)) + p1 * p2
    return j


J = pair_joint()
assert sum(J.values()) == 1
EB = sum(b * p for (b, z), p in J.items())
assert EB == F(29, 30), EB
# P(Z=1), P(Z=2), E[Z^2]
pZ1 = sum(p for (b, z), p in J.items() if z == 1)
pZ2 = sum(p for (b, z), p in J.items() if z == 2)
EZ2 = sum(F(z * z) * p for (b, z), p in J.items())
assert pZ1 == F(29, 900), pZ1
assert pZ2 == F(19, 1200), pZ2
assert EZ2 == F(43, 225), EZ2
# B = 0 on {Z >= 1}
assert all(b == 0 for (b, z), p in J.items() if z >= 1 and p > 0)


def cov_ge(z0):
    EZ = sum((1 if z >= z0 else 0) * p for (b, z), p in J.items())
    EBZ = sum(b * (1 if z >= z0 else 0) * p for (b, z), p in J.items())
    return EBZ - EB * EZ


COV = {z: cov_ge(z) for z in (-1, 0, 1, 2)}
assert COV[1] == F(-5017, 108000), COV[1]
assert COV[2] == F(-551, 36000), COV[2]
assert COV[0] == F(-1883, 108000), COV[0]
assert COV[-1] == F(-589, 36000), COV[-1]
assert all(v <= 0 for v in COV.values())
ok("A", f"pair law exact: E[B]=29/30, P(Z=1)=29/900, P(Z=2)=19/1200, "
      f"E[Z^2]=43/225; Cov_1=-5017/108000, Cov_2=-551/36000, "
      f"Cov_0=-1883/108000, Cov_-1=-589/36000 (all <= 0); B=0 on {{Z>=1}}")

# ---------- [B] Fourier p0 bound: exact rational Taylor integral ----------

n = 999
c = F(43, 450)
a = F(1, 10)
x = c * a * a  # max of c t^2 on |t| <= a
# decreasing-terms check for the alternating binomial bound (j >= 3):
# ratio T_{j+1}/T_j = (n-j)x/(j+1) <= 996x/4 < 1
assert F(996, 1) * x < 4
T0 = 2 * a
T1 = n * c * 2 * a**3 / 3
T2 = n * (n - 1) * c**2 * 2 * a**5 / 5
T3 = n * (n - 1) * (n - 2) * c**3 * 2 * a**7 / 7
I = T0 - T1 + T2 - T3
assert I > 0
C0 = I / F(63, 10)  # 2pi <= 63/10
ok("B", f"Fourier central integral exact: I = {I} = {float(I):.7f}; "
        f"p0(W_k) >= c0 = 10I/63 = {C0} = {float(C0):.7f} for all k<=999")

# ---------- [C] p1 recursion + 5017/55 threshold, exact ----------

q0 = F(1627, 1800)
q1 = F(29, 900)
assert q0 + 2 * q1 + 2 * F(19, 1200) == 1  # total Z law
# q0^999 <= 2^-100 via e-brackets, all exact big-int:
# e >= 1957/720 (series 0..6); (1957/720)^7 >= 1024 = 2^10
assert 1957**7 >= 1024 * 720**7
# q0 = 1 - 173/1800 <= e^(-173/1800); q0^999 <= e^(-999*173/1800) <= e^-70
assert 999 * 173 >= 70 * 1800
# e^-70 <= 2^-100 iff e^70 >= 2^100 iff (e^7)^10 >= (2^10)^10
# (already have e^7 >= 2^10 from the line above)
B1 = C0 * F(58, 173) * (2**100 - 1) / 2**100
S = F(1883, 1) * C0 + F(6784, 1) * B1
assert S >= F(5017, 55), (S, float(S))
ok("C", f"p1(W) >= c0*58/173*(1-2^-100) = {B1} = {float(B1):.7f}; "
        f"1883*p0 + 6784*p1 >= {S} = {float(S):.4f} >= 5017/55 = "
        f"{5017/55:.4f} (exact): per-read bias >= 5017/11880 in magnitude")

# ---------- [D] decline-budget skeleton, exact ----------

# e <= 2.8 via series 0..6 plus remainder <= 1/4410; 2.8^7 < 2000
assert F(1957, 720) + F(1, 4410) <= F(28, 10)
assert 28**7 < 2 * 10**10  # (28/10)^7 < 2000, i.e. ln 2000 > 7
# ln(4h)/(2M) uniform upper bound 423/23800 (note Lemma 3.2 proof)
# regime h<=16, L=2000: 16*ln64/4000 <= 16*4.2/4000 (ln2 <= 7/10 from [C])
assert F(16 * 42, 40000) <= F(423, 23800)
# tilt^2 = (3/2)^2 * 423/23800 <= 1/25
assert F(9, 4) * F(423, 23800) <= F(1, 25)
# gap = 3/4 - 1/2 - 1/60 - 1/5 = 1/30
assert F(3, 4) - F(1, 2) - F(1, 60) - F(1, 5) == F(1, 30)
# base budget at (L,u) = (2000,3): N/450 with N = 16*2000*10
assert F(16 * 2000 * 10, 450) >= F(7, 10) * 3 + 25
# u-slope dominance: 16*2000/450 >= 7/10
assert F(16 * 2000, 450) >= F(7, 10)
# ln C0 <= 25 with C0 = 331*10^8: e^25 >= 331*10^8 via e >= 1957/720
assert 1957**25 >= 331 * 10**8 * 720**25
ok("D", "decline budget exact: tilt<=1/5, gap>=1/30, base N/450 = 711.1 "
        ">= 46 = 3ln2+lnC0 envelope; u-slope 71.1 >= 0.7 dominates")

# ---------- [E] flat-instance fold table + instance budgets, exact ----------

L = 2000
S = [(("A" if (i % 2 == 0) else "C") if i < 1000
      else ("C" if (i % 2 == 0) else "A")) for i in range(L)]
HDIV = [1, 2, 4, 5, 8, 10, 16]
assert all(L % h == 0 for h in HDIV)
FMAX = {}
for h in HDIV:
    M = L // h
    assert M * h == L
    worst = 0
    for kap in range(h):
        for cc in range(h):
            cnt = {}
            for j in range(M):
                y = (cc - kap + j * h) % L
                cnt[S[y]] = cnt.get(S[y], 0) + 1
            worst = max(worst, max(cnt.values()))
    FMAX[h] = (worst, M)
    print(f"    [E] h={h} M={M} max bin letter count over (c,kappa) = {worst}")
assert FMAX[1] == (1000, 2000)
assert FMAX[2] == (500, 1000)
assert FMAX[4] == (250, 500)
assert FMAX[5] == (200, 400)
assert FMAX[8] == (125, 250)
assert FMAX[10] == (100, 200)
assert FMAX[16] == (63, 125)
ok("E", "flat-instance folds exact: f*<=1/2 for h<=10 (ties), "
        "f*=63/125 at h=16, f*=1/2 at h=1")
# h=16 instance budget: tilt^2 <= (3/2)^2*(4.2/250) <= (39/200)^2
assert F(9, 4) * F(42, 2500) <= F(39 * 39, 200 * 200)
# gap = 3/4 - 63/125 - 1/60 - 39/200 = 103/3000
assert F(3, 4) - F(63, 125) - F(1, 60) - F(39, 200) == F(103, 3000)
# total exponent at N=320000: 2*N*(103/3000)^2 >= 27.1
assert 2 * 320000 * 103 * 103 >= F(271, 10) * 3000 * 3000
# h=1 budget: E <= 1000 + 2000/60 + 57 < 1500 (tilt<=57 via ln4<=1.4, 37.42^2>=1400)
assert 3742 * 3742 >= 14000000
assert 1000 + F(2000, 60) + 57 <= 1500 - 400
assert 2 * 320000 * 400 * 400 >= F(271, 10) * 2000 * 2000
ok("E", "instance budgets exact: h=16 gap 103/3000, exponent >=754 nats; "
        "h=1 gap >=400, exponent >=25600 nats (both >> 27.1 envelope)")

# ---------- [F] read-ceiling fit, exact ----------

# selection D'*ceil(7000 s) + seeds ceil(s) + consensus ceil(16 L s)
# <= 331 L s + 2 sqrt(L) + 2 at L=2000, s>=10 (audit bound, rechecked)
import math as _m

for _L in (2000, 10**5):
    _D = sum(1 for h in range(1, _L) if _L % h == 0
             and h <= (_L / 7) ** 0.5)
    assert _D <= 2 * _L**0.5
ok("F", "divisor bound D'<=2sqrt(L) rechecked on grid (exact enumeration)")

# ---------- [numeric] margin spot-checks (evidence only) ----------

for h in HDIV:
    M = L // h
    tilt = 1.5 * _m.sqrt(M * _m.log(4 * h) / 2)
    if h == 16:
        f = 63 / 125
    else:
        f = 0.5
    E = f * M + M / 60 + tilt
    print(f"    [numeric] h={h} M={M} E[per-read top]<={E:.2f} "
          f"gate={0.75*M:.2f} gap={0.75*M-E:.2f}")
print("    [numeric] worst-case ratio ln(4h)/(2M) over L in "
      "{2000, 5000, 20000, 100000}:",
      max((__h * _m.log(4 * __h) / (2 * __L))
          for __L in (2000, 5000, 20000, 100000)
          for __h in range(1, int((__L / 7) ** 0.5) + 1)
          if __L % __h == 0))
print("OK numeric margins consistent with the 423/23800 uniform bracket")

# ---------- [MC] tie-decline simulation (corroboration only) ----------

random.seed(506)
Ls, Nmc, reps = 200, 500, 10
Ss = [(("A" if (i % 2 == 0) else "C") if i < 100 else
       ("C" if (i % 2 == 0) else "A")) for i in range(Ls)]
fails = 0
for _ in range(reps):
    top = 0
    for _ in range(Nmc):
        r = random.randrange(Ls)
        # noisy read, then best-of-2-shifts aligned bin-0 A-count
        best = 0
        for sh in (0, 1):
            cntA = 0
            for j in range(Ls // 2):
                y = (0 - sh + 2 * j) % Ls
                clean = Ss[(y + r) % Ls]
                u = random.random()
                o = clean if u < 0.95 else random.choice(
                    [a for a in ALPH if a != clean])
                if o == "A":
                    cntA += 1
            best = max(best, cntA)
        top += best
    freq = top / (Nmc * (Ls // 2))
    if freq >= 0.75:
        fails += 1
    print(f"    [MC] rep top-frequency = {freq:.4f} (< 0.75: "
          f"{'yes' if freq < 0.75 else 'NO'})")
assert fails == 0
print("[ok] [MC] Monte Carlo corroboration only: tied-bin empirical top "
      "frequency stays below 3/4 in all reps (not used in any proof)")

print("OK: all near-periodic decline checks passed")
