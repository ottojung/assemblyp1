#!/usr/bin/env python3
"""Independent finite verifier for docs/research/near-periodic-decline-audit-506.md.

Audits the claims of docs/research/near-periodic-decline-506.md at c7294279.
Standard library only. Exact integer / Fraction arithmetic except the block
labelled [numeric] (floating point, evidence only). This script was written
from the read law and the audited note's displayed formulas; it imports
neither the audited verifier nor any other shipped verifier.
"""

from fractions import Fraction as F
from itertools import product
import math

OK = []


def ok(tag, msg):
    print(f"[ok] [{tag}] {msg}")
    OK.append(tag)


ALPH = list("ACGT")
KMATCH = F(19, 20)
KMIS = F(1, 60)


def K(clean, obs):
    return KMATCH if clean == obs else KMIS


# ---------- [A] pair law and covariances, re-derived from the read law ----------
# One A-clean and one C-clean even position; T = AC.  B = observed C count,
# Z = D-sum with D_y = 1[o_y = A] - 1[o_y = C].
JOINT = {}
for o1, o2 in product(ALPH, repeat=2):
    p = K("A", o1) * K("C", o2)
    b = (o1 == "C") + (o2 == "C")
    z = ((o1 == "A") - (o1 == "C")) + ((o2 == "A") - (o2 == "C"))
    JOINT[(b, z)] = JOINT.get((b, z), F(0)) + p
assert sum(JOINT.values()) == 1
EB = sum(b * p for (b, z), p in JOINT.items())
assert EB == F(29, 30), EB
PZ = {z: sum(p for (b, zz), p in JOINT.items() if zz == z) for z in range(-2, 3)}
assert PZ[1] == F(29, 900) and PZ[2] == F(19, 1200)
assert sum(z * z * p for (b, z), p in JOINT.items()) == F(43, 225)
assert all(b == 0 for (b, z), p in JOINT.items() if z >= 1 and p > 0)
COV = {}
for z0 in (-2, -1, 0, 1, 2):
    ev = sum((1 if z >= z0 else 0) * p for (b, z), p in JOINT.items())
    ebv = sum(b * (1 if z >= z0 else 0) * p for (b, z), p in JOINT.items())
    COV[z0] = ebv - EB * ev
assert COV[1] == F(-5017, 108000) and COV[2] == F(-551, 36000)
assert COV[0] == F(-1883, 108000) and COV[-1] == F(-589, 36000) and COV[-2] == 0
assert all(v <= 0 for v in COV.values())
ok("A", "pair law exact from the read law: E[B]=29/30, P(Z=1)=29/900, "
        "P(Z=2)=19/1200, E[Z^2]=43/225; Cov_1=-5017/108000, "
        "Cov_2=-551/36000, Cov_0=-1883/108000, Cov_-1=-589/36000, "
        "Cov_-2=0 (all <= 0); B=0 on {Z>=1}")

# ---------- [B] corrected {Delta >= 0} expansion, exact on small analogues ----------
# Delta = Z_1 + W with W the sum of n-1 further iid pairs; the identity
# Cov(B,1[Delta>=0]) = sum_j Cov(B,1[Z>=j]) P(W=-j) must hold exactly.


def law_W(n):
    law = {0: F(1)}
    for _ in range(n):
        nxt = {}
        for s, p in law.items():
            for z, q in PZ.items():
                nxt[s + z] = nxt.get(s + z, F(0)) + p * q
        law = nxt
    return law


for n in (2, 3, 4, 5):
    W = law_W(n - 1)
    lhs = sum(p * b * sum(pw for w, pw in W.items() if z + w >= 0)
              for (b, z), p in JOINT.items())
    lhs -= EB * sum(p * sum(pw for w, pw in W.items() if z + w >= 0)
                    for (b, z), p in JOINT.items())
    rhs = sum(COV[j] * W.get(-j, F(0)) for j in range(-2, 3))
    assert lhs == rhs, (n, lhs, rhs)
    # keeping j in {-2,-1,0,1} (the note's 6784 formula) and dropping j=+2
    kept = sum(COV[j] * W.get(-j, F(0)) for j in (-2, -1, 0, 1))
    assert lhs <= kept, (n, lhs, kept)
    # the weaker variant that drops j=-1 as the note's text says
    weaker = sum(COV[j] * W.get(-j, F(0)) for j in (-2, 0, 1))
    assert lhs <= weaker
assert 5017 + 3 * 589 == 6784
ok("B", "corrected {Delta>=0} expansion exact for n=2..5 (exact DP): "
        "Cov(B,1[Delta>=0]) = sum_j Cov_j P(W=-j); keeping j=-1 gives the "
        "displayed 6784=5017+3*589 and the bound is valid; the text's "
        "'dropping j=-1' would give the weaker 5017 bound (both hold)")

# ---------- [C] Fourier p0, p1 recursion, and the 5017/55 threshold, exact ----------
n = 999
c = F(43, 450)
a = F(1, 10)
x = c * a * a
assert x == F(43, 45000)
assert F(996, 1) * x < 4          # T_{j+1}/T_j <= 996x/4 < 1 for j >= 3
T0 = 2 * a
T1 = n * c * 2 * a ** 3 / 3
T2 = n * (n - 1) * c ** 2 * 2 * a ** 5 / 5
T3 = n * (n - 1) * (n - 2) * c ** 3 * 2 * a ** 7 / 7
I = T0 - T1 + T2 - T3
assert I == F(8740928053223, 59062500000000)      # matches the note's value
C0 = I / F(63, 10)                                 # 2pi <= 63/10
assert C0 == F(8740928053223, 372093750000000)     # matches the note's value
q0, q1, q2 = PZ[0], PZ[1], PZ[2]
assert q0 + 2 * q1 + 2 * q2 == 1
assert q1 / (1 - q0) == F(58, 173)
assert q0 ** 999 <= F(1, 2 ** 100)                 # exact big-integer check
B1 = C0 * F(58, 173) * (1 - F(1, 2 ** 100))
S = 1883 * C0 + 6784 * B1
assert S >= F(5017, 55)
ok("C", f"Fourier p0 >= c0 = {C0} = {float(C0):.7f} (I = {I} = "
        f"{float(I):.7f}, alternating terms decreasing); p1 >= {float(B1):.7f} "
        f"by the exact recursion with q0^999 <= 2^-100; 1883c0+6784b1 = "
        f"{float(S):.4f} >= 5017/55 = {float(F(5017, 55)):.4f} exact: "
        f"per-read bias >= 5017/11880")

# ---------- [D] decline algebra and budget, exact ----------
# uniform bracket pieces: h<=16 uses 16 ln64/4000 <= 16*4.2/4000;
# h>=17 uses ln(4h)/(14h) <= ln68/238 <= 4.23/238 = 423/23800.
assert F(16 * 42, 40000) <= F(423, 23800)
assert F(9, 4) * F(423, 23800) <= F(1, 25)          # tilt^2/M^2 <= 1/25
assert F(3, 4) - F(1, 2) - F(1, 60) - F(1, 5) == F(1, 30)
# N/450 >= (16*2000/450)(u+lnL) >= 0.7u + 25 at u=3, lnL>7
assert F(16 * 2000 * 10, 450) >= F(7, 10) * 3 + 25
assert F(16 * 2000, 450) >= F(7, 10)
assert 1957 ** 25 >= 331 * 10 ** 8 * 720 ** 25      # ln C0 <= 25
ok("D", "decline budget exact: tilt<=M/5, gap>=M/30, exp(-N/450) <= "
        "2^-u/C0 (base 6400/9 >= 27.1, u-slope 640/9 >= 0.7)")

# ---------- [E] flat instance folds, totals, and instance budgets, exact ----------
L = 2000
SFLAT = [("A" if i % 2 == 0 else "C") if i < 1000
         else ("C" if i % 2 == 0 else "A") for i in range(L)]
HDIV = [1, 2, 4, 5, 8, 10, 16]
assert all(L % h == 0 for h in HDIV)
FMAX = {}
TOTAL = {}
for h in HDIV:
    M = L // h
    worst = 0
    total = 0
    for c in range(h):
        cnt = {}
        for j in range(M):
            y = (c + j * h) % L
            cnt[SFLAT[y]] = cnt.get(SFLAT[y], 0) + 1
        mx = max(cnt.values())
        worst = max(worst, mx)
        total += M - mx
    FMAX[h] = (worst, M)
    TOTAL[h] = total
assert [FMAX[h] for h in HDIV] == [(1000, 2000), (500, 1000), (250, 500),
                                  (200, 400), (125, 250), (100, 200), (63, 125)]
assert all(TOTAL[h] == 1000 for h in HDIV if h != 16) and TOTAL[16] == 992
assert all(TOTAL[h] >= 2 for h in HDIV)
# h=16: tilt^2 <= (9/4)(4.2/250), gap = 3/4-63/125-1/60-39/200 = 103/3000
assert F(9, 4) * F(42, 2500) <= F(39 * 39, 200 * 200)
assert F(3, 4) - F(63, 125) - F(1, 60) - F(39, 200) == F(103, 3000)
assert 2 * 320000 * 103 * 103 >= F(271, 10) * 3000 * 3000      # >= 27.1 nats
# h=1: tilt <= 57 (1.5 sqrt(1000 ln4) <= 57 via ln4 <= 1.4), gap >= 400
assert F(3, 2) * F(3, 2) * 1000 * F(14, 10) <= 57 * 57
assert 1000 + F(2000, 60) + 57 <= 1500 - 400
assert 2 * 320000 * 400 * 400 >= F(271, 10) * 2000 * 2000
ok("E", "flat instance exact: f*=1/2 for h<=10 and h=1, f*=63/125 at h=16; "
        "folded totals 1000 (h<=10) and 992 (h=16), all >= 2 (every q "
        "wrong); h=16 gap 103/3000 exponent >=754 nats; h=1 gap >=400 "
        "exponent >=25600 nats")

# ---------- [F] read ceiling, exact integer arithmetic ----------
# selection 2 sqrt(L) * 7000 s + seeds + consensus <= 331 L s + 2 sqrt(L) + 2
assert 14000 ** 2 <= 314 ** 2 * 2000               # 14000 sqrt(L) <= 314 L
assert 331 * 2000 * 10 + 90 + 2 <= 350 * 2000 * 10  # 2 sqrt(2000) <= 90
ok("F", "read ceiling exact: 14000 sqrt(L) <= 314L at L=2000; "
        "331Ls + 2sqrt(L) + 2 <= 350Ls at L=2000, s=10 (guard range)")

# ---------- [numeric] uniform bracket grid (evidence only) ----------
worst = 0.0
arg = None
for LL in (2000, 2001, 2500, 5000, 20000, 100000):
    for h in range(1, int(math.sqrt(LL / math.log(LL))) + 1):
        if LL % h == 0:
            r = h * math.log(4 * h) / (2 * LL)
            if r > worst:
                worst, arg = r, (LL, h)
print(f"    [numeric] worst h ln(4h)/(2L) = {worst:.6f} at {arg} "
      f"(bracket 423/23800 = {423 / 23800:.6f}; evidence only)")
assert worst <= 423 / 23800

# ---------- [numeric] DP corroboration of the p0, p1 bounds ----------
law = {0: 1.0}
for _ in range(999):
    nxt = {}
    for s, p in law.items():
        for z, q in PZ.items():
            nxt[s + z] = nxt.get(s + z, 0.0) + p * float(q)
    law = nxt
print(f"    [numeric] float DP: p0(W_999) = {law[0]:.6f} >= c0 = "
      f"{float(C0):.6f}; p1(W_999) = {law[1]:.6f} >= b1 = {float(B1):.6f} "
      f"(corroboration only)")
assert float(C0) <= law[0] and float(B1) <= law[1]

print("OK: all independent near-periodic decline audit checks passed")
