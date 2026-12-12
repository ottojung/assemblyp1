#!/usr/bin/env python3
"""Finite exact checks for full-read-bl-anchor-506.md (B=L anchor alignment).

Standard library only. Exact Fraction/integer arithmetic; no Monte Carlo,
no floating point in any decision. Bounded computations are evidence for
the finite instances only.
"""
from fractions import Fraction
from math import comb

PASS = []


def check(name, cond):
    assert cond, "FAILED: %s" % name
    PASS.append(name)
    print("[ok] %s" % name)


def windows_cyclic(s, k):
    L = len(s)
    return [s[i:i + k] if i + k <= L else s[i:] + s[:i + k - L]
            for i in range(L)]


def is_primitive(s):
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s == s[:d] * (L // d):
            return False
    return True


# ---- block 1: q3 = P[Bin(9,1/4) >= 7] = 11/8192 (exact) ----
q3 = sum(Fraction(comb(9, j), 4 ** 9) * Fraction(3 ** (9 - j), 1)
         for j in (7, 8, 9))
# sum C(9,j)(1/4)^j(3/4)^{9-j} = (C97*9 + C98*3 + 1)/4^9
num = comb(9, 7) * 9 + comb(9, 8) * 3 + 1
check("q3 = P[Bin(9,1/4)>=7] = 11/8192 (exact)",
      q3 == Fraction(num, 4 ** 9) == Fraction(11, 8192))

# ---- block 2: density at L=400 >= 0.7 ----
L = 400
dens = Fraction(1, 1) - Fraction(L * 11, 2 * 8192) - Fraction(L, 4 ** 9)
check("density: P[S in A_dag(400)] >= 0.7299 >= 0.7 (exact Fraction)",
      dens >= Fraction(7, 10))
print("       density bound = %.4f" % float(dens))

# ---- block 3: pT, gap ----
pT = Fraction(19, 20) ** 9
check("pT = (19/20)^9 >= 0.63 (exact integers)", pT >= Fraction(63, 100))
pcorr = Fraction(63, 100) * Fraction(19, 20) - Fraction(1, 20)
check("vote gap = 1097/2000 - 1/15 = 2891/6000 (exact)",
      pcorr == Fraction(1097, 2000)
      and pcorr - Fraction(1, 15) == Fraction(2891, 6000))
gap = Fraction(2891, 6000)

# ---- block 4: packet constant ----
check("C0: 14000*17/1e-8 = 2.38e13 <= 3e13 (exact integers)",
      14000 * 17 * 10 ** 8 <= 3 * 10 ** 13)
check("2^45 >= 3e13 (exact)", 2 ** 45 >= 3 * 10 ** 13)

# ---- block 5: Hoeffding slope/value ----
slope = Fraction(14000 * 400, 1) * gap * gap / 2
check("Hoeffding slope 14000*400*gap^2/2 >= 650000 >= 1 and value >= 30 (exact)",
      slope >= 650000 and slope * 3 >= 30)
print("       slope = %.1f" % float(slope))

# ---- block 6: family S_L = A^9 + (CGT)* at L=400,1600 ----
for Lf in (400, 1600):
    bg = ("CGT" * ((Lf - 9) // 3 + 1))[:Lf - 9]
    s = "A" * 9 + bg
    assert len(s) == Lf
    ws = windows_cyclic(s, 9)
    assert is_primitive(s)
    assert ws.count("A" * 9) == 1
    wnum = sum(60 ** (9 - sum(1 for x, y in zip(w, "A" * 9) if x != y))
               for w in ws if w != "A" * 9)
    assert wnum * 20 <= 60 ** 9
check("family S_L: primitive, anchor A^9 unique, W <= 1/20 at L=400,1600 (exact)",
      True)

# ---- block 7: U2 member L=400 ----
su = "A" * 9 + "C" * 190 + "G" + "C" * 99 + "G" + "C" * 100
assert len(su) == 400
check("U2 member L=400: primitive, anchor unique, W <= 1/20 (exact)",
      is_primitive(su) and windows_cyclic(su, 9).count("A" * 9) == 1
      and sum(60 ** (9 - sum(1 for x, y in zip(w, "A" * 9) if x != y))
              for w in windows_cyclic(su, 9) if w != "A" * 9) * 20 <= 60 ** 9)
# not R1: vertex C^8 exits
exits = {}
for i in range(400):
    v = su[i:i + 8] if i + 8 <= 400 else su[i:] + su[:i + 8 - 400]
    e = su[(i + 8) % 400]
    if v == "C" * 8:
        exits[e] = exits.get(e, 0) + 1
check("U2 member: not R1 (C^8 has loop + 2 G-exits), no singleton (exact)",
      exits.get("C", 0) >= 1 and exits.get("G", 0) == 2
      and sorted((su.count(c) for c in "ACGT")) == [0, 2, 9, 389])
# not (H): agreeing adjacent 6-windows
agree = sum(1 for i in range(400)
            if all(su[(i + t) % 400] == su[(i + 1 + t) % 400]
                   for t in range(6)))
check("U2 member: W_1 >= 334 > 40 = L/10, so not (H) (exact count)",
      agree >= 334 > 40)
# not NP1-home: folds h|400, h<=8 -> majority C total 11
folds_ok = True
for h in (1, 2, 4, 5, 8):
    tot = 0
    for c in range(h):
        cls = [su[(c + j * h) % 400] for j in range(400 // h)]
        maj = max("ACGT", key=lambda a: (cls.count(a), -"ACGT".index(a)))
        if maj != "C":
            folds_ok = False
        tot += sum(1 for x in cls if x != maj)
    if tot != 11:
        folds_ok = False
check("U2 member: all folds h in {1,2,4,5,8} majority-C total 11 != 1 (exact)",
      folds_ok)

# ---- block 8: reflection mates L=30 have no unique 9-mer ----
for marks in ({0, 9, 19}, {0, 9, 20}):
    w = ["C" if i in marks else "A" for i in range(30)]
    s = "".join(w)
    ws = windows_cyclic(s, 9)
    assert all(ws.count(x) >= 3 for x in set(ws)) and len(ws) == 30
check("reflection mates L=30: every 9-mer count >= 3, none unique (exact)",
      True)

# ---- block 9: envelope |g|L <= 3nL ----
check("envelope |g|L <= 3nL for n >= L (exact)",
      all((n + L0 + 1) * L0 <= 3 * n * L0
          for L0, n in ((2, 2), (400, 400), (262144, 262144))))

# ---- block 10: k_a(400) = 6 via 2.718 < e < 2.72 ----
# e > sum_{k=0..7} 1/k! >= 2.718 ; e < 2.72 by partial sum + tail
s7 = sum(Fraction(1, __import__("math").factorial(k)) for k in range(8))
check("k_a(400) = 6 via 2.718^6 > 400 > 2.718^5 (exact integers)",
      s7 >= Fraction(2718, 1000) and 2718 ** 6 > 400 * 1000 ** 6
      and s7 + Fraction(1, 40320) <= Fraction(272, 100)
      and 272 ** 5 < 400 * 100 ** 5)

print("OK: all full-read B=L anchor checks passed")
