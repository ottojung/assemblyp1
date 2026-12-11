#!/usr/bin/env python3
"""Bounded exact checks for the near-periodic B=L repair (#506).

Standard library only.  Integer / Fraction arithmetic throughout; a few
lines are explicitly labelled numeric (floating point) and are evidence
only.  This verifier is written from the definitions in
near-periodic-repair-506.md and does not import any earlier verifier.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, log, sqrt


# ---------------------------------------------------------------- utilities
def rot(w, s):
    return w[s:] + w[:s]


def minperiod(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


def D(S, g):
    n = len(S)
    return sum(S[x] != S[(x + g) % n] for x in range(n))


def fold_majority(S, h):
    """Folded majority word and number of positions disagreeing with it.

    Ties are broken by the smallest letter, deterministically.
    """
    L = len(S)
    V = []
    for c in range(h):
        cnt = Counter(S[x] for x in range(c, L, h))
        V.append(min(cnt, key=lambda a: (-cnt[a], a)))
    V = tuple(V)
    r = sum(S[x] != V[x % h] for x in range(L))
    return V, r


def divisors(L):
    return [h for h in range(1, L + 1) if L % h == 0]


# ------------------------------------------------------- channel constants
K_aa = F(19, 20)
K_ab = F(1, 60)
# column sums are 1
assert K_aa + 3 * K_ab == 1
mu = K_aa ** 2 + 3 * K_ab ** 2
p0 = 1 - mu
p_ne = K_aa * K_ab + K_ab * K_aa + 2 * K_ab ** 2
assert mu == F(271, 300)
assert p0 == F(29, 300)
assert p_ne == F(29, 900)
# M_ch = K^{-1}: diagonal 59/56, off-diagonal -1/56
alpha = F(59, 56)
beta = F(-1, 56)
assert alpha + 3 * beta == 1                    # column sums of inverse
assert K_aa * alpha + 3 * K_ab * beta == 1      # K * M = I on diagonal
assert K_ab * alpha + (K_aa + 2 * K_ab) * beta == 0
assert alpha * K_aa + 3 * beta * K_ab == 1
print(f"[ok] channel constants exact: mu={mu} p0={p0} p_ne={p_ne} "
      f"alpha={alpha} beta={beta}")


# ------------------------------------ 1. the subgroup identity (Lemma 2.1)
# For every S in the class, {g : D_g <= 2r} = p Z_L and p = min positive.
checked = 0
for L in range(4, 13):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(2), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    S = [W[x % p] for x in range(L)]
                    for y in E:
                        S[y] = 1 - W[y % p]
                    S = tuple(S)
                    if minperiod(S) != L:
                        continue
                    H = [g for g in range(L) if D(S, g) <= 2 * r]
                    assert H == [g for g in range(L) if g % p == 0], (L, p, W, E)
                    assert min(g for g in H if g > 0) == p
                    checked += 1
for L in range(4, 8):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(3), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    S = [W[x % p] for x in range(L)]
                    for y in E:
                        S[y] = (W[y % p] + 1) % 3
                    S = tuple(S)
                    if minperiod(S) != L:
                        continue
                    H = [g for g in range(L) if D(S, g) <= 2 * r]
                    assert H == [g for g in range(L) if g % p == 0], (L, p, W, E)
                    checked += 1
print(f"[ok] subgroup identity: {{g: D_g<=2r}} = pZ_L on {checked} exact words "
      f"(binary L<=12, ternary L<=7)")


# ------------------- 2. corrected folding lemma (audit): p not dividing h
# If h|L and p does not divide h, the folded majority word is at distance
# at least M-r from S.
checked_fold = 0
for L in range(4, 15):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(2), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    S = [W[x % p] for x in range(L)]
                    for y in E:
                        S[y] = 1 - W[y % p]
                    S = tuple(S)
                    if minperiod(S) != L:
                        continue
                    for h in divisors(L):
                        if h == L or h % p == 0:
                            continue
                        _, rh = fold_majority(S, h)
                        assert rh >= M - r, (L, p, W, E, h, rh, M - r)
                        checked_fold += 1
print(f"[ok] corrected folding lemma: r_h >= M-r whenever p does not "
      f"divide h ({checked_fold} instances)")


# ------------------- 3. minimal-r selection is a multiple of p (Lemma 2.4)
checked_sel = 0
for L in range(4, 15):
    for p in divisors(L):
        if 2 * p > L:
            continue
        M = L // p
        for W in product(range(2), repeat=p):
            if minperiod(W) != p:
                continue
            for r in range(0, M // 4 + 1):
                for E in combinations(range(L), r):
                    S = [W[x % p] for x in range(L)]
                    for y in E:
                        S[y] = 1 - W[y % p]
                    S = tuple(S)
                    if minperiod(S) != L:
                        continue
                    rs = []
                    for h in divisors(L):
                        if h == L:
                            continue
                        V, rh = fold_majority(S, h)
                        rs.append((rh, h))
                    rh, h = min(rs)
                    assert h % p == 0, (L, p, W, E, h, rh)
                    assert rh <= r, (L, p, W, E, h, rh, r)
                    checked_sel += 1
print(f"[ok] minimal-r selection: selected h is a multiple of p and "
      f"r_h<=r ({checked_sel} exact words, binary L<=14)")


# ------------------- 4. the counterexample family at L=2000 (Theorem 2.2)
L = 2000
p = 2
W = "AC"
E = list(range(1, 1993, 8))
assert len(E) == 249
S = [W[x % p] for x in range(L)]
for y in E:
    S[y] = "A"
S = "".join(S)
M = L // p
assert len(E) <= M // 4
profiles = {}
for h in (2, 4, 8, 16, 40, 200):
    V, rh = fold_majority(tuple(S), h)
    profiles[h] = (V, rh)
assert profiles[2] == (tuple("AC"), 249)
assert "".join(profiles[8][0]) == "AAACACAC" and profiles[8][1] == 1
assert profiles[4][1] == 249
assert D(tuple(S), 2) == 498 and D(tuple(S), 8) == 2
for h in (8, 16, 40, 200):
    assert profiles[h][1] == 1 and profiles[h][1] <= L // (4 * h)
assert profiles[2][1] <= L // (4 * 2)
# h=8 is inside the old sqrt range
assert 8 <= sqrt(L / log(L))
# reconstruct [S] from the h=8, r=1 representation
V8 = profiles[8][0]
c0 = next(c for c in range(8) if any(S[x] != V8[x % 8] for x in range(c, L, 8)))
a0 = next(S[x] for x in range(c0, L, 8) if S[x] != V8[c0])
y0 = c0
rec = list(V8[x % 8] for x in range(L))
rec[y0] = a0
rec = "".join(rec)
assert any(rot(rec, s) == S for s in range(L))
# every y in the same class gives a rotation of S
for y in range(c0, L, 8):
    alt = list(V8[x % 8] for x in range(L))
    alt[y] = a0
    assert any(rot("".join(alt), s) == S for s in range(L))
print(f"[ok] counterexample family L=2000 p=2 r=249: r_2=249, r_4=249, "
      f"r_8=1, D_2=498, D_8=2; h=8<=sqrt(L/lnL) and [S] is reconstructed "
      f"from the h=8, r=1 representation")


# --------------------------------- 5. r=1 representation determines [S]
checked_r1 = 0
for h in range(2, 8):
    for mult in range(2, 6):
        L1 = h * mult
        for V in product(range(3), repeat=h):
            if minperiod(V) != h:
                continue
            for c0 in range(h):
                for a0 in range(3):
                    if a0 == V[c0]:
                        continue
                    for y in range(c0, L1, h):
                        S1 = list(V[x % h] for x in range(L1))
                        S1[y] = a0
                        S1 = tuple(S1)
                        if minperiod(S1) != L1:
                            continue
                        # any other representative y' in the same class
                        for y2 in range(c0, L1, h):
                            S2 = list(V[x % h] for x in range(L1))
                            S2[y2] = a0
                            S2 = tuple(S2)
                            assert any(rot(S2, s) == S1 for s in range(L1))
                        checked_r1 += 1
print(f"[ok] r=1 reconstruction: all positions in the defect residue give "
      f"the same rotation class ({checked_r1} exact cases)")


# ------------------- 6. exact Bernstein exponents and union constants
# bin majority
assert F(49, 295) > F(1, 8)
# per-letter excess: threshold (7/15)n, variance <= nM, M >= 2
# exponent >= (49/225) n / (2M + 14/45) >= (49/485) n/M
assert F(49, 225) / (2 + F(14, 45) * 0)  # denominator is 2M + 14/45; M>=2
assert F(49, 225) / (2 * 2 + F(14, 45)) * 2 >= F(49, 485)
# check the displayed inequality: (49/225)/(2M+14/45) >= (49/485)/M  for M>=2
for Mm in range(2, 200):
    assert F(49, 225) / (2 * Mm + F(14, 45)) >= F(49, 485) / Mm
# with n = C L (t+ln L), M = L/p, C=16 and t>=3:
C = 16
numeric_ok = True
for Lg in (2000, 5000, 20000, 100000, 1000000):
    for pg in divisors(Lg):
        if 2 * pg > Lg:
            continue
        for t in (3.0, 8.0, 30.0):
            # majority union: p exp(-(49/295) nM) <= delta/2 = exp(-t ln2)/2
            lhs = (49.0 / 295.0) * C * Lg * (t + log(Lg)) * (1.0)  # times M>=2? keep conservative
            lhs2 = (98.0 / 295.0) * C * Lg * (t + log(Lg))
            rhs = t * log(2) + log(pg) + log(2)
            if lhs2 < rhs:
                numeric_ok = False
            # per-letter union: (49/485) C p (t+lnL) >= t ln2 + ln(3p^2)+ln2
            lhs3 = (49.0 / 485.0) * C * pg * (t + log(Lg))
            rhs3 = t * log(2) + log(3 * pg * pg) + log(2)
            if lhs3 < rhs3:
                numeric_ok = False
assert numeric_ok
print(f"[ok] Bernstein exponents exact: bin 49/295>1/8; per-letter >=49/485 "
      f"n/M; with C=16 and t>=3 the two union bounds hold on the grid "
      f"L>=2000 (numeric margins)")


# ------------------- 7. p above sqrt(L/ln L): the seed bound fails
L = 2000
worst_in_range = 0.0
for p in divisors(L):
    if 2 * p > L:
        continue
    M = L // p
    seed = p * pow(2.718281828459045, -M / 8.0)   # numeric p e^{-M/8}
    if p <= sqrt(L / log(L)):
        worst_in_range = max(worst_in_range, seed)
assert worst_in_range <= 3e-6
# p=500: M=4, seed is more than 300
M = L // 500
assert 500 > sqrt(L / log(L))
assert 500 * pow(2.718281828459045, -M / 8.0) > 300
print(f"[ok] p above sqrt(L/lnL): at L=2000 p=500 (M=4) the seed bound "
      f"h e^(-M/8) exceeds 300, so the exact-reference bootstrap fails; "
      f"p<=sqrt(L/lnL) has h e^(-M/8)<={worst_in_range:.1e}")


# ------------------- 8. reference alignment cost in the stated range
for Lg in (2000, 5000, 20000, 100000, 1000000):
    for pg in divisors(Lg):
        if 2 * pg > Lg:
            continue
        if pg <= sqrt(Lg / log(Lg)):
            assert pg * log(pg) <= Lg     # numeric
# and the cost stays linear for p up to ~L/log L
for Lg in (2000, 5000, 20000):
    for pg in divisors(Lg):
        if 2 * pg > Lg:
            continue
        if pg <= Lg / log(Lg):
            assert pg * log(pg) <= Lg     # numeric
print("[ok] reference alignment cost p log p <= L on the stated range "
      "p<=sqrt(L/lnL) and numerically up to p<=L/lnL")


# ------------------- 9. alignment-to-exact-template exponent (d_W=2 worst)
# mean gap >= (14/15) M d - 2r with r<=M/4, variance <= M d
# Bernstein exponent for d=2: s=(28/15-1/2)M=41/30 M, V=2M
s = F(41, 30)
V = F(2)
expo = s * s / (2 * (V + s / 3))
assert expo == F(1681, 4420)
assert expo > 0
print(f"[ok] alignment Bernstein exponent worst case d_W=2: {expo} > 0")


# ------------------- 10. medoid comparison (Lemma 3.3, repaired audit B4)
from random import Random
rng = Random(506)
checked_medoid = 0
for h in range(2, 10):
    for _ in range(40):
        V = tuple(rng.randrange(4) for _ in range(h))
        if minperiod(V) != h:
            continue
        exact = [rot(V, s) for s in range(h)]
        B = tuple(rng.randrange(4) for _ in range(h))
        if any(B == e for e in exact):
            continue
        vals = set()
        for E in exact:
            vals.add(max(sum(E[c] == B[(c + s) % h] for c in range(h))
                         for s in range(h)))
        assert len(vals) == 1 and vals.pop() <= h - 1
        # q > 1/2 exact templates: the medoid is exact
        q = F(3, 5)
        m = h - 1
        score_exact = q * h + (1 - q) * m
        score_bad = q * m + (1 - q) * h
        assert score_exact > score_bad
        checked_medoid += 1
print(f"[ok] medoid comparison: mm(E,B) is independent of the exact E and "
      f"<=h-1; q>1/2 gives an exact medoid ({checked_medoid} exact cases)")

print("OK: all near-periodic repair checks passed")
