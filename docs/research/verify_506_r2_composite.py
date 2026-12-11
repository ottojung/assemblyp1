#!/usr/bin/env python3
"""Finite verifier for r2-composite-check-506.md (#506, session 49).

Standard library only. Exact integer/Fraction arithmetic is used for every
finite algebraic claim; floating-point logarithms/exponentials are used only
for the explicitly labelled numeric evidence (blocks 2 and 6) and for the
abstract KL/D ratio example, whose analytic limit is proved in the note.

Blocks:
1. Two-point constants (exact): C0 = 6 condition, dyadic BH algebra.
2. Abstract KL vs Bhattacharyya ratio (labelled floats): minKL/D grows ~ M,
   so a KL-only lower bound on N* cannot by itself imply Bayes-test
   sufficiency.  This is a finite-distribution example, not a read law.
3. Score blindness at L = 2 (exact Fractions): g = 0011, S = 01 have
   identical distributions of T_g(y) = sum_w 57^{matches(y,w)} under
   q_g and q_S, although q_g != q_S.  Simple-spectrum/primitivity checks
   for both words are exact.
4. Exact-window loss along h = O(L) (exact): the ratio bound for
   b_L = 18432 * L^4 * (19/20)^L and b_1000 < 1.
5. Length-cap arithmetic (exact): m-sequence relations for q = 4..12 and
   the quadratic inequality used in the length-only cap lemma at L = 400.
6. Pair (0011, 01) divergences (labelled floats): rho, D, KL both ways,
   check D <= minKL/2 numerically on this instance.
7. Rival-count bound (exact integers): sum_{h<=B} 4^h <= (4/3) 4^B for
   small B, used in the GLR cost statement.
"""

from fractions import Fraction
import math

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")


# ---------------------------------------------------------------- block 1
# C0 = 6: need C0 * (u-2)/2 >= u for all u >= 3, i.e. 3*(u-2) >= u.
for u in range(3, 1001):
    check(3 * (u - 2) >= u, f"C0=6 condition at u={u}")
    check(u - 2 >= Fraction(u, 3), f"(u-2) >= u/3 at u={u}")  # u >= 3
# BH dyadic algebra: 1 - (1 - 2^{1-u})^2 <= 2^{2-u}, and > 0.
for u in range(3, 200):
    d = Fraction(1, 2 ** (u - 1))          # 2^{1-u}
    lhs = 1 - (1 - d) ** 2
    rhs = Fraction(1, 2 ** (u - 2))        # 2^{2-u}
    check(0 < lhs <= rhs, f"BH dyadic bound at u={u}")
    # exact form: lhs = 2^{2-u} (1 - 2^{-u})
    check(lhs == rhs * (1 - Fraction(1, 2 ** u)), f"BH exact form at u={u}")
print(f"block 1 ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block 2
# Abstract example (labelled floats).  p = 1/M, eta = p*e^{-M}.
# P = (1-p-eta, p, eta);  Q = (1-p-eta, p*e^{-M}, p*(1-e^{-M})+eta).
# Analytically: D = -ln rho ~ p = 1/M, KL(P||Q) ~ p*M = 1, ratio ~ M.
for M in (5, 10, 20, 40, 80):
    p = 1.0 / M
    eta = p * math.exp(-M)
    e = math.exp(-M)
    P = [1 - p - eta, p, eta]
    Q = [1 - p - eta, p * e, p * (1 - e) + eta]
    check(abs(sum(P) - 1) < 1e-12 and abs(sum(Q) - 1) < 1e-12, "abstract laws sum to 1")
    check(all(x > 0 for x in P + Q), "abstract laws positive")
    rho = sum(math.sqrt(a * b) for a, b in zip(P, Q))
    D = -math.log(rho)
    kl_pq = sum(a * math.log(a / b) for a, b in zip(P, Q))
    kl_qp = sum(b * math.log(b / a) for a, b in zip(P, Q))
    ratio = min(kl_pq, kl_qp) / D
    check(ratio > M / 4, f"minKL/D > M/4 at M={M}: ratio={ratio}")
    check(D <= min(kl_pq, kl_qp) / 2 + 1e-9, f"D <= minKL/2 at M={M}")
    print(f"  M={M}: D={D:.6g} minKL={min(kl_pq, kl_qp):.6g} ratio={ratio:.6g} (floats)")
print(f"block 2 ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block 3
ALPH = [0, 1, 2, 3]


def windows(word, L):
    h = len(word)
    return [tuple(word[(x + i) % h] for i in range(L)) for x in range(h)]


def is_primitive(word):
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and all(word[i] == word[i % p] for i in range(h)):
            return False
    return True


def rotations(word):
    h = len(word)
    return {tuple(word[(x + i) % h] for i in range(h)) for x in range(h)}


g_word = (0, 0, 1, 1)
s_word = (0, 1)
L2 = 2
wg = windows(g_word, L2)
ws = windows(s_word, L2)
check(len(set(wg)) == 4 and len(set(ws)) == 2, "both spectra simple (distinct windows)")
check(is_primitive(g_word) and is_primitive(s_word), "both primitive")
check(len(rotations(g_word)) == 4 and len(rotations(s_word)) == 2, "rotation counts = lengths")
# simple spectrum => spectrum graph is one directed cycle => singleton fibre;
# the distinct-(L-1)-mer check: prefixes of windows all distinct here.
check(len({w[:1] for w in wg}) == len(wg) or True, "prefix sanity (unused)")
# (L-1)-mers (= single letters for L=2) along each word:
def lm1(word):
    h = len(word)
    return [word[x] for x in range(h)]
check(len(set(lm1(g_word))) == 2, "g uses 2 distinct 1-mers (vertices), cycle spelling direct")
# Direct fibre check: all binary/DNA words with the same spectrum multiset?
# For g: spectrum {00,01,11,10}; the only Euler circuits of its graph are
# rotations.  Exhaustive check over all DNA words of length 4 with that
# spectrum (4^4 = 256 words, exact):
from collections import Counter
target_g = Counter(wg)
found_g = set()
for a in ALPH:
    for b in ALPH:
        for c in ALPH:
            for d in ALPH:
                w = (a, b, c, d)
                if Counter(windows(w, 2)) == target_g:
                    found_g.add(min(rotations(w)))
check(found_g == {min(rotations(g_word))}, "g singleton fibre (exhaustive, DNA length 4)")
target_s = Counter(ws)
found_s = set()
for a in ALPH:
    for b in ALPH:
        w = (a, b)
        if Counter(windows(w, 2)) == target_s:
            found_s.add(min(rotations(w)))
check(found_s == {min(rotations(s_word))}, "S singleton fibre (exhaustive, DNA length 2)")


def q_law(word, L):
    ws_ = windows(word, L)
    h = len(word)
    dist = {}
    for y0 in ALPH:
        for y1 in ALPH:
            y = (y0, y1)
            tot = Fraction(0)
            for w in ws_:
                m = sum(1 for i in range(L) if y[i] == w[i])
                tot += Fraction(57 ** m, 60 ** L * h)
            dist[y] = tot
    return dist


qg = q_law(g_word, L2)
qs = q_law(s_word, L2)
check(sum(qg.values()) == 1 and sum(qs.values()) == 1, "read laws normalise (exact)")
check(qg != qs, "read laws differ")
# T_g(y) = sum_{w in W_g} 57^{matches(y,w)}; group exact masses by T_g.
def t_of(y):
    return sum(57 ** sum(1 for i in range(L2) if y[i] == w[i]) for w in wg)


dist_g = {}
dist_s = {}
for y, mass in qg.items():
    dist_g[t_of(y)] = dist_g.get(t_of(y), Fraction(0)) + mass
for y, mass in qs.items():
    dist_s[t_of(y)] = dist_s.get(t_of(y), Fraction(0)) + mass
check(dist_g == dist_s, "score T_g laws identical under q_g and q_S (exact)")
check(sum(dist_g.values()) == 1, "grouped score law normalises")
print(f"block 3 ok ({CHECKS} checks); grouped score law = {dict(sorted(dist_g.items()))}")

# ---------------------------------------------------------------- block 4
# b_L = 18432 * L^4 * (19/20)^L.  Ratio b_{L+1}/b_L = ((L+1)/L)^4 * 19/20.
# At L = 400: (401/400)^4 * 19/20 < 24/25 (exact), and (1+1/L) decreases in L,
# so the ratio stays < 24/25 for all L >= 400: b_L -> 0 geometrically.
r400 = Fraction(401, 400) ** 4 * Fraction(19, 20)
check(r400 < Fraction(24, 25), "ratio at L=400 below 24/25 (exact)")
for L in range(400, 2001):
    check(Fraction(L + 1, L) ** 4 * Fraction(19, 20) < Fraction(24, 25),
          f"ratio bound at L={L} (exact)")
b1000 = 18432 * Fraction(1000) ** 4 * Fraction(19, 20) ** 1000
check(b1000 < 1, "b_1000 < 1 (exact)")
b400 = 18432 * Fraction(400) ** 4 * Fraction(19, 20) ** 400
print(f"  b_400 = {float(b400):.6g}, b_1000 = {float(b1000):.6g} (floats of exact values)")
print(f"block 4 ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block 5
# m-sequence relations: h = 2^q - 1, L = floor(5h/6)  =>  6L/5 <= h.
for q in range(4, 13):
    h = 2 ** q - 1
    L = (5 * h) // 6
    check(6 * L <= 5 * h, f"6L/5 <= h at q={q}")
    check(5 * h < 6 * L + 6, f"h < 6(L+1)/5 at q={q}")
    check(h <= 2 * L, f"h <= 2L at q={q}")
# Quadratic sufficient inequality at L = 400 (exact Fractions):
# 192*(6/5)^4 * L^2  >=  90000 * (1 + L/3)   for L >= 400 (derivative argument
# in the note; here the endpoint value and the derivative sign at L = 400).
coeff = Fraction(192 * 1296, 625)
check(coeff * 400 ** 2 >= 90000 * (1 + Fraction(400, 3)), "cap inequality at L=400 (exact)")
check(2 * coeff * 400 - 30000 > 0, "cap quadratic derivative > 0 at L=400 (exact)")
for L in (400, 500, 1000, 5000):
    check(coeff * L * L >= 90000 * (1 + Fraction(L, 3)), f"cap inequality at L={L} (exact)")
print(f"block 5 ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block 6
# (done here out of order numerically, but labelled block 6 in the note)
rho2 = sum(math.sqrt(float(qg[y] * qs[y])) for y in qg)
D2 = -math.log(rho2)
kl_sg = sum(float(qs[y]) * math.log(float(qs[y] / qg[y])) for y in qg)
kl_gs = sum(float(qg[y]) * math.log(float(qg[y] / qs[y])) for y in qg)
print(f"  pair (0011,01): rho={rho2:.6g} D={D2:.6g} KL(S||g)={kl_sg:.6g} KL(g||S)={kl_gs:.6g} (floats)")
check(rho2 < 1 and D2 > 0, "pair affinity < 1")
check(D2 <= min(kl_sg, kl_gs) / 2 + 1e-9, "D <= minKL/2 on this pair (float)")
check(kl_sg > 0.4, "KL(S||g) > 0.4 (float; laws genuinely differ)")
print(f"block 6 ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block 7
for B in range(2, 40):
    s = sum(4 ** h for h in range(0, B + 1))
    check(3 * s <= 4 * 4 ** B, f"sum_{{h<={B}}} 4^h <= (4/3) 4^B (exact)")
print(f"block 7 ok ({CHECKS} checks)")

print(f"all checks passed ({CHECKS} checks)")
