#!/usr/bin/env python3
"""Independent finite verifier for r2-composite-check-audit-506.md (#506).

Standard library only.  Neither the audited verifier
(verify_506_r2_composite.py) nor any other shipped verifier is imported.
Exact integer/Fraction arithmetic is used throughout; logarithms appear only
through a rigorous rational bracket for ln 2 (atanh series), never as floats.

Blocks:
A. Bhattacharyya/Bretagnolle-Huber dyadic algebra and the C0 constants:
   C0 = 6 from (2.A); with the sharper bound of audited Lemma 2.3 the
   threshold at u = 3 is ~5.03 (so 6 is the minimal integer) and C0 = 4
   suffices for u >= 4.
B. Direction of the Bayes test of audited Lemma 2.2 on an exact rational pair:
   the stated test ("declare P iff q >= p") is not the test bounded in the
   proof ("declare Q iff q >= p").
C. Abstract minKL/D example of audited Proposition 2.8: the exact identity
   1 - rho = p (1 - e^{-M/2})^2 with a rational surrogate for e^{-M/2}
   (the asymptotic ratio is checked with floats, labelled).
D. Score blindness at L = 2: g = 0011 and S = 01 are singleton-fibre
   primitive words, their read laws differ, and T_g = sum_w 57^{matches}
   has identical grouped laws under q_g and q_S (exact Fractions).
E. A^{h-1}C has singleton L-spectrum fibre: exhaustive over binary words for
   h <= 14 (the spectrum of A^{h-1}C only uses A and C, so any rival is
   binary).  Supports the rival used in audited Sec. 4.4(b).
F. Exact-window arithmetic: 2 n h (19/20)^L <= 2 b_L with b_L =
   18432 L^4 (19/20)^L, n <= 9216 L^3, h <= 2L; b_{L+1}/b_L < 24/25 for
   L >= 400; b_1000 < 1.
G. m-sequence relations and the quadratic of audited Lemma 3.2, including
   the integer inequality for the actual q = 9..12 instances (h >= 500).
H. Exponent/union-bound arithmetic: X2'(c) one-step cost 5^(ceil(1/2)) = 5,
   M 2^{-(u+ceil(log2 M))} <= 2^{-u}, and the rival-count bound.
I. Pinsker (mbcheck (2.1)) versus the min-KL form at u = 3, 4, 5, decided with
   the rigorous ln 2 bracket.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")


def ln_bracket(value, terms=60):
    """Rigorous rational lo <= ln(value) <= hi for 0 < value < 2.

    Uses ln x = 2 atanh(z) with z = (x-1)/(x+1) and the positive atanh series.
    """
    z = (Fraction(value) - 1) / (Fraction(value) + 1)
    total = Fraction(0)
    for k in range(terms):
        total += z ** (2 * k + 1) / (2 * k + 1)
    lo = 2 * total
    remainder = z ** (2 * terms + 1) / (2 * terms + 1) / (1 - z * z)
    hi = lo + 2 * remainder
    return lo, hi


LN2_LO, LN2_HI = ln_bracket(2)
LN87_LO, LN87_HI = ln_bracket(Fraction(8, 7))
check(LN2_LO < LN2_HI < 1 and LN2_LO > Fraction(2, 3), "ln 2 bracket sane")
check(LN87_LO < LN87_HI, "ln(8/7) bracket sane")

# ---------------------------------------------------------------- block A
# (2.A) at n0 = N*: 2 n0 D >= (u-2) ln 2 - ln(1-2^-u) >= (u-2) ln 2.
# C0 = 6 needs 6 (u-2)/2 >= u, i.e. 3(u-2) >= u.
for u in range(3, 1001):
    check(3 * (u - 2) >= u, f"C0=6 condition at u={u}")
    check(u - 2 >= Fraction(u, 3), f"(u-2) >= u/3 at u={u}")
# Repair/precision: C0 = 4 already suffices for u >= 4: 4 (u-2)/2 = 2(u-2) >= u.
for u in range(4, 1001):
    check(2 * (u - 2) >= u, f"C0=4 for u>=4 at u={u}")
# At u = 3 the sharp Lemma 2.3 bound is 2 n0 D >= ln 2 + ln(8/7).
# C0 = 6 works:  6 (ln2 + ln(8/7))/2 = 3 (ln2 + ln(8/7)) >= 3 ln 2.
check(3 * (LN2_LO + LN87_LO) >= 3 * LN2_LO, "C0=6 at u=3 from the sharper bound")
# C0 = 5 fails at u = 3: (5/2)(ln2 + ln(8/7)) < 3 ln 2 (use hi for the left).
check(Fraction(5, 2) * (LN2_HI + LN87_HI) < 3 * LN2_LO,
      "C0=5 fails at u=3 from the sharper bound")
# The displayed lower bound 2u/(u-2) = 6 is therefore not the sharp one:
# the sharp threshold at u=3 is 2u ln2 / ((u-2) ln2 - ln(1-2^-u)) = 6 ln2/(ln2+ln(8/7)) ~ 5.03.
check(Fraction(6) * LN2_LO / (LN2_HI + LN87_HI) > 5,
      "sharp u=3 threshold exceeds 5")
# BH dyadic algebra: 1 - (1 - 2^{1-u})^2 = 2^{2-u}(1 - 2^{-u}) and > 0.
for u in range(3, 200):
    d = Fraction(1, 2 ** (u - 1))
    lhs = 1 - (1 - d) ** 2
    rhs = Fraction(1, 2 ** (u - 2))
    check(0 < lhs == rhs * (1 - Fraction(1, 2 ** u)), f"BH algebra at u={u}")
print(f"block A ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block B
# Exact rational pair P = (1/2,1/2), Q = (1/4,3/4), n = 1.
P = [Fraction(1, 2), Fraction(1, 2)]
Q = [Fraction(1, 4), Fraction(3, 4)]
# Test as *stated*: declare P iff q >= p.
declared = ["P" if Q[y] >= P[y] else "Q" for y in range(2)]
err_P_stated = sum(P[y] for y in range(2) if declared[y] == "Q")
err_Q_stated = sum(Q[y] for y in range(2) if declared[y] == "P")
# Test as *proved*: declare Q iff q >= p (equivalently P iff p > q).
declared2 = ["Q" if Q[y] >= P[y] else "P" for y in range(2)]
err_P_proof = sum(P[y] for y in range(2) if declared2[y] == "Q")
err_Q_proof = sum(Q[y] for y in range(2) if declared2[y] == "P")
check((err_P_stated, err_Q_stated) == (Fraction(1, 2), Fraction(3, 4)),
      "stated-direction errors")
check((err_P_proof, err_Q_proof) == (Fraction(1, 2), Fraction(1, 4)),
      "proof-direction errors")
check(max(err_P_proof, err_Q_proof) < max(err_P_stated, err_Q_stated),
      "the proved test is strictly better on this pair")
print(f"block B ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block C
# Prop 2.8 with s = e^{-M/2} kept symbolic: the identity is algebraic in s.
for s in (Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(9, 10)):
    p = Fraction(1, 5)
    eta = p * s * s
    rho = (1 - p - eta) + p * s + p * s
    check(rho == 1 - p * (1 - s) ** 2, f"minKL/D affinity identity at s={s}")
# Labelled floats: ratio minKL/D grows roughly like M.
for M in (5, 10, 20, 40, 80):
    import math
    p = 1.0 / M
    e = math.exp(-M)
    eta = p * e
    Pp = [1 - p - eta, p, eta]
    Qq = [1 - p - eta, p * e, p * (1 - e) + eta]
    rho = sum(math.sqrt(a * b) for a, b in zip(Pp, Qq))
    D = -math.log(rho)
    kl = min(sum(a * math.log(a / b) for a, b in zip(Pp, Qq)),
             sum(b * math.log(b / a) for a, b in zip(Pp, Qq)))
    check(kl / D > M / 4, f"minKL/D > M/4 at M={M} (floats)")
print(f"block C ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block D
ALPH = range(4)


def windows(word, L):
    h = len(word)
    return [tuple(word[(x + i) % h] for i in range(L)) for x in range(h)]


def rotations(word):
    h = len(word)
    return {tuple(word[(x + i) % h] for i in range(h)) for x in range(h)}


def is_primitive(word):
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and all(word[i] == word[i % p] for i in range(h)):
            return False
    return True


def fibre_is_singleton(word, L):
    h = len(word)
    target = Counter(windows(word, L))
    found = set()
    for candidate in product(ALPH, repeat=h):
        if Counter(windows(candidate, L)) == target:
            found.add(min(rotations(candidate)))
    return found == {min(rotations(word))}


g_word = (0, 0, 1, 1)
s_word = (0, 1)
L2 = 2
check(fibre_is_singleton(g_word, L2) and fibre_is_singleton(s_word, L2),
      "0011 and 01 singleton fibres (exhaustive)")
check(is_primitive(g_word) and is_primitive(s_word), "0011 and 01 primitive")


def q_law(word, L):
    ws = windows(word, L)
    h = len(word)
    dist = {}
    for y in product(ALPH, repeat=L):
        total = Fraction(0)
        for w in ws:
            m = sum(1 for i in range(L) if y[i] == w[i])
            total += Fraction(57 ** m, 60 ** L * h)
        dist[y] = total
    return dist


qg = q_law(g_word, L2)
qs = q_law(s_word, L2)
check(sum(qg.values()) == 1 and sum(qs.values()) == 1, "read laws normalise")
check(qg != qs, "read laws differ")
wg = windows(g_word, L2)


def t_of(y):
    return sum(57 ** sum(1 for i in range(L2) if y[i] == w[i]) for w in wg)


dist_g, dist_s = {}, {}
for y, mass in qg.items():
    dist_g[t_of(y)] = dist_g.get(t_of(y), Fraction(0)) + mass
for y, mass in qs.items():
    dist_s[t_of(y)] = dist_s.get(t_of(y), Fraction(0)) + mass
check(dist_g == dist_s, "grouped T_g laws identical (exact)")
check(dist_g == {4: Fraction(1, 900), 116: Fraction(29, 450),
                 3364: Fraction(841, 900)}, "grouped T_g law values")
print(f"block D ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block E
# A^{h-1}C: any word with the same L-spectrum has one C and h-1 A's, so the
# fibre is a singleton.  The spectrum uses only A,C, so rivals are binary.
for h in range(3, 15):
    word = (0,) * (h - 1) + (1,)
    for L in range(2, h + 1):
        target = Counter(windows(word, L))
        found = set()
        for bits in product((0, 1), repeat=h):
            if Counter(windows(bits, L)) == target:
                found.add(min(rotations(bits)))
        check(found == {min(rotations(word))},
              f"A^(h-1)C singleton fibre at h={h}, L={L}")
print(f"block E ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block F
# n = 192 h^4 u/L with h <= 2L, u = 3 gives n <= 192*16*3 L^3 = 9216 L^3.
check(192 * 16 * 3 == 9216, "n <= 9216 L^3")
# 2 n h (19/20)^L <= 2 * 18432 L^4 (19/20)^L: coefficient 2*9216*2 = 36864.
check(2 * 9216 * 2 == 2 * 18432, "exact-window TV coefficient")
for L in range(400, 2001):
    check(Fraction(L + 1, L) ** 4 * Fraction(19, 20) < Fraction(24, 25),
          f"b_L geometric ratio at L={L}")
check(18432 * Fraction(1000) ** 4 * Fraction(19, 20) ** 1000 < 1,
      "b_1000 < 1")
print(f"block F ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block G
for q in range(4, 13):
    h = 2 ** q - 1
    L = 5 * h // 6
    check(6 * L <= 5 * h, f"6L/5 <= h at q={q}")
    check(h <= 2 * L, f"h <= 2L at q={q}")
coeff = Fraction(192 * 1296, 625)
check(coeff * 400 ** 2 >= 90000 * (1 + Fraction(400, 3)),
      "cap quadratic at L=400")
check(2 * coeff * 400 - 30000 > 0, "cap quadratic derivative at L=400")
# The actual instances with L >= 400 (q = 9..12), using ln L <= L:
for q in range(9, 13):
    h = 2 ** q - 1
    L = 5 * h // 6
    lhs = 192 * h ** 4 * 3            # n_q * L
    rhs = 6 * 15000 * L * L * (3 + L)  # 6 * 15000 L(3+ln L) * L <= rhs
    check(lhs >= rhs, f"promise inequality at q={q} (L={L})")
print(f"block G ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block H
# X2'(c) for one exponent step: s' = 1 costs 5^{ceil(1/2)} = 5.
check(5 ** 1 == 5, "one exponent step costs 5 in N*")
# Theorem 4.2 union bound: M 2^{-(u+ceil(log2 M))} <= 2^{-u}.
for M in range(1, 1001):
    s = (M - 1).bit_length()  # = ceil(log2 M)
    check(M <= 2 ** s, f"M <= 2^ceil(log2 M) at M={M}")
# Selector arithmetic: (k+1) 2^{-(t+s)} <= 2^{-t} when 2^s >= k+1.
for k in range(1, 17):
    s = (k).bit_length()  # ceil(log2(k+1)) for k+1 not a power? checked below
    for s2 in range(0, 10):
        if 2 ** s2 >= k + 1:
            check((k + 1) * Fraction(1, 2 ** s2) <= 1, f"union bound k={k}, s={s2}")
            break
for B in range(2, 40):
    check(3 * sum(4 ** hh for hh in range(B + 1)) <= 4 * 4 ** B,
          f"rival count at B={B}")
print(f"block H ok ({CHECKS} checks)")

# ---------------------------------------------------------------- block I
# Pinsker (2.1) value 2(1-2^{1-u})^2 versus the min-KL form (u-2) ln 2.
for u, want_lemma_stronger in ((3, False), (4, False), (5, True)):
    pinsker = 2 * (1 - Fraction(1, 2 ** (u - 1))) ** 2
    lo = (u - 2) * LN2_LO
    hi = (u - 2) * LN2_HI
    if want_lemma_stronger:
        check(lo > pinsker, f"min-KL form stronger at u={u}")
    else:
        check(hi < pinsker, f"Pinsker stronger at u={u}")
print(f"block I ok ({CHECKS} checks)")

print(f"all checks passed ({CHECKS} checks)")
