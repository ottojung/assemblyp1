#!/usr/bin/env python3
"""Exact finite checks for near-periodic-narrow-506.md.

Standard library only; exact integer and Fraction arithmetic; no Monte Carlo.

Sections
  [A] toolbox inequalities (rational brackets for ln2, ln7, ln2000, ln331, ln10)
  [B] Lemma S: the fold at class kappa is a cyclic bin shift of the fold at 0,
      n_{c,a}(kappa) = n_{c-kappa,a}(0), and the exact total D is
      class-independent, on explicit L = 2000 cells (h* = 2 and h* = 16)
  [C] Theorem G arithmetic: the eps envelope, eps <= 1/28, and the tie table
  [D] Proposition O: mixture rounding does not track D (h* = 3, M = 5)
  [E] h* = 2 census and the identity round(x) + round(2 - x) = 2
  [F] the residual partition (boolean bookkeeping)
"""

from fractions import Fraction
from itertools import product

L = 2000
ALPHABET = "ACGT"
INDEX = {a: i for i, a in enumerate(ALPHABET)}


def fold(word, h, k):
    """n_{c,a}(k) for c in Z_h, a in the alphabet."""
    counts = [[0] * 4 for _ in range(h)]
    for c in range(h):
        for j in range(len(word) // h):
            counts[c][INDEX[word[(c - k + j * h) % len(word)]]] += 1
    return counts


def exact_total(counts):
    return sum(sum(row) - max(row) for row in counts)


def minimal_period(word):
    n = len(word)
    for p in range(1, n + 1):
        if n % p == 0 and all(word[i] == word[i % p] for i in range(n)):
            return p
    return n


def round_bankers(x):
    fl = x.numerator // x.denominator
    frac = x - fl
    if frac > Fraction(1, 2):
        return fl + 1
    if frac < Fraction(1, 2):
        return fl
    return fl if fl % 2 == 0 else fl + 1


def check(ok, label):
    if not ok:
        raise AssertionError(label)
    print("[ok] " + label)


# ---------------------------------------------------------------- [A] toolbox
print("[A] toolbox")
check(27 ** 7 >= 2 ** 10 * 10 ** 7, "[A] ln2<=7/10: 27^7 >= 2^10*10^7")
check(27 ** 2 >= 100 * 7, "[A] ln7>=2: 27^2 >= 7*10^2")
e7 = Fraction(27, 10) ** 7 * (1 + Fraction(13, 16) + Fraction(13, 16) ** 2 / 2)
check(e7 >= 2000, "[A] ln2000<=125/16: (27/10)^7*(1097/512) >= 2000")
check(27 ** 6 >= 331 * 10 ** 6, "[A] ln331<=6: 27^6 >= 331*10^6")
check(27 ** 12 >= 10 ** 17, "[A] ln10<=12/5: 27^12 >= 10^17")
check(6 + Fraction(96, 5) <= 26, "[A] lnC0<=26 for C0=331*10^8")

# ------------------------------------------------------- [B] Lemma S on cells
print("[B] Lemma S (shift structure, class-independent total)")


def cells():
    # sym: evens A^750 C^250, odds C^250 A^750
    sym = "".join(("A" if x % 2 == 0 and x < 1500 else "C" if x % 2 == 0 else
                    "C" if x % 2 == 1 and x < 500 else "A") for x in range(L))
    # tamb: evens A^500 G^500, odds A^750 C^250
    tamb = "".join(("A" if x % 2 == 0 and x < 1000 else "G" if x % 2 == 0 else
                     "A" if x % 2 == 1 and x < 1500 else "C") for x in range(L))
    # rem: evens A^900 C^100, odds C^100 A^900
    rem = "".join(("A" if x % 2 == 0 and x < 1800 else "C" if x % 2 == 0 else
                    "C" if x % 2 == 1 and x < 200 else "A") for x in range(L))
    # D = 1 cell (the remainder note's): V with C in bin 7, repeated 125
    # times, position 7 changed C -> A (the note's prose "A^15 C" is a
    # typo for the verifier's A^7 C A^8; this reproduces [1,124] in bin 7)
    V = ["A"] * 16
    V[7] = "C"
    V = "".join(V)
    w = list(V * 125)
    w[7] = "A"
    return [("sym", sym, 2), ("tamb", tamb, 2), ("rem", rem, 2),
            ("D1", "".join(w), 16)]


for name, word, h in cells():
    check(minimal_period(word) == L, f"[B] {name} primitive (minimal period L)")
    f0 = fold(word, h, 0)
    ok_shift = all(fold(word, h, k)[c][a] == f0[(c - k) % h][a]
                   for k in range(h) for c in range(h) for a in range(4))
    check(ok_shift, f"[B] {name}: n_{{c,a}}(kappa) = n_{{c-kappa,a}}(0) for all kappa,c,a")
    totals = [exact_total(fold(word, h, k)) for k in range(h)]
    check(len(set(totals)) == 1, f"[B] {name}: exact total D = {totals[0]} at every class")
    tops0 = sorted((max(row) for row in f0), reverse=True)
    ok_tops = all(sorted((max(row) for row in fold(word, h, k)), reverse=True) == tops0
                  for k in range(h))
    check(ok_tops, f"[B] {name}: multiset of bin tops is class-independent")

# --------------------------------------------------- [C] Theorem G arithmetic
print("[C] Theorem G arithmetic")
# eps^2 = 225(28 + (7/10)u)/(6272 L s), s = u + lnL >= u + 7 (lnL >= 7).
# (28 + 7u/10)/(u + 7) <= 301/100 for u >= 3  <=>  693 <= 231 u.
check(2800 + 70 * 3 == 301 * 3 + 2107, "[C] (28+7u/10)/(u+7) <= 301/100 at u=3: 693 = 231*3")
eps_max_sq = Fraction(225, 1) * Fraction(301, 100) / (Fraction(6272) * 2000)
check(eps_max_sq <= Fraction(1, 28) ** 2,
      "[C] eps_max^2 <= (1/28)^2: 67725/1254400000 <= 1/784")
check(2 * (Fraction(3, 14)) + 2 * Fraction(1, 28) == Fraction(1, 2),
      "[C] h*=2 threshold: 2(3/14 + 1/28) = 1/2 (strict for eps < 1/28)")
# the exact square root of eps_max_sq is irrational; compare squares instead.
for h, k in ((2, 2), (3, 3), (4, 9)):
    lhs = Fraction(1) - Fraction(1, k)
    rhs_sq = h ** 2 * Fraction(3, 14) ** 2
    # 1 - 1/k >= h(3/14 + eps)  <=>  (1 - 1/k - 3h/14) >= h eps;
    # both sides positive; compare after squaring.
    gap = lhs - 3 * h / 14
    check(gap > 0 and gap ** 2 >= h ** 2 * eps_max_sq,
          f"[C] tie table h*={h}, k={k}: 1-1/k={lhs} >= {h}(3/14+eps)")
check(Fraction(1) - Fraction(1, 2) < 3 * Fraction(3, 14),
      "[C] tie table h*=3, k=2 fails")
check(Fraction(1) - Fraction(1, 8) < 4 * Fraction(3, 14) + 4 * Fraction(1, 126),
      "[C] tie table h*=4, k=8 fails")
check(Fraction(1) < 5 * Fraction(3, 14), "[C] tie table h*>=5 impossible: 1 < 15/14")
check(Fraction(3, 14) <= Fraction(21429, 100000)
      and eps_max_sq <= Fraction(736, 100000) ** 2
      and Fraction(21429, 100000) + Fraction(736, 100000) <= Fraction(22165, 100000),
      "[C] residual envelope: 3/14 + eps_max <= 22165/100000")
check(eps_max_sq <= Fraction(1, 126) ** 2,
      "[C] tie table bound eps_max <= 1/126: 67725/1254400000 <= 1/15876")
# N = 16 L s, s = u + lnL <= t + 1 + lnL <= (11/10)(t + lnL), and
# N* >= 10^-8 L (t + lnL): N/N* <= 16*(11/10)*10^8 <= 3*10^9.
check(16 * Fraction(11, 10) * 10 ** 8 <= 3 * 10 ** 9,
      "[C] N/N* envelope: 16*(11/10)*1e8 = 1.76e9 <= 3e9")

# ------------------------------------- [D] Proposition O: mixture rounding
print("[D] Proposition O (mixture rounding does not track D)")
M = 5
profile = [[3, 2, 0, 0], [5, 0, 0, 0], [5, 0, 0, 0]]  # h* = 3, bin0 = A^3 C^2
# S: residue class 0 mod 3 is A^3 C^2, the other classes A^5
word_O = list("A" * (3 * M))
word_O[9] = "C"
word_O[12] = "C"
word_O = "".join(word_O)
check(minimal_period(word_O) == 3 * M, "[D] S = A^9 C A A C A A primitive (minimal period 3M)")
check([max(row) for row in fold(word_O, 3, 0)] == [3, 5, 5]
      and exact_total(fold(word_O, 3, 0)) == 2, "[D] fold at class 0 = [A^3 C^2, A^5, A^5], D = 2")
p = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)]
D = sum(M - max(row) for row in profile)
check(D == 2, "[D] D = 2 (two defects in bin 0)")
mix = [[sum(p[k] * profile[(c - k) % 3][a] for k in range(3)) for a in range(4)]
       for c in range(3)]
V = [row.index(max(row)) for row in mix]
check(V == [0, 0, 0], "[D] V = A^3 (all bin majorities A)")
total = sum(round_bankers(mix[c][a]) for c in range(3) for a in range(4) if a != V[c])
check(total == 1, "[D] rounded total = round(6/5)+round(2/5)+round(2/5) = 1")
caps = [sum(round_bankers(mix[c][a]) for a in range(4) if a != V[c]) for c in range(3)]
check(max(caps) <= Fraction(M, 4), "[D] every cap <= M/4 = 5/4")
check(minimal_period("".join(ALPHABET[v] for v in V)) == 1,
      "[D] V has minimal period 1 != h* = 3 (the V-period gate declines)")
check([round_bankers(Fraction(k, 12)) for k in range(13)][6] == 0,
      "[D] banker's rounding: round(1/2) = 0 (the balanced h*=2 case is total 0)")

# ------------------------------------------------- [E] h* = 2 census, identity
print("[E] h* = 2 census (exact, finite) and round identities")


def comps(m, k=4):
    if k == 1:
        yield (m,)
        return
    for i in range(m + 1):
        for rest in comps(m - i, k - 1):
            yield (i,) + rest


check(all(round_bankers(Fraction(k, 20)) + round_bankers(2 - Fraction(k, 20)) == 2
          for k in range(41)), "[E] round(x) + round(2-x) = 2 for x = k/20, 0<=k<=40")

def round_num(num, q):
    """round(num/q), half to even."""
    fl, rem = divmod(num, q)
    if 2 * rem > q:
        return fl + 1
    if 2 * rem < q:
        return fl
    return fl if fl % 2 == 0 else fl + 1


census = 0
bad = 0
for m in range(2, 8):
    profs = list(product(list(comps(m)), repeat=2))
    for a, b in profs:
        d = (m - max(a)) + (m - max(b))
        if d < 2:
            continue
        for k in range(1, 20):
            q = 20
            xs = [k * a[i] + (q - k) * b[i] for i in range(4)]
            ys = [k * b[i] + (q - k) * a[i] for i in range(4)]
            vx = xs.index(max(xs))
            vy = ys.index(max(ys))
            tot = sum(round_num(xs[i], q) for i in range(4) if i != vx)
            tot += sum(round_num(ys[i], q) for i in range(4) if i != vy)
            census += 1
            if tot == 1:
                bad += 1
check(bad == 0,
      f"[E] h*=2 census: no rounded total 1 with D>=2 ({census} exact cases, "
      "M<=7, p=k/20) -- finite evidence for the stated h*=2 conjecture")

# ---------------------------------------------------- [F] residual partition
print("[F] residual partition (boolean bookkeeping)")
count = 0
for tie, i, pd, pm1, qm, v, ci in product([False, True], repeat=7):
    if pm1 == tie:
        continue  # at u*: a tied bin is exactly the failure of (P-M1)
    if pd and pm1 and not qm:
        continue  # (P-Delta*) + (P-M1) implies QM (Lemma 4.1')
    # case (iv) is tie+pd; case (iii) is pm1+qm; case (vi) is ci+pm1
    covered = i or (pd and tie) or (pm1 and qm) or v or (ci and pm1)
    r2tie = tie and not i and not pd and not v
    r2amb = pm1 and not i and not pd and not qm and not v and not ci
    if not covered:
        count += 1
        if not (r2tie or r2amb):
            raise AssertionError("exhaustion failed")
        if r2tie and r2amb:
            raise AssertionError("classes not disjoint")
check(count > 0, "[F] outside the six cases the residual is exactly "
      "R2-tie-amb-narrow'' | R2-amb-narrow'' (exhaustive, disjoint)")

print("OK: all near-periodic narrow checks passed")
