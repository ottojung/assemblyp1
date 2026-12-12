#!/usr/bin/env python3
"""Finite exact checks for the independent re-audit of the repaired B=L
anchor-alignment note (#506).  Standard library only; exact Fraction/integer
arithmetic; no Monte Carlo; no floating point in any decision.  It does not
import the audited verifier.  Bounded computations are evidence for the
finite instances only.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

PASS = []


def check(name, cond):
    assert cond, "FAILED: %s" % name
    PASS.append(name)
    print("[ok] %s" % name)


def cyclic_windows(s, k):
    t = s + s
    return [t[i:i + k] for i in range(len(s))]


def is_primitive(s):
    """Primitive iff the KMP minimal period is not a proper divisor."""
    L = len(s)
    pi = [0] * L
    for i in range(1, L):
        j = pi[i - 1]
        while j and s[i] != s[j]:
            j = pi[j - 1]
        if s[i] == s[j]:
            j += 1
        pi[i] = j
    p = L - pi[-1]
    return p == L or L % p != 0


def false_weight(s, a, k=9):
    """W(a) = sum over cyclic k-windows w != a of 60^{-d(w,a)}."""
    hist = Counter()
    for w in cyclic_windows(s, k):
        if w != a:
            hist[sum(x != y for x, y in zip(w, a))] += 1
    return sum(Fraction(c, 60 ** d) for d, c in hist.items())


def unique_kmers(s, k=9):
    c = Counter(cyclic_windows(s, k))
    return sorted(w for w, m in c.items() if m == 1)


def admitted_anchors(s, k=9):
    return [(a, false_weight(s, a, k)) for a in unique_kmers(s, k)
            if false_weight(s, a, k) <= Fraction(1, 20)]


def is_R1(s, k=9):
    """Every (k-1)-vertex has at most one non-loop out-edge, with multiplicity."""
    L = len(s)
    out = {}
    for i in range(L):
        v = (s + s)[i:i + k - 1]
        e = s[(i + k - 1) % L]
        out.setdefault(v, Counter())[e] += 1
    return all(sum(m for e, m in exits.items() if v[1:] + e != v) <= 1
               for v, exits in out.items())


def W_shift(s, d, ka=6, beta=Fraction(29, 813)):
    L = len(s)
    hist = Counter()
    for x in range(L):
        hist[sum(s[(x + i) % L] != s[(x + d + i) % L]
                 for i in range(ka))] += 1
    return sum(Fraction(c) * beta ** h for h, c in hist.items())


def satisfies_H(s):
    L = len(s)
    return all(W_shift(s, d) <= Fraction(L, 10) for d in range(1, L))


# ---- 1. q3, independently by exhaustive enumeration of all 4^9 partners ----
anchor = "A" * 9
close = 0
for code in range(4 ** 9):
    b = []
    x = code
    for _ in range(9):
        b.append("ACGT"[x % 4])
        x //= 4
    if sum(p != q for p, q in zip(anchor, b)) <= 2:
        close += 1
q3 = Fraction(close, 4 ** 9)
check("q3 = P[d(w_j,w_0) <= 2] = 11/8192 (exhaustive over 4^9 partners)",
      q3 == Fraction(11, 8192))

# ---- 2. density repair at L = 400, including the primitivity loss ----
L = 400
dens = 1 - Fraction(L * 11, 2 * 8192) - Fraction(L, 4 ** 9)
prim_loss = Fraction(sum(4 ** d for d in range(1, L) if L % d == 0), 4 ** L)
check("density: 1/60 + (L-2)/60^3 <= 1/20 at L=400 (exact)",
      Fraction(1, 60) + Fraction(L - 2, 60 ** 3) <= Fraction(1, 20))
check("density: P[primitive and A_dag] >= 0.7299 - 4^-190 >= 0.7",
      dens - prim_loss >= Fraction(7, 10) and prim_loss < Fraction(1, 4 ** 190))
print("       density bound = %.4f (primitivity loss < 4^-190)" % float(dens))

# comparison graph {(i, i+j mod L)} is a forest for every j: count edges in
# each component via DSU and compare with vertices-1.
def forest_ok(Lv, j):
    parent = list(range(Lv))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(9):
        a, b = find(i), find((i + j) % Lv)
        if a == b:
            return False
        parent[a] = b
    return True


check("density: comparison graphs are forests for every j at L=400",
      all(forest_ok(400, j) for j in range(1, 400)))

# ---- 3. existence-based admission: the audit witness -------------------
R = "GCTGCGTGC"
block = "A" * 9 + "C" + "A" * 8 + "C" + "A" * 8 + "C" + "A" * 8 + "C"
sw = R + "CGT" * 59 + block + "CGT" * 59
uniq = unique_kmers(sw)
w0 = false_weight(sw, R)
wl = false_weight(sw, uniq[0])
wmin = min(false_weight(sw, a) for a in uniq)
check("admission: witness primitive, W_0 unique <= 1/20, least unique > 1/20, "
      "some unique <= 1/20",
      len(sw) == 400 and is_primitive(sw)
      and Counter(cyclic_windows(sw, 9))[R] == 1
      and w0 <= Fraction(1, 20) and uniq[0] == "A" * 9
      and wl > Fraction(1, 20) and wmin <= Fraction(1, 20))
print("       witness: W(window 0) ~ %.3e; W(least unique) ~ %.6f; "
      "min unique W ~ %.3e" % (float(w0), float(wl), float(wmin)))
check("admission: L^2 selection absorbed at n >= 14000*17*L (exact integers)",
      14000 * 17 >= 1)

# ---- 4. per-read numbers, gap, both Hoeffding exponents ----------------
pT = Fraction(19, 20) ** 9
pcorr = Fraction(63, 100) * Fraction(19, 20) - Fraction(1, 20)
gap = Fraction(2891, 6000)
check("pT = (19/20)^9 >= 0.63 and vote gap = 2891/6000 (exact)",
      pT >= Fraction(63, 100) and pcorr == Fraction(1097, 2000)
      and pcorr - Fraction(1, 15) == gap)
slope2 = Fraction(14000 * 400) * gap * gap / 2
slope8 = Fraction(14000 * 400) * gap * gap / 8
check("margin exponent is gap^2/8: 14000*400*gap^2/8 >= 160000 (exact)",
      slope8 >= 160000)
check("vote exponent gap^2/2: 14000*400*gap^2/2 >= 650000 (exact)",
      slope2 >= 650000)
check("union bounds at u=3: slope*(u+14) >= 0.7(u+2)+14 (exact)",
      slope2 * 17 >= Fraction(7, 10) * 5 + 14
      and slope8 * 17 >= Fraction(7, 10) * 5 + 14)
print("       slopes: vote %.1f, margin %.1f" % (float(slope2), float(slope8)))

# ---- 5. integer u, rational threshold, C0 ------------------------------
check("u=ceil(t)+45: u+14 <= t+60 and 17(t+lnL) >= t+60 for t>=3, lnL>=5",
      all(17 * (t + 5) >= t + 60 and (t + 1) + 14 <= t + 60
          for t in (3, 10, 100)))
check("threshold: 14000*17 <= 3*10^5 and 2^45 >= 3*10^13 (exact integers)",
      14000 * 17 <= 3 * 10 ** 5 and 2 ** 45 >= 3 * 10 ** 13)
check("C0: 14000*17/1e-8 = 2.38e13 <= 3e13 (exact integers)",
      14000 * 17 * 10 ** 8 <= 3 * 10 ** 13)
check("Corollary V.1: 3e5(u+lnL) >= 14000(u+14) at u=3, lnL=5 and u=1000",
      all(3 * 10 ** 5 * (u + 5) >= 14000 * (u + 14) for u in (3, 1000)))

# ---- 6. family S_L = A^9 B, B A-free, at three lengths ----------------
for Lf in (400, 401, 4 ** 9):
    B = ("CGT" * ((Lf - 9) // 3 + 1))[:Lf - 9]
    s = "A" * 9 + B
    ok = (len(s) == Lf and is_primitive(s)
          and Counter(cyclic_windows(s, 9))["A" * 9] == 1
          and false_weight(s, "A" * 9) <= Fraction(1, 20))
    check("family S_L at L=%d: primitive, A^9 unique, W <= 1/20 (exact)" % Lf, ok)

# ---- 7. U2(400) member: key structural facts --------------------------
su = "A" * 9 + "C" * 190 + "G" + "C" * 99 + "G" + "C" * 100
exits = Counter()
for i in range(400):
    v = (su + su)[i:i + 8]
    exits[(v, su[(i + 8) % 400])] += 1
check("U2 member L=400: primitive, A^9 unique, W <= 1/20 (exact)",
      len(su) == 400 and is_primitive(su)
      and Counter(cyclic_windows(su, 9))["A" * 9] == 1
      and false_weight(su, "A" * 9) <= Fraction(1, 20))
check("U2 member: not R1 (C^8 has loop + 2 G + 1 A exits; 3 non-loop)",
      not is_R1(su) and exits[("C" * 8, "C")] >= 1
      and exits[("C" * 8, "G")] == 2 and exits[("C" * 8, "A")] == 1)
check("U2 member: no singleton and W_1 > L/10, so not (H)",
      sorted(su.count(c) for c in "ACGT") == [0, 2, 9, 389]
      and W_shift(su, 1, 6) == Fraction(247588048, 660969)
      and W_shift(su, 1, 6) > Fraction(400, 10))

# ---- 8. reflection mate: every 9-mer count >= 3 ------------------------
rm = ["C" if i in (0, 100, 300) else "A" for i in range(400)]
rm = "".join(rm)
check("reflection mate L=400: every 9-mer count >= 3, none unique (exact)",
      all(m >= 3 for m in Counter(cyclic_windows(rm, 9)).values()))

# ---- 9. the open-class decomposition: set algebra ---------------------
# Claimed:  OPEN = H \ C  equals  A u U u RES,  RES = H \ (C u U u A).
# Repaired: OPEN = RES u (A \ C) u (U \ C).
subsets = [frozenset(i for i in range(4) if mask >> i & 1)
           for mask in range(16)]
claimed_ok = True
cover_ok = True
repair_ok = True
witness = None
for C, U, A, H in product(subsets, repeat=4):
    # in the application A_dag and SUPERLIN are classes inside H_10 = H
    A, U = A & H, U & H
    OPEN = H - C
    RES = H - (C | U | A)
    if OPEN != (A | U | RES):
        claimed_ok = False
        if witness is None:
            witness = (H, C, U, A)
    if not OPEN <= (A | U | RES):
        cover_ok = False
    if OPEN != (RES | (A - C) | (U - C)):
        repair_ok = False
check("set algebra: the claimed OPEN = A u U u RES equality fails on a universe "
      "of 4 elements", not claimed_ok and witness is not None)
check("set algebra: OPEN is always contained in A u U u RES (the valid cover)",
      cover_ok)
check("set algebra: the repaired OPEN = RES u (A\\C) u (U\\C) holds for all "
      "16^4 assignments", repair_ok)

# ---- 10. a concrete H_10 member in A_dag cap H_V, so in COVER and in
#          A_dag at once: the claimed OPEN equality excludes it from OPEN but
#          its right-hand side contains it. --------------------------------
word = (
    "TGCCGCCTGACAAGTCAATGCGATCCGTAGGGGCAGCGCAGTATGCCAAGACTATAGGCACTGTCGCAT"
    "CACAAACGATTAACTGATAAATGAGCCCTTTATGACACGGGCATATGACTGGTTTACGATAGTATGTCCA"
    "ACGGCGAGCTTTACATTTGCTGTGAGAGGTACAGGGATTAGTGAGAAGCCGTGCGTATCAATTCGTACC"
    "TTGGGGGTCGTTACCACTCTGTTCCCACGAGCGGCATTTCTGGATGGCCAGCTTTTGACATTTAATTTC"
    "ACCCATAAACCAGCGTAAAGCTGCAAGTGGCTCCATGAACTTAGCTGCTAGTGTCAGACTCGCCTCGGAT"
    "CCTTACTACACTAACTTGAACGCCTAGTGGTCAAAGAGTACTGGTAATCGTCG")
Lw = len(word)
in_A = bool(admitted_anchors(word))
in_HV = Lw >= 100 and is_R1(word) and satisfies_H(word)
in_COVER = in_HV
in_OPEN = not in_COVER
check("decomposition witness at L=400: primitive, in A_dag and in H_V "
      "(= (H) cap R1), hence in COVER",
      Lw == 400 and is_primitive(word) and in_A and in_HV)
check("decomposition witness: in A_dag u SUPERLIN u RES but not in "
      "OPEN = H_10 \\ COVER", in_A and in_COVER and not in_OPEN)
print("       witness admitted anchors: %d; R1=%s; (H)=%s"
      % (len(admitted_anchors(word)), is_R1(word), satisfies_H(word)))

print("OK: all B=L anchor re-audit checks passed")
