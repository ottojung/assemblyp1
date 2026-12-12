#!/usr/bin/env python3
"""Finite exact checks for full-read-bl-anchor-506.md (B=L anchor alignment).

Standard library only. Exact Fraction/integer arithmetic; no Monte Carlo,
no floating point in any decision. Bounded computations are evidence for
the finite instances only.
"""
from collections import Counter
from fractions import Fraction
from math import comb, factorial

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


def false_weight(s, a, k=9):
    """W(a) = sum over cyclic k-windows w != a of 60^{-d(w,a)}."""
    total = Fraction(0)
    for w in windows_cyclic(s, k):
        if w == a:
            continue
        d = sum(x != y for x, y in zip(w, a))
        total += Fraction(1, 60 ** d)
    return total


def unique_kmers(s, k=9):
    c = Counter(windows_cyclic(s, k))
    return sorted(w for w, m in c.items() if m == 1)


def is_R1(s, k=9):
    """Every k_s-de Bruijn vertex has at most one non-loop out-edge,
    counted with multiplicity."""
    out = {}
    L = len(s)
    for i in range(L):
        v = s[i:i + k - 1] if i + k - 1 <= L else s[i:] + s[:i + k - 1 - L]
        e = s[(i + k - 1) % L]
        out.setdefault(v, Counter())[e] += 1
    for v, exits in out.items():
        nonloop = sum(m for e, m in exits.items() if v[1:] + e != v)
        if nonloop > 1:
            return False
    return True


def W_shift(s, d, ka, beta=Fraction(29, 813)):
    L = len(s)
    total = Fraction(0)
    for x in range(L):
        h = sum(s[(x + i) % L] != s[(x + d + i) % L] for i in range(ka))
        total += beta ** h
    return total


def fold_stats(s, h):
    """Return (every residue class has a strict majority, total defects)."""
    L = len(s)
    strict = True
    total = 0
    for c in range(h):
        cls = [s[(c + j * h) % L] for j in range(L // h)]
        cnt = Counter(cls)
        top = max(cnt.values())
        winners = [a for a in cnt if cnt[a] == top]
        if len(winners) != 1:
            strict = False
        maj = winners[0]
        total += sum(1 for x in cls if x != maj)
    return strict, total


def is_forest(L, j):
    parent = list(range(L))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(9):
        a, b = find(i), find((i + j) % L)
        if a == b:
            return False
        parent[a] = b
    return True


# ---- e bounds: e > 2.718 from the partial sum, e < 2.72 from sum + tail ----
e_lower = sum(Fraction(1, factorial(k)) for k in range(8))
# tail after k=7 is at most (1/8!)*(1 + 1/9 + 1/9^2 + ...) = (1/8!)*(9/8).
e_upper = e_lower + Fraction(9, 8 * factorial(8))
check("e bounds: 2.718 < e < 2.72 (exact partial sum + geometric tail)",
      e_lower >= Fraction(2718, 1000) and e_upper <= Fraction(272, 100))

# ---- block 1: q3 = P[Bin(9,1/4) >= 7] = 11/8192 (exact) ----
q3 = sum(Fraction(comb(9, j), 4 ** 9) * Fraction(3 ** (9 - j), 1)
         for j in (7, 8, 9))
num = comb(9, 7) * 9 + comb(9, 8) * 3 + 1
check("q3 = P[Bin(9,1/4)>=7] = 11/8192 (exact)",
      q3 == Fraction(num, 4 ** 9) == Fraction(11, 8192))

# ---- block 2: density at L=400 >= 0.7, existence admission ----
L = 400
dens = Fraction(1, 1) - Fraction(L * 11, 2 * 8192) - Fraction(L, 4 ** 9)
prim_loss = Fraction(sum(4 ** d for d in range(1, L) if L % d == 0), 4 ** L)
check("density: 1/60 + (L-2)/60^3 <= 1/20 at L=400 (exact)",
      Fraction(1, 60) + Fraction(L - 2, 60 ** 3) <= Fraction(1, 20))
check("density: comparison graphs are forests for every j at L=400",
      all(is_forest(400, j) for j in range(1, 400)))
check("density: P[S primitive in A_dag(400)] >= 0.7299 - 4^-190 >= 0.7",
      dens - prim_loss >= Fraction(7, 10)
      and prim_loss < Fraction(1, 4 ** 190))
print("       density bound = %.4f (primitivity loss < 4^-190)" % float(dens))

# existence-based admission repair: the audit witness has W_0 small but the
# least unique 9-mer large, yet some unique 9-mer is admitted.
R = "GCTGCGTGC"
block = "A" * 9 + "C" + "A" * 8 + "C" + "A" * 8 + "C" + "A" * 8 + "C"
sw = R + "CGT" * 59 + block + "CGT" * 59
ws = Counter(windows_cyclic(sw, 9))
uniq = unique_kmers(sw)
w0 = false_weight(sw, R)
wl = false_weight(sw, uniq[0])
wmin = min(false_weight(sw, a) for a in uniq)
check("existence repair: audit witness primitive, W_0 unique <= 1/20, "
      "least unique > 1/20, some unique <= 1/20",
      len(sw) == 400 and is_primitive(sw) and ws[R] == 1
      and w0 <= Fraction(1, 20) and uniq[0] == "A" * 9
      and wl > Fraction(1, 20) and wmin <= Fraction(1, 20))
print("       witness: W(window 0) ~ %.3e; W(least unique) ~ %.6f; "
      "min unique W ~ %.3e" % (float(w0), float(wl), float(wmin)))

# ---- block 3: pT, gap ----
pT = Fraction(19, 20) ** 9
check("pT = (19/20)^9 >= 0.63 (exact integers)", pT >= Fraction(63, 100))
pcorr = Fraction(63, 100) * Fraction(19, 20) - Fraction(1, 20)
check("vote gap = 1097/2000 - 1/15 = 2891/6000 (exact)",
      pcorr == Fraction(1097, 2000)
      and pcorr - Fraction(1, 15) == Fraction(2891, 6000))
gap = Fraction(2891, 6000)

# ---- block 4: packet constant, integer u, rational ln L threshold ----
check("C0: 14000*17/1e-8 = 2.38e13 <= 3e13 (exact integers)",
      14000 * 17 * 10 ** 8 <= 3 * 10 ** 13)
check("2^45 >= 3e13 (exact)", 2 ** 45 >= 3 * 10 ** 13)
check("u=ceil(t)+45: u+14 <= t+60 and 17(t+lnL) >= t+60 for t>=3, lnL>=5",
      17 >= 1 and 16 * 3 + 17 * 5 - 60 >= 0)
check("slice (P-sound): 3e5(u+lnL) >= 14000(u+14) at u=3, lnL=5 (exact)",
      3 * 10 ** 5 * (3 + 5) >= 14000 * (3 + 14))
check("rational ln bounds: 5 < ln 400, ln(4^9) < 13, ln(3*4^9) < 14",
      e_lower >= Fraction(2718, 1000) and 272 ** 5 < 400 * 100 ** 5
      and 2718 ** 13 > 4 ** 9 * 1000 ** 13
      and 2718 ** 14 > 3 * 4 ** 9 * 1000 ** 14)

# ---- block 5: Hoeffding slopes for votes (gap^2/2) and margins (gap^2/8) ----
slope2 = Fraction(14000 * 400, 1) * gap * gap / 2
slope8 = Fraction(14000 * 400, 1) * gap * gap / 8
check("vote slope 14000*400*gap^2/2 >= 650000 (exact)", slope2 >= 650000)
check("margin slope 14000*400*gap^2/8 >= 160000 (exact)", slope8 >= 160000)
check("union bounds at u=3: slope*(u+14) >= 0.7(u+2)+14 (exact)",
      slope2 * 17 >= Fraction(7, 10) * 5 + 14
      and slope8 * 17 >= Fraction(7, 10) * 5 + 14)
print("       slopes: vote %.1f, margin %.1f" % (float(slope2), float(slope8)))

# ---- block 6: family S_L = A^9 + (CGT)* at L=400,1600 ----
for Lf in (400, 1600):
    bg = ("CGT" * ((Lf - 9) // 3 + 1))[:Lf - 9]
    s = "A" * 9 + bg
    assert len(s) == Lf
    wsf = windows_cyclic(s, 9)
    assert is_primitive(s)
    assert wsf.count("A" * 9) == 1
    wnum = sum(60 ** (9 - sum(1 for x, y in zip(w, "A" * 9) if x != y))
               for w in wsf if w != "A" * 9)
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
# not R1: C^8 has loop + 2 G exits + 1 A exit (3 non-loop, multiplicity)
exits = Counter()
for i in range(400):
    v = su[i:i + 8] if i + 8 <= 400 else su[i:] + su[:i + 8 - 400]
    exits[(v, su[(i + 8) % 400])] += 1
check("U2 member: not R1 (C^8 has loop + 2 G + 1 A exits; 3 non-loop)",
      not is_R1(su) and exits[("C" * 8, "C")] >= 1
      and exits[("C" * 8, "G")] == 2 and exits[("C" * 8, "A")] == 1)
check("U2 member: no singleton (counts A,C,G,T = 9,389,2,0)",
      sorted(su.count(c) for c in "ACGT") == [0, 2, 9, 389])
check("U2 member: W_1 = 247588048/660969 > 40 = L/10, so not (H)",
      W_shift(su, 1, 6) == Fraction(247588048, 660969)
      and W_shift(su, 1, 6) > Fraction(400, 10))
folds_ok = True
for h in (1, 2, 4, 5, 8):
    strict, total = fold_stats(su, h)
    if not strict or total != 11:
        folds_ok = False
check("U2 member: all folds h in {1,2,4,5,8} strict majority, total 11 != 1",
      folds_ok)
check("U2 member: H_ACAG vacuous at L=400 (<1600), directly G-count 2 < 50",
      400 < 1600 and su.count("G") == 2 and su.count("G") * 8 < 400)
check("U2 member: NP1-home vacuous at L=400 (<2000)", 400 < 2000)

# ---- block 8: reflection mates L=30 have no unique 9-mer ----
for marks in ({0, 9, 19}, {0, 9, 20}):
    w = ["C" if i in marks else "A" for i in range(30)]
    s = "".join(w)
    wsr = windows_cyclic(s, 9)
    assert all(wsr.count(x) >= 3 for x in set(wsr)) and len(wsr) == 30
check("reflection mates L=30: every 9-mer count >= 3, none unique (exact)",
      True)

# ---- block 9: envelope |g|L <= 3nL ----
check("envelope |g|L <= 3nL for n >= L (exact)",
      all((n + L0 + 1) * L0 <= 3 * n * L0
          for L0, n in ((2, 2), (400, 400), (262144, 262144))))

# ---- block 10: k_a(400) = 6 via 2.718 < e < 2.72 ----
check("k_a(400) = 6 via 2.718^6 > 400 > 2.718^5 (exact integers)",
      2718 ** 6 > 400 * 1000 ** 6 and 272 ** 5 < 400 * 100 ** 5)

print("OK: all full-read B=L anchor checks passed")
