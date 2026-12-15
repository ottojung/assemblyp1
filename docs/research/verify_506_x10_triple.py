#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-triple-506.md (#506 milestone 2,
exactly eps = 1/20, slice B = L).

Standard library and fractions.Fraction only. No randomness except the
labelled seeded Monte Carlo block [G], which is evidence only and on which
no decision in the note depends. No floating point in any exact block.

Blocks:
[A] channel constants, triple tolerance/gap arithmetic, concentration
    budgets at n = 1000 L (u+2) for u = 3..59, yardstick constant;
[B] literal-read-law enumeration: E[F_D] from q_S equals the closed-form
    expansion sum_J alpha^{k-|J|} beta^{|J|} N_{D_J}/L for k=2,3 (binary
    L=2..5, quaternary L=2,3 and six L=4 truths) and k=4 (binary L=4,5);
[C] the orient obstruction pair (S*,g*) at L=33 rechecked from scratch:
    counts, primitivity, distinct classes, Lambda(g*), pair equality at
    Lambda(g*), SING \\ H^(16), and the exact triple-mean gap at
    offsets (0,1,6) for the cell (G,A,G);
[D] explicit L=600 sparse-marker obstruction for the natural
    Lambda-derived triple patterns (both parametrisations (0,p,p+q) and
    (0,p,q)): greedy Golomb marks, candidate g*, truth S obtained by
    moving one G marker to a Delta-isolated position; equal counts,
    primitivity, distinct classes, SING \\ H^(16), equal pair matrices
    at Lambda(g*), equal triple counts and equal triple/pair means at
    every natural pattern; a lag outside Delta separates (scope check);
[E] isolated-move lemma stress on the explicit pair: every size-3 and
    size-4 offset set whose directed differences lie in Delta has equal
    pattern counts in S and g*;
[F] diagonal counting arithmetic (sum-of-cubes identity instances and
    the Delta size bound for sample (k,M));
[G] seeded Monte Carlo on g* (evidence only).
"""

import itertools
import random
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + msg)
    print("[ok]", msg)


SIGMA = "ACGT"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
BETA2 = BETA * BETA
BETA3 = BETA ** 3

_PAT_CACHE = {}


def rot_eq(a, b):
    return len(a) == len(b) and a in (b + b)


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def derived_lags(w):
    """Lambda(w) as in x10-orient-506.md: {1} + singleton-singleton cyclic
    distances + forward/backward nearest-letter distances from singleton
    positions (each present letter != the singleton letter)."""
    n = len(w)
    cnt = Counter(w)
    present = [b for b in SIGMA if cnt[b] > 0]
    lags = {1}
    sing = [i for i in range(n) if cnt[w[i]] == 1]
    for x in sing:
        for y in sing:
            if x != y:
                lags.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d = 1
            while w[(x + d) % n] != b:
                d += 1
            lags.add(d)
            d = 1
            while w[(x - d) % n] != b:
                d += 1
            lags.add((-d) % n)
    lags.discard(0)
    return sorted(lags)


def pattern_counts(w, D):
    """Counter of letter tuples at offset set D over all cyclic anchors."""
    key = (w, D)
    if key in _PAT_CACHE:
        return _PAT_CACHE[key]
    n = len(w)
    c = Counter()
    for a in range(n):
        c[tuple(w[(a + d) % n] for d in D)] += 1
    _PAT_CACHE[key] = c
    return c


def mu_pattern(w, D, tau):
    """Exact E[F_D(tau)] under truth w by the subset expansion:
    (1/L) sum_{J subseteq D} alpha^{k-|J|} beta^{|J|} N_{D_J}(w)(tau_J)."""
    L = len(w)
    k = len(D)
    total = Fraction(0)
    for mask in range(1 << k):
        J = [j for j in range(k) if mask >> j & 1]
        DJ = tuple(D[j] for j in J)
        tauJ = tuple(tau[j] for j in J)
        if J:
            nj = pattern_counts(w, DJ).get(tauJ, 0)
        else:
            nj = L
        total += (ALPHA ** (k - len(J))) * (BETA ** len(J)) * nj
    return total / L


def literal_means_grouped(S, Ds):
    """Exact E[F_D(tau)] for all listed D and all tau, by literal enumeration
    of q_S over all reads y in SIGMA^L (the channel ranges over all four
    letters even when the truth is binary).

    Integer form: K(match)=57/60, K(mismatch)=1/60, so with
    w(y) = sum_r 57^{matches(y, rot_r S)} we have
    q_S(y) = w(y)/(L*60^L) and E[F_D(tau)] = (sum_y w(y) cnt_{D,tau}(y))
    / (L^2 * 60^L).  Grouped by (D,tau) over anchors."""
    L = len(S)
    denom = L * L * (60 ** L)
    weighted = []
    for y in itertools.product(SIGMA, repeat=L):
        wsum = 0
        for r in range(L):
            m = sum(1 for i in range(L) if y[i] == S[(i + r) % L])
            wsum += 57 ** m
        weighted.append((y, wsum))
    out = {}
    for D in Ds:
        acc = Counter()
        for y, wsum in weighted:
            for a in range(L):
                acc[tuple(y[(a + d) % L] for d in D)] += wsum
        for tau, num in acc.items():
            out[(D, tau)] = Fraction(num, denom)
    return out


def greedy_golomb(num_g, nmax):
    """Marks 0=x0<x1<... with all positive pairwise differences distinct:
    repeatedly take the smallest next mark whose differences to existing
    marks are all new."""
    marks = [0]
    diffs = set()
    while len(marks) <= num_g:
        found = None
        for x in range(marks[-1] + 1, nmax + 1):
            new = [x - m for m in marks]
            if any(d in diffs for d in new):
                continue
            found = x
            break
        if found is None:
            raise AssertionError("greedy Golomb search exhausted")
        for m in marks:
            diffs.add(found - m)
        marks.append(found)
    return marks


def distinct_windows(w, kwin):
    n = len(w)
    return Counter("".join(w[(i + j) % n] for j in range(kwin)) for i in range(n))


# ------------------------------------------------------------------ [A]
check(ALPHA + BETA == Fraction(19, 20), "[A] alpha+beta = 19/20 (stay probability)")
check(BETA3 == Fraction(2744, 3375), "[A] beta^3 = 2744/3375 exact")
# triple tolerance tau3 = beta^3/(3L) = 2744/(10125 L); a one-count triple
# difference with all subpattern counts equal moves the mean by beta^3/L = 3 tau3.
check(Fraction(2744, 10125) * 3 == BETA3, "[A] 3*tau3 coefficient = beta^3 (gap = 3 tau3)")
# Budget at n = 1000 L (u+2) for the natural triple patterns:
# cells <= 2 * 37^2 * 64 = 175232 (McDiarmid factor 2 included);
# per-cell exponent E = 2 tau3^2 nL / 9 = (2744/10125)^2 * (2000/9) * (u+2).
check(Fraction(27, 10) ** 13 > 175232,
      "[A] (27/10)^13 > 175232, so ln(union) <= 13 (using e > 27/10)")
check(Fraction(27, 10) ** 7 > 1024,
      "[A] (27/10)^7 > 1024 = 2^10, so ln2 <= 7/10 (using e > 27/10)")
Ecoef3 = Fraction(2744, 10125) ** 2 * Fraction(2000, 9)
for u in range(3, 60):
    if Ecoef3 * (u + 2) < Fraction(7, 10) * (u + 2) + 13:
        raise AssertionError("triple budget fails at u=%d" % u)
check(True, "[A] triple exponent at n=1000L(u+2) exceeds (7/10)(u+2)+13 for u=3..59 "
            "(ln2<=7/10, union<=175232)")
# Pairs at the same n only get stronger than the orient budget n=200L(u+2):
# exponent (196/675)^2 * 500 (u+2), need >= (7/10)(u+2) + 8 (ln1184<=8).
check(Fraction(27, 10) ** 8 > 1184, "[A] (27/10)^8 > 1184, so ln1184 <= 8")
Ecoef2 = Fraction(196, 675) ** 2 * 500
for u in range(3, 60):
    if Ecoef2 * (u + 2) < Fraction(7, 10) * (u + 2) + 8:
        raise AssertionError("pair budget fails at u=%d" % u)
check(True, "[A] pair exponent at n=1000L(u+2) exceeds (7/10)(u+2)+8 for u=3..59")
# Letter counts by McDiarmid: Pr[|C_b/n - mean| > 1/4] <= 2exp(-n/(8L));
# union 8 letters factor: exponent 125(u+2) at n=1000L(u+2), ln8<=21/10.
for u in range(3, 60):
    if 125 * (u + 2) < Fraction(7, 10) * (u + 2) + Fraction(21, 10):
        raise AssertionError("counts budget fails at u=%d" % u)
check(True, "[A] counts exponent 125(u+2) exceeds (7/10)(u+2)+21/10 for u=3..59")
# Yardstick: 1000 = 10^11 * 10^-8 and ln L > 2 for L>=400 (e<14/5, (14/5)^2<400).
check(Fraction(14, 5) ** 2 < 400 and 1000 * 10 ** 8 == 10 ** 11,
      "[A] lnL>2 (L>=400) and 1000=10^11*10^-8, so n=1000L(u+2) <= 10^11 N*(L,L,2^-u)")

# ------------------------------------------------------------------ [B]
cases = 0
# binary truths, k=2 and k=3 (reads enumerated over all of SIGMA)
for L in range(2, 6):
    Ds = []
    for p in range(1, L):
        Ds.append((0, p))
    for sub in itertools.combinations(range(1, L), 2):
        Ds.append((0,) + sub)
    for tup in itertools.product("AC", repeat=L):
        S = "".join(tup)
        lit = literal_means_grouped(S, Ds)
        for D in Ds:
            for tau in itertools.product("AC", repeat=len(D)):
                if lit.get((D, tau), Fraction(0)) != mu_pattern(S, D, tau):
                    raise AssertionError("k=2/3 mean mismatch binary %s D=%s" % (S, D))
                cases += 1
check(True, "[B] literal q_S enumeration equals subset-expansion mean for k=2,3 "
            "on all binary truths L=2..5 (%d cases so far)" % cases)
# binary k=4, L=4,5
cases4 = 0
for L in (4, 5):
    Ds4 = [(0,) + sub for sub in itertools.combinations(range(1, L), 3)]
    for tup in itertools.product("AC", repeat=L):
        S = "".join(tup)
        lit = literal_means_grouped(S, Ds4)
        for D in Ds4:
            for tau in itertools.product("AC", repeat=4):
                if lit.get((D, tau), Fraction(0)) != mu_pattern(S, D, tau):
                    raise AssertionError("k=4 mean mismatch binary %s D=%s" % (S, D))
                cases4 += 1
check(True, "[B] literal q_S enumeration equals expansion mean for k=4 "
            "on all binary truths L=4,5 (%d cases)" % cases4)
# quaternary truths L=2,3 (k=2; k=3 when L=3) and six L=4 truths
casesq = 0
truths_q = ["".join(t) for L in (2, 3) for t in itertools.product(SIGMA, repeat=L)]
truths_q += ["ACGT", "AAAA", "ACAC", "ATAT", "AACG", "TGCA"]
for S in truths_q:
    L = len(S)
    Ds = [(0, p) for p in range(1, L)]
    if L >= 3:
        Ds += [(0,) + sub for sub in itertools.combinations(range(1, L), 2)]
    lit = literal_means_grouped(S, Ds)
    for D in Ds:
        for tau in itertools.product(SIGMA, repeat=len(D)):
            if lit.get((D, tau), Fraction(0)) != mu_pattern(S, D, tau):
                raise AssertionError("quat mean mismatch %s D=%s" % (S, D))
            casesq += 1
check(True, "[B] literal q_S enumeration equals expansion mean (k=2,3) on quaternary "
            "L=2,3 all truths and six L=4 truths (%d cases)" % casesq)

# ------------------------------------------------------------------ [C]
SSTAR = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
GSTAR = "GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA"
check(len(SSTAR) == 33 and len(GSTAR) == 33, "[C] orient obstruction pair length 33")
check(primitive(SSTAR) and primitive(GSTAR), "[C] S*,g* primitive")
check(Counter(SSTAR) == Counter(GSTAR) == Counter({"A": 28, "G": 4, "T": 1}),
      "[C] equal counts A^28 G^4 T^1, SING via T")
check(not rot_eq(SSTAR, GSTAR), "[C] [S*] != [g*] distinct classes")
lam_g = derived_lags(GSTAR)
check(lam_g == [1, 5, 26, 32], "[C] Lambda(g*) = [1,5,26,32] (recomputed)")
check(all(pattern_counts(SSTAR, (0, p)) == pattern_counts(GSTAR, (0, p)) for p in lam_g),
      "[C] ordered pair counts of S*,g* EQUAL at every lag of Lambda(g*)")
w16 = distinct_windows(SSTAR, 16)
check(len(w16) < 33, "[C] S* not in H^(16): %d distinct cyclic 16-windows < 33" % len(w16))
# triple means at offsets (0,1,6), cell (G,A,G): decomposition check.
# pair counts at lags 1,5 equal (above); lag-6 pair (G,G): 0 vs 1;
# triple count (G,A,G) at (0,1,6): 0 vs 1.
D016 = (0, 1, 6)
check(pattern_counts(SSTAR, D016).get(("G", "A", "G"), 0) == 0
      and pattern_counts(GSTAR, D016).get(("G", "A", "G"), 0) == 1,
      "[C] triple (G,A,G) at offsets (0,1,6): count 0 in S*, 1 in g*")
check(pattern_counts(SSTAR, (0, 6)).get(("G", "G"), 0) == 0
      and pattern_counts(GSTAR, (0, 6)).get(("G", "G"), 0) == 1,
      "[C] pair (G,G) at lag 6: count 0 in S*, 1 in g*")
diff_mean = mu_pattern(GSTAR, D016, ("G", "A", "G")) - mu_pattern(SSTAR, D016, ("G", "A", "G"))
expect = (ALPHA * BETA2 * 1 + BETA3 * 1) / 33
check(diff_mean == expect and diff_mean > 0,
      "[C] exact triple-mean gap (G,A,G) at (0,1,6) = %s = (alpha*beta^2+beta^3)/33 > 0"
      % diff_mean)

# ------------------------------------------------------------------ [D]
L_BIG = 600
NUM_G = 15
marks = greedy_golomb(NUM_G, 500)
check(marks == [0, 1, 3, 7, 12, 20, 30, 44, 65, 80, 96, 122, 147, 181, 203, 251],
      "[D] greedy Golomb marks (T at 0, %d G marks): %s" % (NUM_G, marks))
pos_diffs = [marks[j] - marks[i] for i in range(len(marks)) for j in range(i + 1, len(marks))]
check(len(pos_diffs) == len(set(pos_diffs)) == 120,
      "[D] all 120 positive pairwise differences of the mark set are distinct (Golomb)")
check(marks[-1] == 251 < L_BIG // 2, "[D] max mark 251 < L/2 = 300")
F0 = marks[:]  # fixed non-A positions of g*: 0 is T, the rest are G
gw = ["A"] * L_BIG
gw[0] = "T"
for x in marks[1:]:
    gw[x] = "G"
G_BIG = "".join(gw)
lam_big = derived_lags(G_BIG)
check(lam_big == [1, 2, 251, 599], "[D] Lambda(g*) for the L=600 candidate = %s" % lam_big)
# natural triple offset sets: (0,p,p+q) and (0,p,q), p,q in Lambda, distinct offsets
tri_sets = set()
for p in lam_big:
    for q in lam_big:
        d1 = tuple(sorted({0, p, (p + q) % L_BIG}))
        if len(d1) == 3:
            tri_sets.add(d1)
        d2 = tuple(sorted({0, p, q}))
        if len(d2) == 3:
            tri_sets.add(d2)
pair_sets = [(0, p) for p in lam_big]
DELTA = set()
for D in list(tri_sets) + pair_sets:
    for a in D:
        for b in D:
            if a != b:
                DELTA.add((b - a) % L_BIG)
DELTA.discard(0)
check(len(DELTA) == 20, "[D] |Delta| = 20 for pairs+triples at Lambda-derived offsets")
covered = {}
for x in marks[1:]:
    covered[x] = [(y, (y - x) % L_BIG) for y in F0 if (y - x) % L_BIG in DELTA]
uncovered = [x for x in marks[1:] if not covered[x]]
check(len([x for x in marks[1:] if covered[x]]) == 4 and len(uncovered) == 11,
      "[D] exactly 4 of 15 G marks are Delta-covered; 11 uncovered: %s" % uncovered)
X_MOVE = uncovered[0]
x_prime = None
for xp in range(270, L_BIG - 17):
    if xp in F0:
        continue
    if any((xp + d) % L_BIG in F0 for d in DELTA):
        continue
    if (xp - X_MOVE) % L_BIG in DELTA or (X_MOVE - xp) % L_BIG in DELTA:
        continue
    x_prime = xp
    break
check(X_MOVE == 12 and x_prime == 274,
      "[D] moved mark x=%d (smallest uncovered), new position x'=%d (smallest admissible >=270)"
      % (X_MOVE, x_prime))
sw = list(G_BIG)
sw[X_MOVE] = "A"
sw[x_prime] = "G"
S_BIG = "".join(sw)
check(Counter(S_BIG) == Counter(G_BIG) == Counter({"A": 584, "G": 15, "T": 1}),
      "[D] S and g* equal counts A^584 G^15 T^1")
check(primitive(S_BIG) and primitive(G_BIG),
      "[D] S,g* primitive (singleton T forces primitivity; checked directly)")
check(not rot_eq(S_BIG, G_BIG) and S_BIG[0] == G_BIG[0] == "T",
      "[D] [S] != [g*] (T unique in both, representatives at T differ at x,x')")
win16_s = distinct_windows(S_BIG, 16)
check(len(win16_s) < L_BIG and win16_s["A" * 16] >= 2,
      "[D] S in SING\\H^(16): %d distinct 16-windows < 600, A^16 occurs %d times"
      % (len(win16_s), win16_s["A" * 16]))
check(all(pattern_counts(S_BIG, D) == pattern_counts(G_BIG, D) for D in pair_sets),
      "[D] ordered pair counts EQUAL at every lag of Lambda(g*) (pair test accepts)")
check(all(pattern_counts(S_BIG, D) == pattern_counts(G_BIG, D) for D in tri_sets),
      "[D] ordered triple counts EQUAL at all %d natural Lambda-derived offset sets "
      "(both parametrisations, all letter triples)" % len(tri_sets))
sub_sets = set(pair_sets)
for D in tri_sets:
    for r in (1, 2):
        for sub in itertools.combinations(D, r):
            base = sub[0]
            sub_sets.add(tuple(sorted((d - base) % L_BIG for d in sub)))
check(all(pattern_counts(S_BIG, D) == pattern_counts(G_BIG, D) for D in sub_sets),
      "[D] all singleton/pair subpattern counts of the natural triples also EQUAL")
means_eq = True
for D in pair_sets:
    for tau in itertools.product(SIGMA, repeat=2):
        if mu_pattern(S_BIG, D, tau) != mu_pattern(G_BIG, D, tau):
            means_eq = False
for D in tri_sets:
    for tau in itertools.product(SIGMA, repeat=3):
        if mu_pattern(S_BIG, D, tau) != mu_pattern(G_BIG, D, tau):
            means_eq = False
check(means_eq, "[D] exact pair and triple MEANS under q_S and q_g* are IDENTICAL "
                "at every natural pattern (centres equal)")
check(pattern_counts(G_BIG, (0, X_MOVE)).get(("T", "G"), 0) == 1
      and pattern_counts(S_BIG, (0, X_MOVE)).get(("T", "G"), 0) == 0,
      "[D] scope: the lag x=12 itself (0 notin Delta) DOES separate (T,G) counts 1 vs 0")

# ------------------------------------------------------------------ [E]
vals = [0] + sorted(DELTA)
bad = 0
tested3 = set()
for combo in itertools.combinations(vals, 3):
    base = combo[0]
    Dn = tuple(sorted((d - base) % L_BIG for d in combo))
    if len(set(Dn)) < 3:
        continue
    if all((b - a) % L_BIG in DELTA for a in Dn for b in Dn if a != b):
        tested3.add(Dn)
for D in tested3:
    if pattern_counts(S_BIG, D) != pattern_counts(G_BIG, D):
        bad += 1
check(bad == 0, "[E] isolated-move lemma on this pair: all %d size-3 offset sets with "
                "differences in Delta have equal counts" % len(tested3))
tested4 = set()
for combo in itertools.combinations(vals, 4):
    base = combo[0]
    Dn = tuple(sorted((d - base) % L_BIG for d in combo))
    if len(set(Dn)) < 4:
        continue
    if all((b - a) % L_BIG in DELTA for a in Dn for b in Dn if a != b):
        tested4.add(Dn)
bad4 = 0
for D in tested4:
    if pattern_counts(S_BIG, D) != pattern_counts(G_BIG, D):
        bad4 += 1
check(bad4 == 0, "[E] isolated-move lemma: all %d size-4 offset sets with differences "
                 "in Delta have equal counts (k=4 with diffs in Delta obstructed too)"
                 % len(tested4))

# ------------------------------------------------------------------ [F]
for J in range(1, 25):
    if sum(t ** 3 for t in range(1, J + 1)) != (J * (J + 1) // 2) ** 2:
        raise AssertionError("sum of cubes identity fails at J=%d" % J)
check(True, "[F] sum_{t=1}^J t^3 = (J(J+1)/2)^2 for J=1..24 (identity instances; "
            "induction in the note)")
for (k_val, m_val, expect_s) in [(3, 1369, 74 + 1369 * 6), (3, 1, 74 + 6), (4, 100, 74 + 1200)]:
    if 74 + m_val * k_val * (k_val - 1) != expect_s:
        raise AssertionError("Delta bound arithmetic")
check(True, "[F] |Delta| <= 74 + M*k*(k-1) arithmetic instances: (k=3,M=1369)->%d, "
            "(k=3,M=1)->%d, (k=4,M=100)->%d" % (74 + 1369 * 6, 80, 74 + 1200))

# ------------------------------------------------------------------ [G]
# Seeded Monte Carlo (evidence only; floats allowed here, no decision uses it).
rng = random.Random(50633)
n_mc = 3000
acc = 0.0
for _ in range(n_mc):
    r = rng.randrange(33)
    y = []
    for i in range(33):
        s = GSTAR[(i + r) % 33]
        if rng.random() < 1.0 / 20.0:
            s = rng.choice([c for c in SIGMA if c != s])
        y.append(s)
    acc += sum(1 for i in range(33)
               if y[i] == "G" and y[(i + 1) % 33] == "A" and y[(i + 6) % 33] == "G") / 33.0
emp = acc / n_mc
mean_g = float(mu_pattern(GSTAR, D016, ("G", "A", "G")))
mean_s = float(mu_pattern(SSTAR, D016, ("G", "A", "G")))
check(abs(emp - mean_g) < abs(emp - mean_s) and abs(emp - mean_g) < 0.01,
      "[G] MC (evidence only): empirical F_(0,1,6)(G,A,G)=%.6f nearer exact g* mean %.6f "
      "than S* mean %.6f" % (emp, mean_g, mean_s))

print("all checks passed (%d recorded checks)" % CHECKS)
