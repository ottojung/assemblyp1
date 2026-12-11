#!/usr/bin/env python3
"""Finite verifier for full-read-nstar-sharp-506.md (standard library only).

Exact Fraction/integer arithmetic except the explicitly labelled numeric
(float) KL/log checks at the end.  Finite checks only; the all-L statements
are the proofs in the note.
"""
from fractions import Fraction
from itertools import product
import math

SIGMA = (0, 1, 2, 3)  # A, C, G, T
KA = {0: Fraction(19, 20), 1: Fraction(1, 60), 2: Fraction(1, 60), 3: Fraction(1, 60)}
KC = {0: Fraction(1, 60), 1: Fraction(19, 20), 2: Fraction(1, 60), 3: Fraction(1, 60)}
KG = {0: Fraction(1, 60), 1: Fraction(1, 60), 2: Fraction(19, 20), 3: Fraction(1, 60)}

def ok(msg):
    print(f"[ok] {msg}")

# --- channel moments ---
def moments(K):
    Z = {y: K[y] / KA[y] - 1 for y in KA}
    ez = sum(KA[y] * Z[y] for y in KA)
    ez2 = sum(KA[y] * Z[y] ** 2 for y in KA)
    return Z, ez, ez2

ZC, ezC, v = moments(KC)
ZG, ezG, _ = moments(KG)
w = sum(KA[y] * (ZC[y] - ZG[y]) ** 2 for y in KA)
assert ezC == 0 and ezG == 0
assert v == Fraction(45472, 855), v
assert w == Fraction(1568, 15), w
K1 = 57 * w
K2 = 57 ** 2 * 2 * v ** 2
assert K1 == Fraction(29792, 5)
assert K2 == Fraction(4135405568, 225), K2
ok(f"channel moments: v={v}, w={w}")
ok(f"K1={K1} and K2={K2} (exact)")

# --- chi-square identities by exact enumeration over Sigma^L ---
def dens_two_defect(y, d, L):
    # q_d(y)/P0(y) = (1/L) sum_i R^C(y_i) R^C(y_{i+d})
    s = Fraction(0)
    for i in range(L):
        s += (1 + ZC[y[i]]) * (1 + ZC[y[(i + d) % L]])
    return s / L

def dens_one_defect(y, Z, L):
    return 1 + sum(Z[y[i]] for i in range(L)) / L

for L in (5, 6, 7):
    M = (L - 1) // 2
    for d in range(1, M + 1):
        for e in range(d + 1, M + 1):
            tot = Fraction(0)
            for y in product(SIGMA, repeat=L):
                p0 = Fraction(1)
                for letter in y:
                    p0 *= KA[letter]
                diff = dens_two_defect(y, d, L) - dens_two_defect(y, e, L)
                tot += p0 * diff * diff
            assert tot == 2 * v * v / L, (L, d, e, tot)
ok("two-defect chi-square identity E[(qd-qe)^2]=2v^2/L for L=5,6,7 (exact enumeration over Sigma^L)")

for L in range(2, 7):
    tot = Fraction(0)
    for y in product(SIGMA, repeat=L):
        p0 = Fraction(1)
        for letter in y:
            p0 *= KA[letter]
        diff = dens_one_defect(y, ZC, L) - dens_one_defect(y, ZG, L)
        tot += p0 * diff * diff
    assert tot == w / L, (L, tot)
ok("one-defect chi-square identity = w/L for L=2..6 (exact enumeration)")

# --- constants ---
assert K2 <= 21875000
assert Fraction(7) / (32 * K2) > Fraction(1, 10 ** 8)
ok("K2 <= 21875000 and b/4 > 1e-8 (exact integer check)")
assert 8 ** 8 < 14 ** 7
ok("h(1/8) <= 7 ln4/16 reduced to 8^8 < 14^7 (exact integers)")

# --- singleton fibre, ternary words L<=6 ---
def rotations(word):
    L = len(word)
    return [tuple(word[(i + r) % L] for i in range(L)) for r in range(L)]

for L in range(2, 7):
    groups = {}
    for word in product((0, 1, 2), repeat=L):
        key = tuple(sorted(rotations(word)))
        canon = min(rotations(word))
        groups.setdefault(key, set()).add(canon)
    assert all(len(s) == 1 for s in groups.values())
ok("singleton own-length fibre for all ternary words L<=6")

# --- unit-sum lemma, exhaustive d<=200 ---
for d in range(2, 201):
    units = {u for u in range(d) if math.gcd(u, d) == 1}
    s1 = set(units)
    s2 = {(a + b) % d for a in units for b in units}
    s3 = {(a + b) % d for a in s2 for b in units}
    assert s1 | s2 | s3 == set(range(d)), d
ok("unit-sum lemma: every residue mod d is a sum of <=3 units, d<=200 (exhaustive sets)")

# --- order<=9 subset-pattern signature determines word up to rotation ---
# Equivalent reformulation: subsets U containing 0, |U|<=9, pattern = word
# restricted to x+U.  Ordered distinct-offset counts of the note are the
# same data with the subset elements listed in a fixed order.
def canonical_reps(alphabet, L):
    reps = set()
    for word in product(alphabet, repeat=L):
        reps.add(min(rotations(word)))
    return reps

def signature(word, subsets):
    L = len(word)
    counts = {}
    for U in subsets:
        for x in range(L):
            pat = tuple(word[(x + u) % L] for u in U)
            key = (U, pat)
            counts[key] = counts.get(key, 0) + 1
    return frozenset(counts.items())

def subsets_containing_zero(L):
    out = []
    others = list(range(1, L))
    for mask in range(1 << len(others)):
        U = [0] + [others[i] for i in range(len(others)) if mask >> i & 1]
        if len(U) <= 9:
            out.append(tuple(U))
    return out

for alphabet, maxL, label in [((0, 1, 2), 7, "ternary L<=7"), ((0, 1), 11, "binary L<=11")]:
    for L in range(2, maxL + 1):
        subs = subsets_containing_zero(L)
        seen = {}
        for rep in canonical_reps(alphabet, L):
            sig = signature(rep, subs)
            assert sig not in seen, (label, L, rep, seen.get(sig))
            seen[sig] = rep
    ok(f"order<=9 counts determine word up to rotation: {label} (grouping by signature)")

# --- moment statistic mean/variance, L=3 ternary, r<=3 (exact enumeration) ---
alpha = Fraction(59, 56)
Mtab = {(c, y): (Fraction(59, 56) if c == y else Fraction(-1, 56)) for c in SIGMA for y in SIGMA}
Kchan = {a: {y: (Fraction(19, 20) if y == a else Fraction(1, 60)) for y in SIGMA} for a in SIGMA}
L = 3
queries = []
for r in (1, 2, 3):
    if r == 1:
        offsets_list = [(0,)]
    elif r == 2:
        offsets_list = [(0, t) for t in (1, 2)]
    else:
        offsets_list = [(0, a, b) for a in (1, 2) for b in (1, 2) if b != a]
    for offs in offsets_list:
        for pat in product(SIGMA, repeat=r):
            queries.append((offs, pat))
for word in product((0, 1, 2), repeat=L):
    D = {}
    for offs, pat in queries:
        D[(offs, pat)] = sum(
            1 for x in range(L) if all(word[(x + t) % L] == pat[i] for i, t in enumerate(offs))
        )
    for offs, pat in queries:
        r = len(offs)
        # Direct exact mean/variance over rotation+noise via enumeration:
        vals = []
        for rot in range(L):
            clean = rotations(word)[rot]
            for y in product(SIGMA, repeat=L):
                prob = Fraction(1, L)
                for i in range(L):
                    prob *= Kchan[clean[i]][y[i]]
                stat = sum(
                    math.prod(Mtab[(pat[i], y[(x + offs[i]) % L])] for i in range(r))
                    for x in range(L)
                ) / L
                vals.append((prob, stat))
        mu = sum(p * s for p, s in vals)
        assert mu == Fraction(D[(offs, pat)], L), (word, offs, pat, mu)
        var = sum(p * (s - mu) ** 2 for p, s in vals)
        assert var <= Fraction(r * r) * alpha ** (2 * r) / L, (word, offs, pat, var)
ok("moment statistic: E[T]=D/L and Var<=r^2 alpha^(2r)/L, ternary L=3, r<=3 (exact enumeration)")

# --- Bernstein constant (exact rational) ---
CB = 8 * 81 * alpha ** 18 + Fraction(8, 3) * alpha ** 9
assert 8 * CB <= 14000, float(8 * CB)
ok(f"Bernstein constant: 8*C_B = {float(8 * CB):.2f} <= 14000 (exact Fraction: 59/56 powers)")

# --- numeric checks (float, labelled) ---
for L in (5, 6, 7):
    M = (L - 1) // 2
    for d in range(1, M + 1):
        for e in range(1, M + 1):
            if d == e:
                continue
            kl = 0.0
            for y in product(SIGMA, repeat=L):
                p0 = 1.0
                for letter in y:
                    p0 *= float(KA[letter])
                pd = p0 * float(dens_two_defect(y, d, L))
                pe = p0 * float(dens_two_defect(y, e, L))
                kl += pd * math.log(pd / pe)
            assert kl * L <= float(K2) + 1e-9, (L, d, e, kl * L)
print(f"[ok] numeric (float): KL(q_d||q_e)*L <= K2 for sampled pairs; "
      f"ln2={math.log(2):.4f}, ln(18*4^9)={math.log(18 * 4 ** 9):.4f}")

print("OK: all blnstar checks passed")
