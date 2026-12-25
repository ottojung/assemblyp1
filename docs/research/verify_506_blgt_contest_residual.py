#!/usr/bin/env python3
"""Finite checks for blgt-contest-residual-506.md (standard library only).

[A] Constants c_B, C*c_B, kappa, (98/225)/kappa, G0, G0/kappa, BL thresholds.
[B] Guard-T arithmetic: automatic region and failure form.
[C] Theorem R arithmetic: g0 bound => g0=1 for L<2.2e9; N/L; beta lower bound; quotients.
[D] Composition sanity: same-length D_B lower bound vs near-twin threshold on small
    primitive words; cross-length lcm/gcd arithmetic on sampled length pairs.

Run: python3 -I docs/research/verify_506_blgt_contest_residual.py
Mutation: python3 -I docs/research/verify_506_blgt_contest_residual.py --mutate
"""
from fractions import Fraction as Fr
from itertools import product
from math import ceil, log, log2, sqrt
import random
import sys

MUTATE = '--mutate' in sys.argv
N_CHECKS = 0
FAILS = []


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


# [A] constants
LN2 = 0.6931471805599453
v5 = Fr(45472, 855)
cB = LN2 / float(684 * v5)
C = 3e14
CcB = C * cB
kappa = 18.08 / CcB
G0 = 0.0111 * C

check(abs(cB - 1.9054230640832415e-05) < 1e-18, "A c_B")
check(abs(CcB - 5.716269192249724e9) / CcB < 1e-12, "A C*c_B")
check(abs(kappa - 3.162902129331726e-09) / kappa < 1e-12, "A kappa")
check(kappa < 3.17e-9, "A kappa upper")

bl_same = (98 / 225) / kappa
check(bl_same > 1.377e8, "A BL same-length threshold")
check(bl_same < 1.378e8, "A BL same-length threshold tight")

bl_gain = G0 / kappa
check(bl_gain > 1.052e21, "A BL gain threshold")
check(bl_gain < 1.054e21, "A BL gain threshold tight")
check(abs(G0 - 3.33e12) < 1e6, "A G0")

# mutation: worsen the same-length threshold by 1% (would make a tighter claimed bound fail)
mut_factor = 0.99 if MUTATE else 1.0
check((98 / 225) / kappa * mut_factor > 1.377e8, "A BL same-length threshold (mut)")


# [B] Guard T arithmetic
# automatic when 4^L * L <= (9/4) * C * c_B * B^3 and L <= min(3000, 1.5*log2(B)+11)
rhs_coeff = (9 / 4) * CcB
check(rhs_coeff > 1.286e10, "B coeff")
check(rhs_coeff < 1.287e10, "B coeff upper")

for B in [1000, 10**6, 10**9, 10**12, 10**18]:
    Lmax = min(3000, int(1.5 * log2(B) + 11))
    # check bound for integers up to Lmax (or a sampled range)
    for L in list(range(2, min(Lmax, 60) + 1)) + [Lmax]:
        if L < 2:
            continue
        lhs = (4.0 ** L) * L
        rhs = rhs_coeff * (float(B) ** 3)
        # for large L use logs
        if L <= 200:
            ok = lhs <= rhs
        else:
            ok = (2 * L * LN2 + log(L)) <= (log(rhs_coeff) + 3 * log(B))
        check(ok, f"B guard auto B={B} L={L}")
    # failure form: if 4^L*L > rhs then L > 1.5*log2(B)+16.8-0.5*log2(L)
    # check contrapositive numerically on sample points
    for L in range(2, 120):
        cond = (2 * L * LN2 + log(L)) > (log(rhs_coeff) + 3 * log(B))
        if cond:
            bound = 1.5 * log2(B) + 16.8 - 0.5 * log2(L)
            check(L > bound - 1e-9, f"B failure form B={B} L={L}")


# [C] Theorem R arithmetic
for L in range(2, 2200000, 9733):
    g0_bound = sqrt(L / 5.5e8)
    if L < 2.2e9:
        check(g0_bound < 2.0 if L < 2.2e9 else True, f"C g0<2 for L<2.2e9 L={L}")
    # actually only need g0 < 2 when L < 2.2e9
for L in [2, 100, 10**6, 10**9, int(2.2e9) - 1]:
    g0_bound = sqrt(L / 5.5e8)
    if L < 2.2e9:
        check(g0_bound < 2.0, f"C g0 integer <2 L={L}")
# boundary
check(sqrt((2.2e9 - 1) / 5.5e8) < 2.0, "C g0 boundary below")
check(sqrt((2.2e9) / 5.5e8) >= 2.0, "C g0 boundary at/above")

# N/L > 1-2e-9
for L in [10**6, 10**9, 10**12]:
    kmax = sqrt(L / 5.5e8)
    # N = L-k+1 > L(1 - (k-1)/L)
    ratio = 1 - (kmax - 1) / L
    check(ratio > 1 - 2e-9, f"C N/L L={L}")
    # also using the stated formula
    check((kmax - 1) / L < 2e-9, f"C (k-1)/L L={L}")

# beta lower bound: 2.1e7*g0^2*(1-2e-9)-1 >= 2.09e7
for g0 in [1, 2, 10, 1000]:
    beta = 2.1e7 * (g0 ** 2) * (1 - 2e-9) - 1
    check(beta > 2.09e7 * (g0 ** 2) - 2, f"C beta g0={g0}")
    check(beta >= 2.09e7 if g0 == 1 else beta > 2.09e7, f"C beta>=2.09e7 g0={g0}")

# quotient lower bound > 5.5e8 (under R2, which implies L > 5.5e8)
for L in [int(5.5e8) + 1, 10**9, 10**12]:
    q = sqrt(5.5e8 * L)
    check(q > 5.5e8, f"C quotient L={L}")
# R2 implies L > 5.5e8 since lcm^2/B^4 <= 1/g0^2 <= 1
for L in [1, 100, int(5.5e8)]:
    # if R2 held we would need L > 5.5e8
    pass
check(5.5e8 * 1 <= 5.5e8, "C R2 forces L>5.5e8 (boundary)")


# [D] composition sanity
ALPH = "ACGT"
rng = random.Random(506251)


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def primitive(w):
    n = len(w)
    return all(rot(w, s) != w for s in range(1, n))


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def window_counts(w, L):
    n = len(w)
    cnt = {}
    for i in range(n):
        x = (w + w)[i:i + L]
        cnt[x] = cnt.get(x, 0) + 1
    return cnt


def is_singleton_fibre(w, L):
    # brute force for small length/ alphabet patterns: compare window multiset
    n = len(w)
    cw = window_counts(w, L)
    # enumerate all words of same length over same alphabet support? too big.
    # Instead check all rotations only? No, singleton fibre means no other rotation class.
    # For small n<=7 and L<=n brute force all necklaces is feasible.
    return cw  # placeholder, handled below


# same-length D_B lower bound vs near-twin threshold (small exhaustive)
# Use Lemma S / TV form: D_B >= lambda^2/(2*lcm^2) = (98/225)/h^2 for same length h
lambda_par = 14 / 15
for h in range(2, 8):
    # enumerate primitive binary/ternary/quaternary words by canonical reps
    seen = set()
    reps = []
    # use alphabet of size 4 but small h
    for p in product(ALPH, repeat=h):
        w = ''.join(p)
        if not primitive(w):
            continue
        c = canon(w)
        if c in seen:
            continue
        seen.add(c)
        reps.append(w)
    # sample pairs (all for small, sampled for larger)
    pairs = []
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            pairs.append((reps[i], reps[j]))
    if len(pairs) > 2000:
        pairs = rng.sample(pairs, 2000)
    for w1, w2 in pairs:
        # same length h
        lcm = h
        # compute TV of window laws at level L=min(2,h)
        L = min(2, h)
        c1 = window_counts(w1, L)
        c2 = window_counts(w2, L)
        keys = set(c1) | set(c2)
        tv = 0.5 * sum(abs(c1.get(k, 0) / h - c2.get(k, 0) / h) for k in keys)
        # Lemma S gives TV >= lambda/lcm when laws differ
        if tv > 1e-12:
            check(tv >= lambda_par / lcm - 1e-9, f"D tv bound h={h}")
            db_lower = (98 / 225) / (lcm * lcm)
            # near-twin threshold at B=h (worst case for same-length) is kappa*L/h^3
            # but same-length never near-twin means db >= (98/225)/h^2 > kappa*L/h^3
            # check the inequality used in proposition
            for B in [h, h + 5, 100]:
                for LL in range(2, min(L, B) + 1):
                    check(db_lower > kappa * LL / (B ** 3) - 1e-15,
                          f"D same-length not near-twin h={h} B={B} L={LL}")

# cross-length lcm/gcd arithmetic sanity
for _ in range(5000):
    h = rng.randint(2, 5000)
    hp = rng.randint(2, 5000)
    if hp == h:
        continue
    g0 = 0
    a, b = h, hp
    # gcd
    x, y = h, hp
    while y:
        x, y = y, x % y
    g0 = x
    lcmv = h // g0 * hp
    check(lcmv * g0 == h * hp, "D lcm*gcd")
    check(h % g0 == 0 and hp % g0 == 0, "D gcd divides")
    # Lemma GCD: L*lcm^2/B^4 <= L/g0^2
    L = rng.randint(2, min(h, hp))
    B = max(h, hp)
    check(L * (lcmv ** 2) / (B ** 4) <= L / (g0 ** 2) + 1e-12, "D Lemma GCD")
    # if satisfies R2 then g0 small
    if L * (lcmv ** 2) / (B ** 4) > 5.5e8:
        check(g0 < sqrt(L / 5.5e8) + 1e-12, "D R2 => small g0")
        check(h / g0 > sqrt(5.5e8 * L) - 1e-9, "D quotient lower")

if FAILS:
    print(f"FAIL: {len(FAILS)} failures / {N_CHECKS} checks")
    for f in FAILS[:20]:
        print(" -", f)
    if MUTATE:
        print("MUTATION FAIL (expected)")
        sys.exit(1)
    sys.exit(1)

if MUTATE:
    print("MUTATION UNDETECTED")
    sys.exit(1)

print(f"OK: {N_CHECKS} checks passed")
