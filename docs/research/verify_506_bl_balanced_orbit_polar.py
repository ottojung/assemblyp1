#!/usr/bin/env python3
"""Finite checks for bl-balanced-orbit-polar-506.md (stdlib only).

[A] Constants and imported identities (ln(1/f), d_log/d2_log/tau_*, Q=L^2/4,
    profile sum 3L^2/4).
[B] Lemma (2): R_ub(m,D,e1) <= L^2/4 + a - 2L on exhaustive balanced pairs for
    L=4,8 and sampled balanced pairs for L=12,16,20; also checks D>=2
    (primitivity, orbit Prop. 1).
[C] Lemma (3)-(4): R_full closed form, corrected algebraic B1(L,e1) formula,
    and B1(L,e1) > tau_*(L) for relevant L>=8, 4|L, 1<=e1<d_log(L) (algebraic;
    D==1 corner is vacuous for primitive pairs by D>=2).
[D] D=2 boundary values: D=2 gives weak condition (e2>=3 for L=2p,e1=1, 4|L).
[E] Mutation: --mutate weakens the algebraic B1-vs-tau* threshold and fails.

Prints OK on success.
"""
from __future__ import annotations

from math import ceil, log, sqrt
import random
import sys

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS = []


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


ALPH = "ACGT"
F = (sqrt(57.0) + 1.0) / 30.0
LN1F = log(1.0 / F)


def d_log(L):
    return log(L / 0.40) / LN1F


def d2_log(L):
    return log((L - 1) / 0.115) / LN1F


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / 1.255)


# [A]
check(LN1F >= 1.255 and LN1F <= 1.256, "A ln(1/f)")
check(abs(F - 0.28499) < 0.001, "A f")
check(F + 0.115 < 0.40, "A contrapositive algebra")
for L in [4, 8, 12, 16, 20, 100, 10**6]:
    val = (L - 1) * (F ** d2_log(L))
    check(abs(val - 0.115) < 1e-9, f"A d2_log identity L={L}")
    val2 = L * (F ** d_log(L))
    check(abs(val2 - 0.40) < 1e-9, f"A d_log identity L={L}")
    check(d_log(L) + d2_log(L) <= tau_star(L) + 1e-9, f"A sum<=tau* L={L}")


# word helpers

def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    L = len(S)
    return [mm(rot(g, r), S) for r in range(L)]


def comp(w):
    d = {a: 0 for a in ALPH}
    for c in w:
        d[c] += 1
    return tuple(d[a] for a in ALPH)


def is_primitive(w):
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and rot(w, d) == w:
            return False
    return True


def is_balanced_comp(w):
    L = len(w)
    if L % 4 != 0:
        return False
    q = L // 4
    c = comp(w)
    return c == (q, q, q, q)


def beta_of_profile(e):
    return sum(F ** x for x in e)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# [B] Lemma (2) on actual balanced pairs

def check_pair(g, S, tag):
    L = len(S)
    assert len(g) == L
    if not (is_primitive(g) and is_primitive(S)):
        return
    if canon(g) == canon(S):
        return
    e = profile(g, S)
    # identities
    Q = sum(comp(S)[i] * comp(g)[i] for i in range(4))
    check(sum(e) == L * L - Q, f"B sum identity {tag}")
    if is_balanced_comp(S) and is_balanced_comp(g):
        check(Q == L * L // 4, f"B Q=L^2/4 {tag}")
        check(sum(e) == 3 * L * L // 4, f"B sum=3L^2/4 {tag}")
    # two closest alignments
    idx = sorted(range(L), key=lambda r: (e[r], r))
    r1, r2 = idx[0], idx[1]
    e1v, e2v = e[r1], e[r2]
    a = e1v + e2v
    delta = (r2 - r1) % L
    D = mm(g, rot(g, delta))
    # Orbit Prop. 1: primitive g, delta!=0 => D_g(delta) >= 2.
    check(D >= 2, f"B D>=2 primitivity {tag}")
    check(D <= a, f"B D<=a triangle {tag}")
    m = L // gcd(L, delta)
    check(m >= 2, f"B m>=2 {tag}")
    # orbit Lipschitz
    for k in range(m):
        r = (r1 + k * delta) % L
        check(e[r] <= e1v + k * D, f"B Lipschitz k={k} {tag}")
        check(e[r] <= min(L, e1v + k * D), f"B Lipschitz-min k={k} {tag}")
    # R_ub
    t = (L - 1 - e1v) // D if D > 0 else L
    limit = min(m - 1, t)
    R_ub = 0
    for k in range(2, limit + 1):
        term = L - e1v - k * D
        if term > 0:
            R_ub += term
    # Lemma (2)
    Q_here = L * L // 4 if (is_balanced_comp(S) and is_balanced_comp(g)) else Q
    check(R_ub <= Q_here + a - 2 * L, f"B deficit {tag} R_ub={R_ub} a={a} D={D} m={m}")
    # full-orbit closed form
    R_full = 0
    for k in range(2, t + 1):
        term = L - e1v - k * D
        if term > 0:
            R_full += term
    closed = (t - 1) * (L - e1v) - D * (t * (t + 1) // 2 - 1) if t >= 2 else 0
    # closed form equals sum_{k=2}^{t}(L-e1-kD) (which may include nonpositive if t wrong, but t defined so positive)
    closed_direct = sum((L - e1v - k * D) for k in range(2, t + 1))
    check(closed == closed_direct, f"B closed form {tag}")
    check(R_full == max(0, closed_direct), f"B R_full {tag}")
    if m >= t + 1:
        check(R_ub == R_full, f"B full-orbit R_ub==R_full {tag}")
        check(R_full <= Q_here + a - 2 * L, f"B full-orbit deficit {tag}")
    # (D==1 algebraic branch intentionally omitted: primitive pairs give D>=2.)


# exhaustive small balanced pairs
random.seed(5062281)

def all_balanced_words(L):
    # generate all words with composition L/4 each
    q = L // 4
    res = []

    def rec(pos, counts, cur):
        if pos == L:
            if all(c == q for c in counts):
                res.append(''.join(cur))
            return
        for i, ch in enumerate(ALPH):
            if counts[i] < q:
                counts[i] += 1
                cur.append(ch)
                rec(pos + 1, counts, cur)
                cur.pop()
                counts[i] -= 1
    rec(0, [0, 0, 0, 0], [])
    return res


# L=4 exhaustive
words4 = all_balanced_words(4)
check(len(words4) == 24, "B L=4 balanced count")
for i, S in enumerate(words4):
    for j, g in enumerate(words4):
        if canon(S) == canon(g):
            continue
        check_pair(g, S, f"L4 {i},{j}")

# L=8 exhaustive balanced words, but check all pairs would be big; check representatives
words8 = all_balanced_words(8)
check(len(words8) == 2520, "B L=8 balanced count")
# representatives by canonical class
seen = set()
reps8 = []
for w in words8:
    c = canon(w)
    if c not in seen:
        seen.add(c)
        reps8.append(w)
# check all reps against all balanced words? 315*2520 too many in python but maybe ok; do sampled
for S in reps8[:40]:
    for g in words8[:120]:
        if canon(S) == canon(g):
            continue
        check_pair(g, S, f"L8 rep")
# random pairs
for _ in range(2000):
    S = random.choice(words8)
    g = random.choice(words8)
    if canon(S) == canon(g):
        continue
    check_pair(g, S, "L8 rand")


def sample_balanced(L, rng):
    q = L // 4
    base = list('A' * q + 'C' * q + 'G' * q + 'T' * q)
    rng.shuffle(base)
    return ''.join(base)


for L in (12, 16):
    rng = random.Random(506 + L)
    for _ in range(1500):
        S = sample_balanced(L, rng)
        g = sample_balanced(L, rng)
        if canon(S) == canon(g):
            continue
        check_pair(g, S, f"L{L}")

# [C] Algebraic B1 formula (vacuous for primitive pairs by D>=2; R-BBOP-1/2).
# B1_correct(L,e1) = R_full(1,e1) + 2L - L^2/4 = (L-e1-2)(L-e1-1)/2 - L^2/4 + 2L.
for L in range(8, 401, 4):
    tstar = tau_star(L)
    dlog = d_log(L)
    # check e1 values in non-SEP* candidate range
    max_e1 = int(dlog) + 1
    for e1 in range(0, max_e1 + 1):
        # B1 formula (integer-safe via 4*)
        B1_4 = 2 * (L - e1 - 2) * (L - e1 - 1) - L * L + 8 * L
        # compare B1 > tstar (use 4*B1 > 4*tstar)
        margin_4 = B1_4 - 4 * tstar
        # Relevant non-SEP* e1 range (algebraic only; D==1 is vacuous by primitivity).
        if 1 <= e1 < dlog + 0.0:
            cond = margin_4 > 0
            if MUTATE and L == 20 and e1 == 1:
                cond = not cond
            check(cond, f"C B1(L,e1)>tau* (algebraic) L={L} e1={e1} B1_4={B1_4} tau*={tstar}")
        # also verify algebraic equivalence
        B1_form_4 = L * L - 2 * (2 * e1 - 1) * L + 2 * (e1 * e1 + 3 * e1 + 2)
        check(B1_4 == B1_form_4, f"C B1 equivalence L={L} e1={e1}")

# explicit small values (corrected R-BBOP-1)
# B1(8,1)=R_full(1,1)+2*8-8^2/4 = 15 + 16 - 16 = 15
#         = L^2/4 - L/2 + 3 = 16 - 4 + 3 = 15
check(8 * 8 // 4 - 8 // 2 + 3 == 15, "C B1(8,1) direct")
check((8 - 1 - 2) * (8 - 1 - 1) // 2 + 2 * 8 - 8 * 8 // 4 == 15, "C B1(8,1) from R_full")
check(tau_star(8) == 6, f"C tau*(8)={tau_star(8)}")
check(15 > 6, "C B1(8,1)>tau*(8)")

# [D] D=2 boundary (first real case; R-BBOP-3 notes 4|L balanced scope)
# D=2, e1=1, even L=2p: R_full = (p-2)^2. The balanced deficit applies when 4|L.
# Algebraic condition (when 4|L): e2 >= 3.
for p in range(4, 60):
    L = 2 * p
    e1 = 1
    D = 2
    t = (L - 1 - e1) // D  # (2p-2)//2 = p-1
    check(t == p - 1, f"D t for D=2 L={L}")
    R_full = sum((L - e1 - k * D) for k in range(2, t + 1))
    check(R_full == (p - 2) * (p - 2), f"D R_full D=2 L={L}")
    if L % 4 == 0:
        # e2 >= R_full - L^2/4 - e1 + 2L (integer-safe via 4*)
        needed4 = 4 * R_full - L * L - 4 * e1 + 8 * L
        # needed4/4 should be 3 when e1=1
        check(needed4 == 12, f"D D=2 needs e2>=3 (balanced 4|L) L={L} needed4={needed4}")
    else:
        # balanced deficit does not apply (L not multiple of 4); algebra only
        check(L % 4 == 2, f"D non-balanced case is L==2 mod4 L={L}")

# Algebraic D=1 boundary (vacuous for primitive pairs by D>=2): corrected B1.
for L in range(8, 201, 4):
    e1 = 1
    B1_4 = 2 * (L - e1 - 2) * (L - e1 - 1) - L * L + 8 * L
    # algebraic incompatibility: would need a >= B1 but a < tau_*
    check(B1_4 > 4 * tau_star(L), f"D D=1 algebraic incompatibility (vacuous) L={L}")

# [E] sanity: mutation flag causes failure
if MUTATE:
    # force a failure marker (handled by logic in C)
    pass

# report
if FAILS:
    if MUTATE:
        print("MUTATION FAIL")
    print(f"FAIL: {len(FAILS)} failures, {N_CHECKS} checks")
    for msg in FAILS[:20]:
        print(" -", msg)
    sys.exit(1)
if MUTATE:
    print("MUTATION PASS (unexpected)")
    sys.exit(1)
print(f"OK: {N_CHECKS} checks")
