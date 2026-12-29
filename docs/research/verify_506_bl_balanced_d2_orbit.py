#!/usr/bin/env python3
"""Finite checks for bl-balanced-d2-orbit-506.md (stdlib only).

[A] Constants and imported identities (ln(1/f), d_log/d2_log/tau_*, Q=L^2/4,
    profile sum 3L^2/4).
[B] Lemma 1: R_full(D,e1) closed form matches direct summation.
[C] Proposition 2: D=2 closed forms and B2(L,e1) formulas.
[D] Corollary 3: D=2 deficit is weaker than C-e2; small-orbit is weaker;
    D>=3 is no stronger than D=2 on tested balanced ranges.
[E] Actual balanced primitive pairs: D_g(delta) >= 2, deficit inequality holds,
    and D=2 cases satisfy Proposition 2.
[F] Mutation: --mutate breaks the D=2 e1=1 constant bound and fails.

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
        if len(FAILS) <= 20:
            print("FAIL:", msg, file=sys.stderr)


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


# helpers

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


def R_full_direct(D, e1, L):
    t = (L - 1 - e1) // D
    s = 0
    for k in range(2, t + 1):
        term = L - e1 - k * D
        if term > 0:
            s += term
    return s


def R_full_closed(D, e1, L):
    q = (L - 1 - e1) // D
    if q <= 1:
        return 0
    r = (L - 1 - e1) % D
    # (q-1)*(D*(q-2)/2 + (r+1)) may be half-integer in theory? D*(q-2) can be odd.
    # But R_full is integer. Use integer-safe form: (q-1)*(D*(q-2) + 2*(r+1)) / 2
    num = (q - 1) * (D * (q - 2) + 2 * (r + 1))
    assert num % 2 == 0
    return num // 2


def B2(L, e1):
    # deficit bound: a >= B2(L,e1)
    R = R_full_direct(2, e1, L)
    # B2 = R - L^2/4 + 2L; use integer arithmetic scaled by 4 for 4|L
    return R - (L * L // 4) + 2 * L


# [B] Lemma 1 closed form
for L in range(4, 81, 4):
    for e1 in range(0, min(L, 25)):
        for D in range(1, max(2, L)):
            direct = R_full_direct(D, e1, L)
            closed = R_full_closed(D, e1, L)
            check(direct == closed, f"B closed form L={L} e1={e1} D={D} direct={direct} closed={closed}")


# [C] Proposition 2 D=2 formulas
for L in range(4, 401, 4):
    for e1 in range(0, min(L, 60)):
        q = (L - 1 - e1) // 2
        r = (L - 1 - e1) % 2
        R = R_full_direct(2, e1, L)
        if q <= 1:
            check(R == 0, f"C D=2 q<=1 L={L} e1={e1}")
            continue
        if r == 0:
            # L-e1 odd
            check((L - e1) % 2 == 1, f"C parity odd L={L} e1={e1}")
            check(R == (q - 1) * (q - 1), f"C D=2 odd form L={L} e1={e1} R={R} q={q}")
            check(R == (L - e1 - 3) * (L - e1 - 3) // 4, f"C D=2 odd L-form L={L} e1={e1}")
            b2 = B2(L, e1)
            # B2 = (1-e1)*L/2 + (e1+3)^2/4
            # integer arithmetic: 4*B2 = 2*(1-e1)*L + (e1+3)^2
            check(4 * b2 == 2 * (1 - e1) * L + (e1 + 3) * (e1 + 3), f"C B2 odd L={L} e1={e1} b2={b2}")
        else:
            # L-e1 even
            check((L - e1) % 2 == 0, f"C parity even L={L} e1={e1}")
            check(R == q * (q - 1), f"C D=2 even form L={L} e1={e1} R={R} q={q}")
            check(R == (L - e1 - 2) * (L - e1 - 4) // 4, f"C D=2 even L-form L={L} e1={e1}")
            b2 = B2(L, e1)
            # B2 = (1-e1)*L/2 + (e1+2)(e1+4)/4
            check(4 * b2 == 2 * (1 - e1) * L + (e1 + 2) * (e1 + 4), f"C B2 even L={L} e1={e1} b2={b2}")

# specific small-e1 values
for L in range(8, 401, 4):
    b2_1 = B2(L, 1)
    if MUTATE:
        b2_1_check = b2_1 + 100  # wrong: would force strong condition
    else:
        b2_1_check = b2_1
    check(b2_1_check == 4, f"C B2(L,1)==4 L={L} got={b2_1_check}")
    # e1=2
    b2_2 = B2(L, 2)
    check(2 * b2_2 == 12 - L, f"C B2(L,2)==6-L/2 L={L} b2={b2_2}")
    # e1=3
    b2_3 = B2(L, 3)
    check(b2_3 == 9 - L, f"C B2(L,3)==9-L L={L} b2={b2_3}")

# D=2 e1=1 means e2>=3
check(B2(8, 1) - 1 == 3, "C e1=1 => e2>=3")

# [D] Corollary 3: obstruction / weakness
# D=2 is weaker than C-e2 at e1=1 for relevant L
for L in range(8, 401, 4):
    # D=2 gives e2 >= B2(L,1)-e1 = 3
    d2_bound = 3  # from B2(L,1)=4, a=e1+e2>=4 => e2>=3
    c_e2_threshold = d2_log(L)
    # C-e2 needs e2 >= ceil(d2_log(L)) (integer)
    check(d2_bound < ceil(c_e2_threshold) + 0.0, f"D D=2 weaker than C-e2 L={L} d2={d2_bound} ceil(d2_log)={ceil(c_e2_threshold)}")
    # strictly weaker in the meaningful sense: C-e2 threshold is >=4 for L>=8
    check(ceil(c_e2_threshold) >= 4, f"D C-e2 threshold >=4 L={L}")

# for e1>=2 the D=2 condition is vacuous for L>=8
for L in range(8, 401, 4):
    for e1 in range(2, min(L // 2, 30)):
        b2 = B2(L, e1)
        # condition is e2 >= b2-e1; show this is <= e1 or <= 2 (vacuous given e2>=e1)
        # Proposition 2(3) gives b2-e1 <= 4-L/2 <= 0 for e1>=2,L>=8
        check(b2 - e1 <= 0, f"D D=2 vacuous for e1>=2 L={L} e1={e1} b2-e1={b2-e1}")

# small-orbit is weaker: R_ub <= R_full
for L in range(8, 61, 4):
    for e1 in range(1, min(L, 12)):
        D = 2
        t = (L - 1 - e1) // D
        Rfull = R_full_direct(D, e1, L)
        # simulate possible orbit sizes m dividing L
        for m in range(2, L + 1):
            if L % m != 0:
                # m must divide? m = L/gcd(L,delta) always divides L
                pass
            # anyway check the formula for any m
            limit = min(m - 1, t)
            Rub = 0
            for k in range(2, limit + 1):
                term = L - e1 - k * D
                if term > 0:
                    Rub += term
            check(Rub <= Rfull, f"D small-orbit weaker L={L} e1={e1} m={m} Rub={Rub} Rfull={Rfull}")

# D>=3 no stronger than D=2 on tested balanced ranges (checked monotonicity)
for L in range(8, 121, 4):
    for e1 in range(1, min(L // 2, 20)):
        R2 = R_full_direct(2, e1, L)
        # only consider D values compatible with non-SEP* range a < tau_*(L)
        # and D <= a <= tau_*-1
        Dmax = min(L - 1, tau_star(L))
        for D in range(3, Dmax + 1):
            RD = R_full_direct(D, e1, L)
            check(RD <= R2, f"D D>=3 no stronger L={L} e1={e1} D={D} RD={RD} R2={R2}")


# [E] Actual balanced primitive pairs sanity
random.seed(5062821)

def all_balanced_words(L):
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


def check_pair(g, S, tag):
    L = len(S)
    if not (is_primitive(g) and is_primitive(S)):
        return
    if canon(g) == canon(S):
        return
    e = profile(g, S)
    Q = sum(comp(S)[i] * comp(g)[i] for i in range(4))
    check(sum(e) == L * L - Q, f"E sum identity {tag}")
    if is_balanced_comp(S) and is_balanced_comp(g):
        check(Q == L * L // 4, f"E Q=L^2/4 {tag}")
        check(sum(e) == 3 * L * L // 4, f"E sum=3L^2/4 {tag}")
    idx = sorted(range(L), key=lambda r: (e[r], r))
    r1, r2 = idx[0], idx[1]
    e1v, e2v = e[r1], e[r2]
    a = e1v + e2v
    delta = (r2 - r1) % L
    D = mm(g, rot(g, delta))
    # primitivity => D>=2
    check(D >= 2, f"E D>=2 primitive {tag} D={D}")
    check(D <= a, f"E D<=a {tag}")
    m = L // gcd(L, delta)
    check(m >= 2, f"E m>=2 {tag}")
    # Lipschitz
    for k in range(m):
        r = (r1 + k * delta) % L
        check(e[r] <= e1v + k * D, f"E Lipschitz k={k} {tag}")
    # deficit
    t = (L - 1 - e1v) // D
    limit = min(m - 1, t)
    R_ub = sum(max(0, L - e1v - k * D) for k in range(2, limit + 1))
    Q_here = L * L // 4 if (is_balanced_comp(S) and is_balanced_comp(g)) else Q
    check(R_ub <= Q_here + a - 2 * L, f"E deficit {tag} Rub={R_ub} a={a} D={D} m={m}")
    # full-orbit consistency
    Rfull = R_full_direct(D, e1v, L)
    closed = R_full_closed(D, e1v, L)
    check(Rfull == closed, f"E closed==direct {tag}")
    if m >= t + 1:
        check(R_ub == Rfull, f"E full orbit Rub==Rfull {tag}")
    # D=2 specific
    if D == 2:
        q = (L - 1 - e1v) // 2
        r = (L - 1 - e1v) % 2
        if q >= 2:
            if r == 0:
                check(Rfull == (q - 1) * (q - 1), f"E D=2 odd {tag}")
            else:
                check(Rfull == q * (q - 1), f"E D=2 even {tag}")
        b2 = B2(L, e1v)
        check(a >= b2, f"E D=2 deficit condition {tag} a={a} b2={b2}")


# L=4 exhaustive balanced
words4 = all_balanced_words(4)
check(len(words4) == 24, "E L=4 balanced count")
for S in words4:
    for g in words4:
        check_pair(g, S, f"L=4 {g}/{S}")

# L=8 exhaustive balanced
words8 = all_balanced_words(8)
check(len(words8) == 2520, "E L=8 balanced count")
# exhaustive is feasible (2520^2 is big but maybe borderline in python) - sample instead
# but do exhaustive over canonical representatives paired with all? keep it cheap.
# sample deterministic pairs
rng = random.Random(5062822)
for _ in range(4000):
    g = rng.choice(words8)
    S = rng.choice(words8)
    check_pair(g, S, "L=8 sample")
# also exhaustive over a small deterministic subset
canon8 = []
seen = set()
for w in words8:
    c = canon(w)
    if c not in seen:
        seen.add(c)
        canon8.append(c)
# check all canon8 as S against sampled g
for S in canon8[:60]:
    for g in rng.sample(words8, min(60, len(words8))):
        check_pair(g, S, "L=8 canon-sample")

# L=12 sampled
# build balanced words by sampling permutations (cheap)
def sample_balanced_word(L, rng):
    q = L // 4
    letters = list(ALPH) * q
    rng.shuffle(letters)
    return ''.join(letters)

rng2 = random.Random(5062823)
for _ in range(2000):
    g = sample_balanced_word(12, rng2)
    S = sample_balanced_word(12, rng2)
    check_pair(g, S, "L=12 sample")

# L=16 sampled
rng3 = random.Random(5062824)
for _ in range(1000):
    g = sample_balanced_word(16, rng3)
    S = sample_balanced_word(16, rng3)
    check_pair(g, S, "L=16 sample")

# L=20 sampled
rng4 = random.Random(5062825)
for _ in range(600):
    g = sample_balanced_word(20, rng4)
    S = sample_balanced_word(20, rng4)
    check_pair(g, S, "L=20 sample")

# also include a known D=2-like real case sanity: construct near-periodic word
# g has period-2 tendency but primitive? easy to just rely on random sampling.

# Report
if FAILS:
    print(f"FAIL {len(FAILS)}/{N_CHECKS}", file=sys.stderr)
    for msg in FAILS[:20]:
        print(" -", msg, file=sys.stderr)
    if MUTATE:
        print("MUTATION FAIL", file=sys.stderr)
    sys.exit(1)

if MUTATE:
    # mutation should have caused a failure
    print("MUTATION UNDETECTED", file=sys.stderr)
    sys.exit(1)

print(f"OK ({N_CHECKS} checks)")
