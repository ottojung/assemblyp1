#!/usr/bin/env python3
"""Finite checks for bl-balanced-residual-506.md (standard library only).

[A] Arithmetic: constants, d_log/d2_log/tau_* formulas, balanced Q identities,
    Lemma-3 small-Q trigger false for relevant L, direct-contrapositive algebra.
[B] Finite balanced-pair sanity: sampled/exhaustive small-L balanced
    equal-composition pairs satisfy C-e2 or C-beta (no non-SEP* witness found);
    profile sum is 3L^2/4.
[C] Certificate-logic: C-e2 implies C-beta on sampled profiles; mutation caught.
[D] Imported identity regression: sum e_rho = L^2 - Q and Q=L^2/4 for balanced.

Prints OK on success. --mutate flips one boundary and expects failure.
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

# [A] constants
check(LN1F >= 1.255, "A ln(1/f) >= 1.255")
check(LN1F <= 1.256, "A ln(1/f) upper")
check(abs(F - 0.284999) < 0.001, "A f value")
# direct contrapositive algebra: f + (L-1)*f^{d2_log(L)} < f + 0.115 < 0.40
check(F + 0.115 < 0.40, "A f+0.115 < 0.40")
check(F < 0.285, "A f < 0.285")


def d_log(L):
    return log(L / 0.40) / LN1F


def d2_log(L):
    return log((L - 1) / 0.115) / LN1F


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / 1.255)


# formula sanity
for L in [2, 4, 8, 12, 100, 10**6]:
    check(d_log(L) > 0, f"A d_log positive L={L}")
    check(d2_log(L) > 0, f"A d2_log positive L={L}")
    check(tau_star(L) >= 1, f"A tau_star positive L={L}")
    # identity: (L-1)*f^{d2_log(L)} = 0.115
    val = (L - 1) * (F ** d2_log(L))
    check(abs(val - 0.115) < 1e-9, f"A d2_log identity L={L}")
    # identity: L*f^{d_log(L)} = 0.40
    val2 = L * (F ** d_log(L))
    check(abs(val2 - 0.40) < 1e-9, f"A d_log identity L={L}")
    # d_log + d2_log <= tau_*
    check(d_log(L) + d2_log(L) <= tau_star(L) + 1e-9, f"A sum <= tau_* L={L}")

# Balanced-Q / Lemma-3 trigger
for L in range(4, 401, 4):
    Q = L * L // 4
    check(4 * Q == L * L, f"A Q=L^2/4 integer L={L}")
    # universal floor Q >= 2L - tau_*(L) + 1
    check(Q >= 2 * L - tau_star(L) + 1, f"A universal floor L={L}")
    # Lemma-3 small-Q trigger is FALSE for relevant balanced L>=8
    trigger = Q < 3 * L - 4 * tau_star(L) + 4
    if L >= 8:
        check(not trigger, f"A Lemma-3 trigger false for balanced L={L}")
    # R_full upper bound form: R_full <= Q + a - 2L is the balanced specialization
    # sanity: Q + tau_*(L) - 2L is positive for large L
    if L >= 12:
        check(Q + tau_star(L) - 2 * L > 0, f"A balanced slack positive L={L}")

# explicit small values
check(not (16 < 24 - 4 * tau_star(8) + 4), "A L=8 trigger false")
check(not (36 < 36 - 4 * tau_star(12) + 4), "A L=12 trigger false")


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


def beta_of_profile(e):
    return sum(F ** x for x in e)


def comp(w):
    d = {a: 0 for a in ALPH}
    for c in w:
        d[c] += 1
    return d


def dot_comp(S, g):
    cs, cg = comp(S), comp(g)
    return sum(cs[a] * cg[a] for a in ALPH)


def is_balanced(w):
    L = len(w)
    if L % 4 != 0:
        return False
    c = comp(w)
    return all(c[a] == L // 4 for a in ALPH)


def is_primitive(w):
    L = len(w)
    return all(rot(w, s) != w for s in range(1, L))


def random_balanced(L, rng):
    assert L % 4 == 0
    base = list("ACGT" * (L // 4))
    rng.shuffle(base)
    return "".join(base)


def all_balanced(L):
    # exhaustive for very small L only
    assert L % 4 == 0
    k = L // 4
    res = []
    # recursive placement
    counts = {a: k for a in ALPH}

    def rec(cur, counts):
        if len(cur) == L:
            res.append("".join(cur))
            return
        for a in ALPH:
            if counts[a] > 0:
                counts[a] -= 1
                cur.append(a)
                rec(cur, counts)
                cur.pop()
                counts[a] += 1

    rec([], counts)
    return res


# [B] finite balanced-pair sanity
rng = random.Random(5062801)


def check_balanced_pair(S, g, tag):
    L = len(S)
    check(is_balanced(S), f"B S balanced {tag}")
    check(is_balanced(g), f"B g balanced {tag}")
    e = profile(g, S)
    # [D] identity
    Q = dot_comp(S, g)
    check(Q == L * L // 4, f"D Q=L^2/4 {tag}")
    check(sum(e) == L * L - Q, f"D sum identity {tag}")
    check(sum(e) == 3 * L * L // 4, f"B sum 3L^2/4 {tag}")

    es = sorted(e)
    b = beta_of_profile(e)
    d2 = d2_log(L)
    d2_bound = (d2 - 1.0) if MUTATE else d2
    is_rot = any(rot(g, r) == S for r in range(L))
    # certificate logic / direct contrapositive (non-rotation pairs only: e1>=1)
    if (not is_rot) and es[1] >= d2_bound - 1e-9:
        # C-e2 => C-beta: beta <= f^{e1} + (L-1)*f^{e2} <= f + 0.115 < 0.40
        upper = (F ** es[0]) + (L - 1) * (F ** es[1])
        check(b <= upper + 1e-9, f"C upper bound {tag}")
        check(upper < 0.401 + 1e-9, f"B/C contrapositive {tag}")
    # For balanced non-rotation pairs we expect no non-SEP* witness in checked range.
    if not is_rot:
        if b > 0.40 + 1e-9:
            # A non-SEP* balanced witness would be important: check Lemma-S conditions.
            check(es[0] < d_log(L) + 1e-9, f"B witness e1<d_log {tag}")
            check(es[1] < d2_log(L) + 1e-9, f"B witness e2<d2_log {tag}")
            rho1 = min(range(L), key=lambda r: e[r])
            rho2 = min([r for r in range(L) if r != rho1], key=lambda r: e[r])
            Dg = mm(rot(g, rho2 - rho1), g)
            check(Dg <= es[0] + es[1] + 1e-9, f"B witness Dg triangle {tag}")
            check(Dg < tau_star(L) + 1e-9, f"B witness Dg < tau_* {tag}")
            # A real witness is a finding (certificate false at that L), not a verifier bug,
            # but it must not pass as OK.
            msg = f"B FOUND non-SEP* balanced witness {tag} e={es[:4]}... beta={b:.6f}"
            print(f"WITNESS: {msg}")
            FAILS.append(msg)


# exhaustive small L=4
L = 4
words4 = all_balanced(L)
check(len(words4) == 24, "B L=4 balanced count")
for S in words4:
    for g in words4:
        check_balanced_pair(S, g, f"L4")

# L=8 exhaustive words but sampled pairs (full pair set is 2520^2 too big)
L = 8
words8 = all_balanced(L)
check(len(words8) == 2520, "B L=8 balanced count")
# check all against a fixed set of representatives
reps8 = [words8[i] for i in range(0, len(words8), 63)]  # 40 reps
for S in reps8:
    for g in words8:
        check_balanced_pair(S, g, f"L8")
# plus random pairs
for _ in range(5000):
    S = random_balanced(8, rng)
    g = random_balanced(8, rng)
    check_balanced_pair(S, g, "L8rand")

# L=12 sampled
for _ in range(4000):
    S = random_balanced(12, rng)
    g = random_balanced(12, rng)
    check_balanced_pair(S, g, "L12rand")

# L=20 sampled
for _ in range(2000):
    S = random_balanced(20, rng)
    g = random_balanced(20, rng)
    check_balanced_pair(S, g, "L20rand")

# [C] certificate logic on sampled profiles
# C-e2 => C-beta: for random profiles, if e_(2) >= d2_log(L) then beta <= 0.40
for L in [8, 12, 20, 40, 100]:
    for _ in range(200):
        # generate a synthetic sorted profile-like vector with controlled e2
        e1 = rng.randint(0, max(0, int(d_log(L)) + 2))
        e2 = rng.randint(e1, max(e1, int(d2_log(L)) + 3))
        rest = [rng.randint(e2, L) for _ in range(L - 2)]
        e = sorted([e1, e2] + rest)
        b = beta_of_profile(e)
        d2b = d2_log(L) - (1.0 if MUTATE else 0.0)
        if e[1] >= d2b - 1e-9:
            # then e1 can be anything >=0, but e2 >= d2_log => (L-1)*f^e2 <= 0.115
            # and f^e1 <= f^0 = 1 but also <= f (if e1>=1) or 1 if e1==0
            # the safe bound is f^e1 + (L-1)*f^e2 <= 1 + 0.115? No, e1 could be 0.
            # But for real non-rotation pairs e1>=1. For the implication stated:
            # beta <= f^{e1} + (L-1) f^{e2} (worst case rest = e2 gives larger? no)
            # actually beta = f^{e1} + f^{e2} + sum_{i>=3} f^{e_i} <= f^{e1} + (L-1) f^{e2}.
            upper = (F ** e[0]) + (L - 1) * (F ** e[1])
            check(b <= upper + 1e-9, f"C upper bound L={L}")
            # and the certificate form: if e1>=1 and e2>=d2_log
            if e[0] >= 1:
                check(upper < 0.401 + 1e-9, f"C C-e2 implies beta<=0.40 L={L}")
        # always true: count bound
        for D in [0, 1, 2, 5, min(10, L)]:
            mD = sum(1 for x in e if x <= D)
            check(mD <= b / (F ** D) + 1e-9, f"C count upper L={L} D={D}")

# [D] identity regression on random (possibly non-balanced) pairs too
for L in [5, 7, 8, 13, 20]:
    for _ in range(200):
        S = "".join(rng.choice(ALPH) for _ in range(L))
        g = "".join(rng.choice(ALPH) for _ in range(L))
        e = profile(g, S)
        check(sum(e) == L * L - dot_comp(S, g), f"D sum identity L={L}")

if FAILS:
    # Distinguish mutation-expected failures? No: in normal mode any fail is bad.
    # But a "FOUND non-SEP* balanced witness" would be printed; we treat as failure
    # only if it indicates a broken assumption? We added it as FAILS entry.
    # However finding a real witness would be surprising; better not crash the run
    # in a confusing way. For this note's sanity check we expect none.
    # If it happens, it's a real finding - report clearly.
    real = [x for x in FAILS if not x.startswith("B FOUND")]
    found = [x for x in FAILS if x.startswith("B FOUND")]
    if found:
        print(f"FOUND-WITNESS: {found[0]}")
        print(f"NOTE: balanced non-SEP* witness found in small-L sanity check; certificate is false at that L")
        # Still exit 0? That would be misleading. But also not a verifier bug.
        # Better exit 1 with clear message.
        sys.exit(1)
    for msg in real:
        print(f"FAIL: {msg}")
    if MUTATE:
        print("MUTATION FAIL")
        sys.exit(1)
    sys.exit(1)

if MUTATE:
    # mutation should have caused a failure
    print("MUTATION MISS")
    sys.exit(2)

print(f"OK: {N_CHECKS} checks")
sys.exit(0)
