#!/usr/bin/env python3
"""Finite checks for bl-logclose-profile-506.md (standard library only).

[A] Profile-sum identity sum_rho e_rho = L^2 - sum_a n_a(S)n_a(g).
[B] On non-SEP* witnesses (beta>0.40): e_(1)<d_log(L), e_(2)<d2_log(L),
    near-period bounds D_g(s_g), D_S(s_S) <= e_(1)+e_(2) < tau_*(L).
[C] Count bounds m(D) <= beta/f^D and beta <= m(D)+(L-m(D))*f^{D+1}, and
    the derived lower bound on m(D) when beta>0.40.
[D] Polarization mean-of-rest bound (5).
[E] Direct contrapositive sanity (Lemma S/(3)): if e_(2) >= d2_log(L) then
    beta <= 0.40, checked on all sampled pairs/profiles; plus the algebraic
    threshold identity f^{d2_log(L)} = 0.115/(L-1).

Prints OK on success. --mutate flips one boundary and expects failure.
"""
from math import ceil, log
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


ALPH = "ACGT"
F = (57 ** 0.5 + 1) / 30.0
LN1F = log(1.0 / F)
check(LN1F >= 1.255, "const ln(1/f)")

d_log = lambda L: log(L / 0.40) / LN1F
d2_log = lambda L: log((L - 1) / 0.115) / LN1F
tau_star = lambda L: ceil((log(2.5 * L) + log(8.7 * L)) / LN1F)


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    # e_rho = mm(rot_rho g, S)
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


def min_self_dist(w):
    L = len(w)
    return min(mm(w, rot(w, s)) for s in range(1, L))


def check_pair(g, S, tag):
    L = len(S)
    e = profile(g, S)
    b = beta_of_profile(e)
    # [A]
    check(sum(e) == L * L - dot_comp(S, g), f"A sum identity {tag}")
    # [C] count bounds for all D
    for D in range(0, L + 1):
        mD = sum(1 for x in e if x <= D)
        check(mD <= b / (F ** D) + 1e-9, f"C upper m(D) {tag} D={D}")
        check(b <= mD + (L - mD) * (F ** (D + 1)) + 1e-9, f"C lower beta {tag} D={D}")
        if 1 - F ** (D + 1) > 1e-12:
            lb = (b - L * (F ** (D + 1))) / (1 - F ** (D + 1))
            check(mD >= lb - 1e-9, f"C lower m(D) {tag} D={D}")

    es = sorted(e)
    d2_bound = (d2_log(L) - 1.0) if MUTATE else d2_log(L)
    # [E] direct contrapositive (Lemma S/(3)): e_(2) >= d2_log(L) => beta <= 0.40
    if es[1] >= d2_bound - 1e-9:
        check(b <= 0.40 + 1e-9, f"E contrapositive beta<=0.40 {tag}")

    if b > 0.40:
        check(es[0] < d_log(L) + 1e-9, f"B e1 {tag}")
        check(es[1] < d2_bound + 1e-9, f"B e2 {tag}")
        # near periods
        rho1 = min(range(L), key=lambda r: e[r])
        rho2 = min([r for r in range(L) if r != rho1], key=lambda r: e[r])
        Dg = mm(rot(g, rho2 - rho1), g)
        check(Dg <= es[0] + es[1] + 1e-9, f"B Dg triangle {tag}")
        check(Dg < tau_star(L) + 1e-9, f"B Dg tau {tag}")
        # symmetric for S
        eS = profile(S, g)
        bS = beta_of_profile(eS)
        check(abs(bS - b) < 1e-9, f"B beta symmetric {tag}")
        esS = sorted(eS)
        check(esS[1] < d2_bound + 1e-9, f"B e2 symmetric {tag}")
        rho1s = min(range(L), key=lambda r: eS[r])
        rho2s = min([r for r in range(L) if r != rho1s], key=lambda r: eS[r])
        DS = mm(rot(S, rho2s - rho1s), S)
        check(DS <= esS[0] + esS[1] + 1e-9, f"B DS triangle {tag}")
        check(DS < tau_star(L) + 1e-9, f"B DS tau {tag}")
        # [D]
        if L > 2:
            rest = sum(es[2:])
            rhs = L * L - dot_comp(S, g) - es[0] - es[1]
            check(abs(rest - rhs) < 1e-9, f"D rest sum {tag}")
            avg = rest / (L - 2)
            avg_lb = (L * L - dot_comp(S, g) - d_log(L) - d2_log(L)) / (L - 2)
            check(avg >= avg_lb - 1e-9, f"D avg lb {tag}")
        # [C] lower bound from beta>0.40
        for D in range(0, L + 1):
            mD = sum(1 for x in e if x <= D)
            if 1 - F ** (D + 1) > 1e-12:
                lb40 = (0.40 - L * (F ** (D + 1))) / (1 - F ** (D + 1))
                check(mD >= lb40 - 1e-9, f"C lb40 {tag} D={D}")


# Exhaustive small L
for L in range(2, 7):
    words = [''.join(p) for p in __import__('itertools').product(ALPH, repeat=L)]
    if L <= 4:
        for S in words:
            for g in words:
                if canon(g) == canon(S):
                    continue
                check_pair(g, S, f"L={L}")
    else:
        rng = random.Random(506 + L)
        # include some structured close pairs to ensure beta>0.40 witnesses
        for S in words[:200]:
            for d in range(1, min(4, L)):
                g = list(S)
                for i in range(d):
                    g[i] = next(c for c in ALPH if c != g[i])
                g = ''.join(g)
                if canon(g) != canon(S):
                    check_pair(g, S, f"L={L}close")
        for _ in range(3000):
            S = ''.join(rng.choice(ALPH) for _ in range(L))
            g = ''.join(rng.choice(ALPH) for _ in range(L))
            if canon(g) == canon(S):
                continue
            check_pair(g, S, f"L={L}rand")

# Seeded larger L: generate close mutants to find non-SEP* witnesses
rng = random.Random(50699)
for L in [8, 12, 16, 24, 32, 48, 64, 96, 128]:
    # random pairs
    for _ in range(200):
        S = ''.join(rng.choice(ALPH) for _ in range(L))
        g = ''.join(rng.choice(ALPH) for _ in range(L))
        if canon(g) == canon(S):
            continue
        check_pair(g, S, f"L={L}rand")
    # close mutants (likely non-SEP*)
    for _ in range(200):
        S = ''.join(rng.choice(ALPH) for _ in range(L))
        d = rng.randint(1, max(1, min(L // 3, 8)))
        g = list(S)
        pos = rng.sample(range(L), d)
        for i in pos:
            choices = [c for c in ALPH if c != g[i]]
            g[i] = rng.choice(choices)
        g = ''.join(g)
        # also try a shifted close mutant
        shift = rng.randrange(L)
        g2 = rot(g, shift)
        for w in (g, g2):
            if canon(w) == canon(S):
                continue
            check_pair(w, S, f"L={L}mut")


# [E] algebraic threshold identity supporting the direct contrapositive:
# f^{d2_log(L)} == 0.115/(L-1), hence f + (L-1)*f^{d2_log(L)} < 0.40.
# (The direct contrapositive e_(2) >= d2_log(L) => beta <= 0.40 is checked
# on every sampled pair/profile inside check_pair.)
check(F < 0.285, "E f < 0.285")
for L in list(range(3, 200)) + [500, 1000, 10000]:
    d2 = d2_log(L)
    val = F ** d2
    check(abs(val - 0.115 / (L - 1)) < 1e-9, f"E algebraic identity L={L}")
    # direct contrapositive algebraic endpoint (e_(1)>=1, e_(2)>=d2_log(L)):
    contrapositive_bound = F + (L - 1) * val
    check(contrapositive_bound < 0.40 + 1e-9, f"E contrapositive bound L={L}")
    # coarse bound-4 endpoint is weaker (kept as a regression check):
    D = int(d2)  # floor(d2_log(L))
    coarse = 1.0 + (L - 1) * (F ** (D + 1))
    check(F ** (D + 1) < 0.115 / (L - 1) + 1e-9, f"E coarse f^(D+1) L={L}")
    check(coarse < 1.116, f"E coarse bound L={L}")

if FAILS:
    print("MUTATION FAIL" if MUTATE else "FAIL")
    for fmsg in FAILS[:20]:
        print(" -", fmsg)
    sys.exit(1)

if MUTATE:
    print("UNEXPECTED PASS")
    sys.exit(1)

print(f"OK: {N_CHECKS} checks")
