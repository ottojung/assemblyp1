#!/usr/bin/env python3
"""Finite checks for bl-logclose-orbit-506.md (standard library only)."""
from math import ceil, gcd, log
import itertools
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


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / LN1F)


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


def is_primitive(w):
    L = len(w)
    for s in range(1, L):
        if w == rot(w, s):
            return False
    return True


def check_pair(g, S, tag):
    L = len(S)
    if not (is_primitive(g) and is_primitive(S)):
        return
    if canon(g) == canon(S):
        return
    e = profile(g, S)
    b = beta_of_profile(e)
    check(sum(e) == L * L - dot_comp(S, g), "sum identity " + tag)

    es_sorted = sorted(e)
    rho1 = min(range(L), key=lambda r: (e[r], r))
    rho2 = min((r for r in range(L) if r != rho1), key=lambda r: (e[r], r))
    delta = (rho2 - rho1) % L
    check(delta != 0, "delta nonzero " + tag)
    D_delta = mm(g, rot(g, delta))
    check(D_delta <= es_sorted[0] + es_sorted[1], "D_delta triangle " + tag)

    if b > 0.40:
        check(D_delta < tau_star(L), "D_delta tau " + tag)
        thr = 3 if MUTATE else 2
        check(D_delta >= thr, "D_delta positive " + tag)
        g0 = gcd(L, delta)
        m = L // g0
        check(m * delta % L == 0, "orbit closes " + tag)
        lip_bound = (D_delta - 1) if MUTATE else D_delta
        for k in range(1, m):
            prev = (rho1 + (k - 1) * delta) % L
            curr = (rho1 + k * delta) % L
            check(abs(e[curr] - e[prev]) <= lip_bound, "Lipschitz " + tag + " k=" + str(k))
            check(e[curr] <= es_sorted[0] + k * D_delta, "value upper " + tag + " k=" + str(k))
            Dk = mm(g, rot(g, (k * delta) % L))
            check(Dk <= k * D_delta, "subadditivity " + tag + " k=" + str(k))
            if k * D_delta < tau_star(L):
                check(Dk < tau_star(L), "subadd tau " + tag + " k=" + str(k))
        eS = profile(S, g)
        bS = beta_of_profile(eS)
        check(abs(bS - b) < 1e-9, "beta sym " + tag)
        check(sorted(eS) == sorted(e), "profile multiset sym " + tag)
        esS = sorted(eS)
        rho1s = min(range(L), key=lambda r: (eS[r], r))
        rho2s = min((r for r in range(L) if r != rho1s), key=lambda r: (eS[r], r))
        deltaS = (rho2s - rho1s) % L
        check(deltaS != 0, "deltaS nonzero " + tag)
        DS_delta = mm(S, rot(S, deltaS))
        check(DS_delta <= esS[0] + esS[1], "DS triangle " + tag)
        check(DS_delta < tau_star(L), "DS tau " + tag)
        thrS = 3 if MUTATE else 2
        check(DS_delta >= thrS, "DS positive " + tag)
        g0s = gcd(L, deltaS)
        mS = L // g0s
        check(mS * deltaS % L == 0, "S orbit closes " + tag)
        lipS = (DS_delta - 1) if MUTATE else DS_delta
        for k in range(1, mS):
            prev = (rho1s + (k - 1) * deltaS) % L
            curr = (rho1s + k * deltaS) % L
            check(abs(eS[curr] - eS[prev]) <= lipS, "S Lipschitz " + tag + " k=" + str(k))
            check(eS[curr] <= esS[0] + k * DS_delta, "S value upper " + tag + " k=" + str(k))
            DkS = mm(S, rot(S, (k * deltaS) % L))
            check(DkS <= k * DS_delta, "S subadditivity " + tag + " k=" + str(k))
            if k * DS_delta < tau_star(L):
                check(DkS < tau_star(L), "S subadd tau " + tag + " k=" + str(k))


for L in range(2, 6):
    words = [''.join(p) for p in itertools.product(ALPH, repeat=L)]
    for S in words:
        if not is_primitive(S):
            continue
        for g in words:
            if not is_primitive(g):
                continue
            if canon(g) == canon(S):
                continue
            check_pair(g, S, "L=" + str(L))

rng = random.Random(506 + 6)
words6 = [''.join(p) for p in itertools.product(ALPH, repeat=6)]
prim6 = [w for w in words6 if is_primitive(w)]
for _ in range(4000):
    S = rng.choice(prim6)
    g = rng.choice(prim6)
    if canon(g) == canon(S):
        continue
    check_pair(g, S, "L=6rand")

rng = random.Random(50699)
for L in [8, 12, 16, 24, 32, 48, 64]:
    for _ in range(120):
        S = ''.join(rng.choice(ALPH) for _ in range(L))
        if not is_primitive(S):
            continue
        d = rng.randint(1, max(1, min(L // 4, 6)))
        g = list(S)
        pos = rng.sample(range(L), d)
        for i in pos:
            choices = [c for c in ALPH if c != g[i]]
            g[i] = rng.choice(choices)
        g = ''.join(g)
        if not is_primitive(g):
            continue
        if canon(g) != canon(S):
            check_pair(g, S, "L=" + str(L) + "mut")
        shift = rng.randrange(L)
        g2 = rot(g, shift)
        if is_primitive(g2) and canon(g2) != canon(S):
            check_pair(g2, S, "L=" + str(L) + "mutshift")
    for _ in range(80):
        S = ''.join(rng.choice(ALPH) for _ in range(L))
        g = ''.join(rng.choice(ALPH) for _ in range(L))
        if not (is_primitive(S) and is_primitive(g)):
            continue
        if canon(g) == canon(S):
            continue
        check_pair(g, S, "L=" + str(L) + "rand")

for L in [2, 3, 5, 10, 100, 1000]:
    check(tau_star(L) >= 1, "tau positive L=" + str(L))

if FAILS:
    print("MUTATION FAIL" if MUTATE else "FAIL")
    for fmsg in FAILS[:20]:
        print(" -", fmsg)
    sys.exit(1)

if MUTATE:
    print("UNEXPECTED PASS")
    sys.exit(1)

print("OK: " + str(N_CHECKS) + " checks")
