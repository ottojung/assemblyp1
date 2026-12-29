#!/usr/bin/env python3
"""Finite checks for bl-logclose-orbitnext2-506.md (standard library only)."""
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


def d_log(L):
    return log(L / 0.40) / LN1F


def d2_log(L):
    return log((L - 1) / 0.115) / LN1F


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
    Q = dot_comp(S, g)
    a_val = es_sorted[0] + es_sorted[1]
    tau = tau_star(L)
    e1 = es_sorted[0]
    e2s = es_sorted[1]

    g0 = gcd(L, delta)
    m = L // g0

    check(m * delta % L == 0, "orbit closes " + tag)

    if b <= 0.40:
        return

    check(D_delta < tau, "D_delta tau " + tag)
    thr = 2 if MUTATE else 1
    check(D_delta >= thr, "D_delta positive " + tag)

    # imported universal floor (orbitnext Lemma 1): Q >= 2L - tau + 1
    check(Q >= 2 * L - tau + 1, "universal Q floor " + tag)

    # orbitnext R_ub
    R_ub = 0
    for k in range(2, m):
        term = L - (e1 + k * D_delta)
        if term > 0:
            R_ub += term
    check(Q + a_val >= 2 * L + R_ub + (1 if MUTATE else 0) - (1 if MUTATE else 0),
          "R_ub reg " + tag)
    # actual orbitnext bound
    check(Q + a_val >= 2 * L + R_ub, "orbitnext R_ub bound " + tag)

    # m=2 threshold
    u2 = e1 + 2 * D_delta
    if u2 < L:
        threshold = 3 * L - 4 * tau + 4
        if Q < threshold:
            check(m == 2, "m=2 threshold " + tag)

    # close-point count
    n_close = min(m, (tau - e1) // D_delta + 1) if D_delta > 0 and tau >= e1 else 0
    check(n_close >= 1, "at least one close orbit point " + tag)

    # ---- NEW (orbitnext2) ----

    # Lemma N1: Q >= R_fullorbit
    R_fullorbit = sum(max(0, L - (e1 + k * D_delta)) for k in range(m))
    rhs_N1 = R_fullorbit + (1 if MUTATE else 0)
    check(Q >= rhs_N1, "N1 Q>=R_fullorbit " + tag)

    # orbitnext R_ub value (recompute) already R_ub
    combined_lower = max(2 * L - a_val + R_ub, R_fullorbit)
    rhs_N2 = combined_lower + (1 if MUTATE else 0)
    check(Q >= rhs_N2, "N2 combined lower " + tag)

    # Lemma N3: Q <= L^2 - m*e1
    check(Q <= L * L - m * e1, "N3 upper Q<=L^2-m e1 " + tag)
    # combined necessary: R_fullorbit <= L^2 - m*e1
    rhs_N3 = L * L - m * e1 + (0 if not MUTATE else -1)
    # check R_fullorbit <= L^2 - m e1 (mutate makes RHS smaller by 1 to break)
    check(R_fullorbit <= rhs_N3, "N3 combined R_fullorbit<=L^2-m e1 " + tag)

    # Lemma N4: flat minimum count
    if e2s > e1 and D_delta > 0:
        K = (e2s - 1 - e1) // D_delta
        guar_flat = min(m, K + 1)
    else:
        guar_flat = 1
    # mutate tightens guarantee by +1
    if MUTATE:
        guar_flat = guar_flat + 1
    cnt_flat = sum(1 for k in range(m) if e[(rho1 + k * delta) % L] == e1)
    check(cnt_flat >= guar_flat, "N4 flat minimum count " + tag)

    # Lemma N5: lower <= upper sanity
    check(combined_lower <= L * L - m * e1, "N5 lower<=upper " + tag)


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

rng = random.Random(506 + 99)
words6 = [''.join(p) for p in itertools.product(ALPH, repeat=6)]
prim6 = [w for w in words6 if is_primitive(w)]
for _ in range(5000):
    S = rng.choice(prim6)
    g = rng.choice(prim6)
    if canon(g) == canon(S):
        continue
    check_pair(g, S, "L=6rand")

rng = random.Random(506999)
for L in [8, 12, 16, 24, 32]:
    for _ in range(200):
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
    for _ in range(120):
        S = ''.join(rng.choice(ALPH) for _ in range(L))
        g = ''.join(rng.choice(ALPH) for _ in range(L))
        if not (is_primitive(S) and is_primitive(g)):
            continue
        if canon(g) == canon(S):
            continue
        check_pair(g, S, "L=" + str(L) + "rand")

for L in [2, 3, 5, 10, 100, 1000]:
    check(tau_star(L) >= 1, "tau positive L=" + str(L))
    check(d_log(L) + d2_log(L) <= tau_star(L) + 1e-9, "d_log+d2_log<=tau L=" + str(L))

if FAILS:
    print("MUTATION FAIL" if MUTATE else "FAIL")
    for fmsg in FAILS[:20]:
        print(" -", fmsg)
    sys.exit(1)

if MUTATE:
    print("UNEXPECTED PASS")
    sys.exit(1)

print("OK: " + str(N_CHECKS) + " checks")
