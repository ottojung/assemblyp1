#!/usr/bin/env python3
"""Finite checks for gcd1-neartwin-marginal-obstruction-506.md (#506).

Checks the small exact obstruction for residual near-twin pairs with g0=1:
  - K acts as lambda on zero-sum letter vectors (lambda=14/15)
  - integer zero-sum composition difference => ||D1||_1 >= 2/lcm
  - noisy 1-marginal identity: qS1-qg1 = lambda*D1
  - Le Cam floor on 1-marginals: D_B(qS1,qg1) >= TV^2/2
  - data-processing floor on full read laws for small exact cases
  - near-twin composition obstruction algebra

Prints OK on success. --mutate asserts a wrong strengthening (L1 == 2/lcm for all
nonzero integer zero-sum differences) and expects failure.
"""
from fractions import Fraction as Fr
from itertools import product
from math import log, sqrt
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
IDX = {c: i for i, c in enumerate(ALPH)}
LAM = Fr(14, 15)
KAPPA = 3.163e-9


def K_row(a, b):
    # K = lambda*I + (1-lambda)*Pi, Pi uniform on 4 letters.
    # So K(y|x) = lambda + (1-lambda)/4 if equal else (1-lambda)/4.
    if a == b:
        return LAM + (Fr(1, 1) - LAM) / 4
    return (Fr(1, 1) - LAM) / 4


def apply_K(v):
    # v length-4 vector over rationals
    out = [Fr(0)] * 4
    for i in range(4):
        for j in range(4):
            out[i] += K_row(ALPH[i], ALPH[j]) * v[j]
    return out


def comp_counts(w):
    c = [0] * 4
    for ch in w:
        c[IDX[ch]] += 1
    return c


def comp_law(w):
    h = len(w)
    c = comp_counts(w)
    return [Fr(c[i], h) for i in range(4)]


def l1(v):
    return sum(abs(x) for x in v)


def tv(p, q):
    return Fr(1, 2) * sum(abs(p[i] - q[i]) for i in range(len(p)))


def dot(a, b):
    return sum(a[i] * b[i] for i in range(len(a)))


def bc(p, q):
    # Bhattacharyya coefficient for exact small rationals via float sqrt fallback ok
    # but keep exact-ish by float; p,q positive
    return sum(sqrt(float(p[i]) * float(q[i])) for i in range(len(p)))


def d_bhat(p, q):
    b = bc(p, q)
    # clamp for numeric safety
    b = min(1.0, max(1e-300, b))
    return -log(b)


# ---------- [A] algebraic identities ----------
check(LAM * LAM / 2 == Fr(98, 225), "A lambda^2/2")
check(abs(float(LAM) - 14 / 15) < 1e-15, "A lambda value")
# K action on zero-sum vectors
rng = random.Random(5062701)
for _ in range(200):
    v = [Fr(rng.randint(-5, 5), rng.randint(1, 7)) for _ in range(4)]
    s = sum(v)
    v[0] -= s
    check(sum(v) == 0, "A zero-sum setup")
    Kv = apply_K(v)
    for i in range(4):
        check(Kv[i] == LAM * v[i], "A K acts as lambda on zero-sum")
    # Pi*v = uniform * sum(v)=0
    u = sum(v) / 4
    check(u == 0, "A Pi zero-sum")
# identity for noisy 1-marginal
for _ in range(200):
    h = rng.randint(2, 30)
    hp = rng.randint(2, 30)
    # make words
    S = "".join(rng.choice(ALPH) for _ in range(h))
    g = "".join(rng.choice(ALPH) for _ in range(hp))
    pS = comp_law(S)
    pg = comp_law(g)
    D1 = [pS[i] - pg[i] for i in range(4)]
    qS = apply_K(pS)
    qg = apply_K(pg)
    Dq = [qS[i] - qg[i] for i in range(4)]
    for i in range(4):
        check(Dq[i] == LAM * D1[i], "A noisy 1-marginal identity")
    check(tv(qS, qg) == LAM * l1(D1) / 2, "A TV identity")

# integer difference floor
for _ in range(500):
    h = rng.randint(1, 60)
    hp = rng.randint(1, 60)
    cS = [rng.randint(0, h) for _ in range(4)]
    cS[0] += h - sum(cS)  # adjust to sum h but may be off; do proper
# proper integer compositions
for _ in range(500):
    h = rng.randint(1, 40)
    hp = rng.randint(1, 40)
    def rand_comp(n):
        cuts = sorted([0] + [rng.randint(0, n) for _ in range(3)] + [n])
        return [cuts[i+1]-cuts[i] for i in range(4)]
    cS = rand_comp(h)
    cg = rand_comp(hp)
    lcm = h * hp  # g0=1 case
    N = [hp * cS[i] - h * cg[i] for i in range(4)]
    check(sum(N) == 0, "A integer diff zero-sum")
    D1 = [Fr(N[i], lcm) for i in range(4)]
    check(sum(D1) == 0, "A D1 zero-sum")
    all_zero = all(x == 0 for x in N)
    if not all_zero:
        check(l1(D1) >= Fr(2, lcm), "A integer L1 floor")
        check(tv([Fr(cS[i],h) for i in range(4)], [Fr(cg[i],hp) for i in range(4)]) >= Fr(1, lcm), "A TV floor raw")
        if MUTATE:
            # wrong strengthening: every nonzero integer zero-sum difference has L1 == 2/lcm
            check(l1(D1) == Fr(2, lcm), "A mutation: wrongly force exact minimal L1")

# ---------- [B] Le Cam floor and data-processing on small exact cases ----------
# 1-marginal D_B >= TV^2/2
for _ in range(300):
    h = rng.randint(2, 25)
    hp = rng.randint(2, 25)
    S = "".join(rng.choice(ALPH) for _ in range(h))
    g = "".join(rng.choice(ALPH) for _ in range(hp))
    pS = comp_law(S)
    pg = comp_law(g)
    D1 = [pS[i] - pg[i] for i in range(4)]
    if all(x == 0 for x in D1):
        continue
    qS = [float(x) for x in apply_K(pS)]
    qg = [float(x) for x in apply_K(pg)]
    tv1 = 0.5 * sum(abs(qS[i] - qg[i]) for i in range(4))
    db1 = d_bhat(qS, qg)
    check(db1 >= tv1 * tv1 / 2 - 1e-12, "B Le Cam 1-marginal")
    # exact floor
    lcm = h * hp  # upper bound; true lcm may differ but floor uses h*h'/g0
    # use actual lcm
    from math import gcd
    g0 = gcd(h, hp)
    lcm0 = h * hp // g0
    N = [hp * comp_counts(S)[i] - h * comp_counts(g)[i] for i in range(4)]
    if any(x != 0 for x in N):
        # D1 in terms of actual lcm
        D1a = [N[i] / lcm0 for i in range(4)]
        tv1a = 0.5 * (14 / 15) * sum(abs(x) for x in D1a)
        floor_tv = (14 / 15) / lcm0
        check(tv1a >= floor_tv - 1e-12, "B TV floor actual lcm")
        check(db1 >= (98 / 225) / (lcm0 * lcm0) - 1e-10, "B D_B floor actual lcm")

# full read-law data processing for tiny cases
# compute exact q_w over all L-windows for small L by enumeration
def read_law(w, L, lam=14/15):
    # returns dict mapping read string to probability (float)
    h = len(w)
    ww = w + w[:L]
    probs = {}
    for start in range(h):
        window = ww[start:start+L]
        # distribute probability mass 1/h over noisy reads
        # enumerate all reads weighted by channel
        stack = [(1.0 / h, "")]
        # iterative by positions
        cur = {"" : 1.0 / h}
        for ch in window:
            nxt = {}
            for pref, p in cur.items():
                for y in ALPH:
                    py = (lam + (1 - lam) / 4) if y == ch else (1 - lam) / 4
                    key = pref + y
                    nxt[key] = nxt.get(key, 0.0) + p * py
            cur = nxt
        for r, p in cur.items():
            probs[r] = probs.get(r, 0.0) + p
    # normalize small numeric drift
    s = sum(probs.values())
    for k in list(probs.keys()):
        probs[k] /= s
    return probs


def d_bhat_dict(p, q):
    keys = set(p) | set(q)
    b = 0.0
    for k in keys:
        b += sqrt(p.get(k, 0.0) * q.get(k, 0.0))
    b = min(1.0, max(1e-300, b))
    return -log(b)


for L in (2, 3):
    # a few deterministic pairs
    pairs = [
        ("AC", "AG"),
        ("AAC", "AAG"),
        ("AAAC", "AAAG"),
        ("ACGT", "ACGA"),
        ("AAAAC", "AAAAG"),
    ]
    for S, g in pairs:
        if len(S) < L or len(g) < L:
            continue
        if gcd(len(S), len(g)) != 1:
            # still valid for floor with actual lcm, but proposition states g0=1 case
            pass
        from math import gcd
        g0 = gcd(len(S), len(g))
        lcm0 = len(S) * len(g) // g0
        pS = comp_law(S); pg = comp_law(g)
        D1 = [pS[i]-pg[i] for i in range(4)]
        if all(x == 0 for x in D1):
            continue
        qS1 = [float(x) for x in apply_K(pS)]
        qg1 = [float(x) for x in apply_K(pg)]
        db1 = d_bhat_dict({ALPH[i]:qS1[i] for i in range(4)}, {ALPH[i]:qg1[i] for i in range(4)})
        qSfull = read_law(S, L)
        qgfull = read_law(g, L)
        dbfull = d_bhat_dict(qSfull, qgfull)
        check(dbfull >= db1 - 1e-9, f"B data processing L={L} {S}/{g}")
        check(dbfull >= (98/225)/(lcm0*lcm0) - 1e-8, f"B full floor L={L} {S}/{g}")

# a few random small g0=1 pairs
for _ in range(20):
    h = rng.choice([3, 5, 7])
    hp = rng.choice([4, 6, 8])
    from math import gcd
    if gcd(h, hp) != 1:
        continue
    S = "".join(rng.choice(ALPH) for _ in range(h))
    g = "".join(rng.choice(ALPH) for _ in range(hp))
    pS = comp_law(S); pg = comp_law(g)
    D1 = [pS[i]-pg[i] for i in range(4)]
    if all(x == 0 for x in D1):
        continue
    L = 2
    qSfull = read_law(S, L)
    qgfull = read_law(g, L)
    dbfull = d_bhat_dict(qSfull, qgfull)
    lcm0 = h*hp
    check(dbfull >= (98/225)/(lcm0*lcm0) - 1e-8, f"B random full floor {S}/{g}")

# ---------- [C] obstruction inequalities ----------
# algebraic form
for B in (10**6, 10**9, 10**12):
    for L in (100, 10**6, 10**9):
        if L > B: continue
        # take h,h' near B but g0=1
        h = B
        hp = B-1
        from math import gcd
        if gcd(h, hp) != 1:
            hp = B-2
            if gcd(h, hp) != 1:
                continue
        lcm0 = h*hp
        # if a pair were a near-twin (hypothetical), obstruction (4) requires:
        bound_lcm = (14/15) * (B**1.5) / sqrt(2*KAPPA*L)
        # This is a necessary condition; we just check the formula is consistent
        check(bound_lcm > 0, "C bound positive")
        # check equivalence of the two forms
        # ||D1||_1 < (2/lambda)*sqrt(2*kappa*L/B^3)  iff  lcm > lambda*B^{3/2}/sqrt(2*kappa*L)
        # algebraically equivalent given floor ||D1||_1 >= 2/lcm and D_B >= lambda^2/8 ||D1||_1^2
        rhs_d1 = (2/float(LAM))*sqrt(2*KAPPA*L/B**3)
        rhs_lcm = float(LAM)*B**1.5/sqrt(2*KAPPA*L)
        check(abs(rhs_d1 * rhs_lcm - 2.0) < 1e-9, "C forms equivalent")

# quantitative meaning: bound_lcm = lambda*B^{3/2}/sqrt(2*kappa*L).
# For B=L this is ~11734*L; since lcm <= L*(L-1) < L^2 is possible but the
# obstruction requires lcm > 11734*L, it contradicts lcm <= B^2 only when
# 11734*B^{3/2}/sqrt(L) > B^2 i.e. L < 11734^2/B.  So it is non-vacuous as a
# length-product condition only in small-L / large-B regimes; in the B~L regime
# it is weaker than the trivial lcm<=B^2 bound but remains a correct necessary
# condition on D1.
for L in (10**6, 10**7):
    B = L
    bound_lcm = (14/15) * (B**1.5) / sqrt(2*KAPPA*L)
    check(bound_lcm > 11700 * L, f"C bound scale L={L}")
    check(bound_lcm < 11800 * L, f"C bound scale upper L={L}")
    # for B=L>=10^6, trivial lcm <= B^2 is stronger than this bound
    check(L*L > bound_lcm, f"C trivial stronger for B=L L={L}")
# but for small L and larger B, the obstruction can bite
L, B = 100, 10**6
bound_lcm = (14/15) * (B**1.5) / sqrt(2*KAPPA*L)
check(bound_lcm > B*B, "C non-vacuous for small L large B")

# ---------- [D] mutation ----------
if MUTATE:
    # make the wrong floor pass by weakening check; but we already used wrong floor above
    pass

# ---------- report ----------
if FAILS:
    print(f"MUTATION FAIL / FAILURES: {len(FAILS)}")
    for f in FAILS[:10]:
        print(" -", f)
    print(f"checks={N_CHECKS}")
    sys.exit(1)
print(f"OK: {N_CHECKS} checks")
