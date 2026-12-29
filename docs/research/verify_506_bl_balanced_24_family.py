#!/usr/bin/env python3
"""Finite checks for bl-balanced-24-family-506.md (stdlib only)."""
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


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    L = len(S)
    return sorted(mm(rot(g, r), S) for r in range(L))


def beta_of_profile(e):
    return sum(F ** x for x in e)


def is_primitive(w):
    L = len(w)
    for dd in range(1, L):
        if L % dd == 0 and rot(w, dd) == w:
            return False
    return True


def is_balanced_comp(w):
    L = len(w)
    if L % 4 != 0:
        return False
    q = L // 4
    c = {a: 0 for a in ALPH}
    for ch in w:
        c[ch] += 1
    return all(c[a] == q for a in ALPH)


def phi_formula(L, e1, e2):
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
    cap = L - e2
    if cap <= 0:
        return n * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    phi = k * (F ** e2)
    if rem > 0:
        phi += F ** (L - rem)
    rest = n - k - (1 if rem > 0 else 0)
    phi += rest * (F ** L)
    return phi


def upper_bound(L, e1, e2):
    return (F ** e1) + (F ** e2) + phi_formula(L, e1, e2)


def balanced_random(L, rng):
    q = L // 4
    a = list("A" * q + "C" * q + "G" * q + "T" * q)
    rng.shuffle(a)
    return "".join(a)


# [A] constants and Phi boundary for (2,4)
check(LN1F >= 1.255 and LN1F <= 1.256, "A ln(1/f)")
check(abs(F - 0.28499) < 0.001, "A f")

u192 = upper_bound(192, 2, 4)
u196 = upper_bound(196, 2, 4)
u200 = upper_bound(200, 2, 4)
check(u192 <= 0.40, "A U_24(192) <= 0.40")
check(abs(u192 - 0.39787735586995354) < 1e-12, "A U_24(192) value")
check(u196 > 0.40, "A U_24(196) > 0.40")
check(abs(u196 - 0.4044743454859817) < 1e-12, "A U_24(196) value")
check(u200 > 0.40, "A U_24(200) > 0.40")
check(abs(u200 - 0.4110713351020099) < 1e-12, "A U_24(200) value")
# first Phi-uncertified (2,4) is L=196 among multiples of 4
for L in range(4, 196, 4):
    if 2 < d_log(L) and 4 < d2_log(L):
        check(upper_bound(L, 2, 4) <= 0.40 + 1e-12, "A certified below 196 L=" + str(L))

# [B] ideal 4k-pattern lower bound
b49 = F ** 2 + 48 * (F ** 4)
b50 = F ** 2 + 49 * (F ** 4)
check(abs(b49 - 0.39787735586995354) < 1e-12, "B b49 value")
check(abs(b50 - 0.4044743454859817) < 1e-12, "B b50 value")
check(b49 < 0.40, "B b49 < 0.40")
check(b50 > 0.40, "B b50 > 0.40")
# monotone and threshold
prev = None
for m in range(2, 120):
    val = F ** 2 + (m - 1) * (F ** 4)
    if prev is not None:
        check(val > prev, "B monotone m=" + str(m))
    prev = val
    if m <= 49:
        check(val < 0.40, "B below threshold m=" + str(m))
    else:
        check(val > 0.40, "B above threshold m=" + str(m))

# [C] S_m-transposition obstruction
for m in range(2, 81):
    L = 4 * m
    P = ("TGCA") * m
    S = "CGTA" + ("TGCA") * (m - 1)
    # balance and deviation
    check(is_balanced_comp(S), "C S balanced m=" + str(m))
    check(S[0] == "C" and S[2] == "T", "C S deviations values m=" + str(m))
    devS = [i for i in range(L) if S[i] != P[i]]
    check(devS == [0, 2], "C Delta(S) m=" + str(m))
    # possible t with S[t]==S[0]=='C'? no, we want S[t]=='T'
    ts = [t for t in range(L) if S[t] == "C"]  # same as S[0]
    check(ts[0] == 0, "C t list starts at 0 m=" + str(m))
    # possible swap partners for position 0: S[t] == 'T'
    t_partners = [t for t in range(1, L) if S[t] == "T"]
    expected = [2] + [4 * k for k in range(1, m)]
    check(t_partners == expected, "C partner set m=" + str(m))
    # t==2 gives P_m (non-primitive for m>=2)
    g2 = list(S)
    g2[0], g2[2] = g2[2], g2[0]
    g2 = "".join(g2)
    check(g2 == P, "C t=2 gives P_m m=" + str(m))
    check(not is_primitive(g2), "C P_m non-primitive m=" + str(m))
    # t==4k gives Delta(g)={2,4k} and e_{4k}=2
    for k in range(1, m):
        t = 4 * k
        g = list(S)
        g[0], g[t] = g[t], g[0]
        g = "".join(g)
        devg = [i for i in range(L) if g[i] != P[i]]
        check(devg == [2, t], "C Delta(g) m=" + str(m) + " k=" + str(k))
        # e_{4k}
        e4k = mm(rot(g, 4 * k), S)
        check(e4k == 2, "C e_{4k}==2 m=" + str(m) + " k=" + str(k))
        # also e_0 is 2
        check(mm(g, S) == 2, "C e_0==2 m=" + str(m) + " k=" + str(k))
        # profile has (2,2) as first two
        # cheap check: just e_0 and e_{4k}
        e = sorted(mm(rot(g, 4 * j), S) for j in range(m))
        check(e[0] == 2 and e[1] == 2, "C 4k prefix is (2,2,...) m=" + str(m) + " k=" + str(k))
        # g balanced
        check(is_balanced_comp(g), "C g balanced m=" + str(m) + " k=" + str(k))

# [D] finite targeted search (small, deterministic)
# Explicit witnesses (from note)
wS20 = "TGCATGCATGCATACGTACG"
wG20 = "TGCATGCATGCATGCGTACA"
e20 = profile(wG20, wS20)
check(e20[0] == 2 and e20[1] == 4, "D explicit L=20 is (2,4)")
check(is_primitive(wS20) and is_primitive(wG20), "D explicit L=20 primitive")
check(is_balanced_comp(wS20) and is_balanced_comp(wG20), "D explicit L=20 balanced")
check(abs(beta_of_profile(e20) - 0.09548754338116898) < 1e-12, "D explicit L=20 beta")

wS196 = "TGGATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATCCATGCATGCA"
wG196 = "TGGATGCATGCATGCATGCATGCATGCATGCATGCATCCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGGATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATCCATGCATGCA"
check(len(wS196) == 196 and len(wG196) == 196, "D explicit L=196 length")
e196 = profile(wG196, wS196)
check(e196[0] == 2 and e196[1] == 4, "D explicit L=196 is (2,4)")
check(is_primitive(wS196) and is_primitive(wG196), "D explicit L=196 primitive")
check(is_balanced_comp(wS196) and is_balanced_comp(wG196), "D explicit L=196 balanced")
check(abs(beta_of_profile(e196) - 0.11906354108577644) < 1e-12, "D explicit L=196 beta")
# distance-4 shifts
eall196 = [mm(rot(wG196, r), wS196) for r in range(196)]
check([r for r, d in enumerate(eall196) if d == 2] == [0], "D explicit L=196 twos")
check([r for r, d in enumerate(eall196) if d == 4] == [48, 120], "D explicit L=196 fours")

wS200 = ("TGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATG"
         "CATGCATGCATGCATGCAAGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATG"
         "CTTGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCA")
wG200 = ("TGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCTTGCATGCATG"
         "CATGCATGCATGCATGCAAGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATG"
         "CTTGCATGCATGCATGCATGCATGCAAGCATGCATGCATGCATGCATGCATGCATGCATGCA")
check(len(wS200) == 200 and len(wG200) == 200, "D explicit L=200 length")
e200 = profile(wG200, wS200)
check(e200[0] == 2 and e200[1] == 4, "D explicit L=200 is (2,4)")
check(is_primitive(wS200) and is_primitive(wG200), "D explicit L=200 primitive")
check(is_balanced_comp(wS200) and is_balanced_comp(wG200), "D explicit L=200 balanced")
check(abs(beta_of_profile(e200) - 0.11959936081519205) < 1e-12, "D explicit L=200 beta")
eall200 = [mm(rot(wG200, r), wS200) for r in range(200)]
check([r for r, d in enumerate(eall200) if d == 2] == [0], "D explicit L=200 twos")
check([r for r, d in enumerate(eall200) if d == 4] == [76, 120], "D explicit L=200 fours")

# Search 1: random transpositions of random balanced primitive S
rng = random.Random(50624401)
found_24 = 0
found_24_nonsep = 0
best_beta_24 = 0.0
for L in [20, 40, 60, 80, 100]:
    trials = 2000
    for _ in range(trials):
        S = balanced_random(L, rng)
        if not is_primitive(S):
            continue
        i = rng.randrange(L)
        j = rng.randrange(L)
        if i == j or S[i] == S[j]:
            continue
        g = list(S)
        g[i], g[j] = g[j], g[i]
        g = "".join(g)
        if not is_primitive(g):
            continue
        if canon(g) == canon(S):
            continue
        e = profile(g, S)
        if e[0] == 2 and e[1] == 4:
            found_24 += 1
            b = beta_of_profile(e)
            if b > best_beta_24:
                best_beta_24 = b
            if b > 0.40:
                found_24_nonsep += 1
check(found_24_nonsep == 0, "D no (2,4) non-SEP* witness in random transposition search")

# Search 2: 4k-filtered near-periodic transpositions at L=200
L = 200
m50 = 50
P200 = ("TGCA") * m50
rng2 = random.Random(50624403)
hits_4k = 0
nonsep_4k = 0
for _ in range(120):
    S = list(P200)
    # small balanced-preserving perturbation
    for _ in range(rng2.choice([2, 4, 6])):
        i = rng2.randrange(L)
        j = rng2.randrange(L)
        if S[i] != S[j]:
            S[i], S[j] = S[j], S[i]
    S = "".join(S)
    if not is_primitive(S):
        continue
    for _ in range(10):
        i = rng2.randrange(L)
        j = rng2.randrange(L)
        if i == j or S[i] == S[j]:
            continue
        g = list(S)
        g[i], g[j] = g[j], g[i]
        g = "".join(g)
        if not is_primitive(g):
            continue
        ok = True
        for k in range(m50):
            d = mm(rot(g, 4 * k), S)
            if k == 0:
                if d != 2:
                    ok = False
                    break
            else:
                if d < 4:
                    ok = False
                    break
        if not ok:
            continue
        hits_4k += 1
        e = profile(g, S)
        b = beta_of_profile(e)
        if b > 0.40:
            nonsep_4k += 1
        # structural observation: in this search hits have e1==2
        check(e[0] == 2, "D 4k-hit has e1==2")
        # record (2,4) realizability but no non-SEP*
        if e[1] == 4:
            # (2,4) witness exists but should still be SEP* in this range
            check(b <= 0.40, "D (2,4) hit is SEP* in checked range")
check(nonsep_4k == 0, "D no 4k-filtered non-SEP* witness at L=200")
# we expect some hits (sanity: the filter is satisfiable)
check(hits_4k >= 1, "D 4k-filtered search produced hits (sanity)")

# Mutation: flip a boundary
if MUTATE:
    # force a wrong threshold
    check(F ** 2 + 49 * (F ** 4) < 0.40, "MUTATION forced failure")

if FAILS:
    print(f"FAIL ({N_CHECKS} checks, {len(FAILS)} failures)")
    for fmsg in FAILS:
        print(" -", fmsg)
    sys.exit(1)
print(f"OK ({N_CHECKS} checks)")
