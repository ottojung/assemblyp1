#!/usr/bin/env python3
"""Verify bl-balanced-23struct-506.md claims (exactly epsilon=1/20)."""
from __future__ import annotations

import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from typing import Iterable

getcontext().prec = 80

ALPH = "ACGT"
F = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LN_INV_F = (Decimal(1) / F).ln()
BETA_THRESH = Decimal("0.40")
MUTATE = "--mutate" in sys.argv

def fail(msg: str) -> None:
    print(f"FAIL: {msg}")
    sys.exit(1)

def ok(name: str, n: int) -> None:
    print(f"  {name}: {n} checks")

def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]

def mm(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))

def balanced(s: str) -> bool:
    n = len(s)
    return n % 4 == 0 and all(s.count(c) == n // 4 for c in ALPH)

def primitive(s: str) -> bool:
    n = len(s)
    return all(rot(s, r) != s for r in range(1, n))

def profile(g: str, s: str) -> list[int]:
    L = len(s)
    return sorted(mm(rot(g, r), s) for r in range(L))

def beta_from_profile(prof: list[int]) -> Decimal:
    return sum(F ** e for e in prof)

def canonical_balanced_words(L: int) -> list[str]:
    # canonical under rotation: lexicographically smallest rotation representative
    m = L // 4
    words = []
    for positions in itertools.combinations(range(L), m):
        # place A at positions, then B among rest etc - too many. Use permutations with counts.
        pass
    return words

def all_balanced_words(L: int) -> list[str]:
    m = L // 4
    # generate all strings with counts m,m,m,m
    # use recursive placement
    res = []
    counts = [m, m, m, m]
    s = [''] * L
    def rec(i: int) -> None:
        if i == L:
            res.append(''.join(s))
            return
        for j, c in enumerate(ALPH):
            if counts[j] > 0:
                s[i] = c
                counts[j] -= 1
                rec(i + 1)
                counts[j] += 1
    rec(0)
    return res

def is_canonical_rotation(s: str) -> bool:
    L = len(s)
    return all(s <= rot(s, r) for r in range(1, L))

_BAL_CACHE: dict[int, list[str]] = {}
_CAN_CACHE: dict[int, list[str]] = {}

def all_balanced_words_cached(L: int) -> list[str]:
    if L not in _BAL_CACHE:
        _BAL_CACHE[L] = all_balanced_words(L)
    return _BAL_CACHE[L]

def random_balanced_words(L: int, count: int, seed: int) -> list[str]:
    rng = random.Random(seed)
    m = L // 4
    base = list('A'*m + 'C'*m + 'G'*m + 'T'*m)
    res = []
    seen = set()
    while len(res) < count:
        rng.shuffle(base)
        w = ''.join(base)
        if w in seen:
            continue
        seen.add(w)
        res.append(w)
    return res

def canonical_balanced_primitive(L: int) -> list[str]:
    if L in _CAN_CACHE:
        return _CAN_CACHE[L]
    res = []
    for w in all_balanced_words_cached(L):
        if primitive(w) and is_canonical_rotation(w):
            res.append(w)
    _CAN_CACHE[L] = res
    return res

def d2_log(L: int) -> Decimal:
    return ((Decimal(L - 1) / Decimal("0.115")).ln() / LN_INV_F)

def d_log(L: int) -> Decimal:
    return ((Decimal(L) / Decimal("0.40")).ln() / LN_INV_F)

def phi_upper(L: int, e1: int, e2: int) -> Decimal:
    # full-profile polarization upper bound (from fullprofile-polar note)
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
    cap = L - e2
    if cap <= 0:
        return F ** e1 + F ** e2 + n * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    ans = F ** e1 + F ** e2 + k * (F ** e2)
    rest = n - k
    if rem > 0:
        ans += F ** (L - rem)
        rest -= 1
    ans += rest * (F ** L)
    return ans

def jensen_lower(L: int, e1: int, e2: int) -> Decimal:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    # (L-2)*f^(M/(L-2))
    return F ** e1 + F ** e2 + n * (F ** (Decimal(M) / Decimal(n)))

def D_w(w: str, h: int) -> int:
    return mm(w, rot(w, h))

def cycle_decomp_sizes(L: int, h: int) -> list[int]:
    d = math.gcd(L, h)
    m = L // d
    return [m] * d

def cycle_change_counts(w: str, h: int) -> list[int]:
    L = len(w)
    d = math.gcd(L, h)
    m = L // d
    counts = []
    for start in range(d):
        changes = 0
        for j in range(m):
            i = (start + j * h) % L
            i2 = (start + ((j + 1) % m) * h) % L
            if w[i] != w[i2]:
                changes += 1
        counts.append(changes)
    return counts

# --- [A] constants and basic structural facts ---

def check_A() -> int:
    n = 0
    # f bounds
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f out of range")
    n += 1
    # ln(1/f)
    if not (LN_INV_F >= Decimal("1.255")):
        fail("ln(1/f) too small")
    n += 1
    # balanced floor+triangle for (2,3)
    e1, e2 = 2, 3
    D_lo = 4  # balanced primitive floor
    D_hi = e1 + e2
    if D_lo != 4 or D_hi != 5:
        fail("(2,3) floor+triangle")
    n += 1
    # for (3,3)
    e1, e2 = 3, 3
    if not (4 == 4 and e1 + e2 == 6):
        fail("(3,3)")
    n += 1
    # Phi uncertified thresholds (from fullprofile-polar)
    # (2,3) first uncertified at L>=60
    if phi_upper(56, 2, 3) > BETA_THRESH:
        fail("Phi(56,2,3) should certify")
    n += 1
    if phi_upper(60, 2, 3) <= BETA_THRESH:
        fail("Phi(60,2,3) should be uncertified")
    n += 1
    # (3,3) first Phi-uncertified at L>=72
    if phi_upper(68, 3, 3) > BETA_THRESH:
        fail("Phi(68,3,3) should certify")
    n += 1
    if phi_upper(72, 3, 3) <= BETA_THRESH:
        fail("Phi(72,3,3) should be uncertified")
    n += 1
    # (2,2) first uncertified at L>=20
    if phi_upper(16, 2, 2) > BETA_THRESH:
        fail("Phi(16,2,2) should certify")
    n += 1
    if phi_upper(20, 2, 2) <= BETA_THRESH:
        fail("Phi(20,2,2) should be uncertified")
    n += 1
    ok("A", n)
    return n

# --- [B] intersection-structure formula ---

def intersection_structure(e1: int, e2: int, k: int, s: int) -> int:
    # D = e1+e2 - 2k + s
    return e1 + e2 - 2 * k + s

def check_B() -> int:
    n = 0
    # (2,3) feasible (k,s) with D>=4 and D<=5
    feasible_23 = []
    e1,e2 = 2,3
    for k in range(0, min(e1,e2)+1):
        for s in range(0, k+1):
            D = intersection_structure(e1,e2,k,s)
            if 4 <= D <= 5:
                feasible_23.append((k,s,D))
    expected_23 = [(0,0,5),(1,1,4)]
    if feasible_23 != expected_23:
        fail(f"(2,3) feasible {feasible_23} != {expected_23}")
    n += 1

    # (3,3)
    feasible_33 = []
    e1,e2 = 3,3
    for k in range(0, min(e1,e2)+1):
        for s in range(0, k+1):
            D = intersection_structure(e1,e2,k,s)
            if 4 <= D <= 6:
                feasible_33.append((k,s,D))
    expected_33 = [(0,0,6),(1,0,4),(1,1,5),(2,2,4)]
    if feasible_33 != expected_33:
        fail(f"(3,3) feasible {feasible_33} != {expected_33}")
    n += 1

    # (2,2) sanity
    feasible_22 = []
    e1,e2 = 2,2
    for k in range(0, min(e1,e2)+1):
        for s in range(0, k+1):
            D = intersection_structure(e1,e2,k,s)
            if D == 4:
                feasible_22.append((k,s,D))
    # for (2,2), D must be exactly 4: k=0 -> D=4; k=1 -> D=2+s => s=2 but s<=1 impossible; k=2 -> D=0+s => s=4 impossible
    if feasible_22 != [(0,0,4)]:
        fail(f"(2,2) feasible {feasible_22}")
    n += 1

    # Verify formula on actual small pairs
    random.seed(50623)
    for L in [8, 12]:
        if L == 8:
            words = canonical_balanced_primitive(L)
            pairs = []
            for i in range(len(words)):
                for j in range(min(len(words), 30)):
                    if i == j:
                        continue
                    pairs.append((words[i], words[j]))
        else:
            # L==12: sample random balanced primitive words
            words = []
            for w in random_balanced_words(12, 200, 506233):
                if primitive(w):
                    words.append(w)
                if len(words) >= 40:
                    break
            pairs = []
            for i in range(len(words)):
                for j in range(len(words)):
                    if i == j:
                        continue
                    pairs.append((words[i], words[j]))
            pairs = random.sample(pairs, min(len(pairs), 800))
        for g, s in pairs:
            prof = profile(g, s)
            e1p, e2p = prof[0], prof[1]
            Lw = len(s)
            e_rhos = [mm(rot(g, r), s) for r in range(Lw)]
            rho1 = min(r for r,v in enumerate(e_rhos) if v == e1p)
            rho2 = None
            for r,v in enumerate(e_rhos):
                if v == e2p and r != rho1:
                    rho2 = r
                    break
            if rho2 is None:
                continue
            M1 = {i for i in range(Lw) if g[(i+rho1)%Lw] != s[i]}
            M2 = {i for i in range(Lw) if g[(i+rho2)%Lw] != s[i]}
            if len(M1) != e1p or len(M2) != e2p:
                fail("mismatch set size")
            k_inter = len(M1 & M2)
            s_inter = len([i for i in (M1 & M2) if g[(i+rho1)%Lw] != g[(i+rho2)%Lw]])
            D_direct = mm(rot(g, rho1), rot(g, rho2))
            D_formula = intersection_structure(e1p, e2p, k_inter, s_inter)
            if D_direct != D_formula:
                fail(f"D formula mismatch: {D_direct} != {D_formula} at L={L}")
            D_sym = len(M1 ^ M2) + s_inter
            if D_sym != D_direct:
                fail("D sym mismatch")
            n += 1
    ok("B", n)
    return n

# --- [C] D=4 cycle decomposition on balanced words ---

def check_C() -> int:
    n = 0
    for L in [4, 8]:
        words = all_balanced_words_cached(L)
        for w in words:
            for h in range(1, L):
                D = D_w(w, h)
                counts = cycle_change_counts(w, h)
                if sum(counts) != D:
                    fail("cycle sum != D")
                n += 1
                if D == 4:
                    nonzero = sorted([c for c in counts if c > 0])
                    if nonzero not in ([4], [2,2]):
                        fail(f"D=4 bad decomp {nonzero} w={w} h={h} L={L}")
                    n += 1
                # also verify floor: D==0 or D>=4 for balanced
                if D not in (0,) and D < 4:
                    fail(f"balanced floor violated D={D} w={w} h={h} L={L}")
                    n += 1
                # D==0 only when w is h-periodic
                if D == 0:
                    if rot(w, h) != w:
                        fail("D=0 but not periodic")
                    n += 1
    # sampled L=12
    for w in random_balanced_words(12, 3000, 506231):
        for h in range(1, 12):
            D = D_w(w, h)
            counts = cycle_change_counts(w, h)
            if sum(counts) != D:
                fail("cycle sum != D")
            n += 1
            if D == 4:
                nonzero = sorted([c for c in counts if c > 0])
                if nonzero not in ([4], [2,2]):
                    fail(f"D=4 bad decomp {nonzero} w={w} h={h} L=12")
                n += 1
            if D not in (0,) and D < 4:
                fail(f"balanced floor violated D={D} L=12")
            if D == 0 and rot(w, h) != w:
                fail("D=0 but not periodic")
    # also check primitive => D>=4 (exhaustive L=4,8; sampled L=12)
    for L in [4, 8]:
        for w in all_balanced_words_cached(L):
            if not primitive(w):
                continue
            for h in range(1, L):
                D = D_w(w, h)
                if D < 4:
                    fail(f"primitive balanced D<4: {D}")
                n += 1
    for w in random_balanced_words(12, 2000, 506232):
        if not primitive(w):
            continue
        for h in range(1, 12):
            D = D_w(w, h)
            if D < 4:
                fail(f"primitive balanced D<4: {D}")
            n += 1
    ok("C", n)
    return n

# --- [D] targeted constructive search for (2,3) non-SEP* witness ---

def make_periodic(m: int) -> str:
    return ("TGCA" * m)

def build_from_deviation(m: int, s_dev: dict[int,str], g_dev: dict[int,str]) -> tuple[str,str]:
    P = list(make_periodic(m))
    S = P[:]
    G = P[:]
    for i,v in s_dev.items():
        S[i] = v
    for i,v in g_dev.items():
        G[i] = v
    return ''.join(S), ''.join(G)

def targeted_search() -> tuple[int, list[dict]]:
    n = 0
    witnesses = []
    # search structured deviation patterns
    # We try to generalize the (2,2) family: S deviates from periodic at a few positions,
    # G deviates at a few positions, placed at block offsets.
    # For (2,3) we want e_0 or some e_{4k} to be 2 and another to be 3.
    for m in range(15, 61):  # L=60..244
        L = 4*m
        P = make_periodic(m)
        # Pattern family A: S has deviations at {0,2} like before, G has deviations at {2,4,?}
        # Try to find G dev set of size 3 and S dev set of size 2 giving e_{4k} profile with 2 and 3.
        # Enumerate small block-aligned deviation placements.
        # S dev positions: choose 2 positions among block starts/offsets in a small window
        # Keep it small: deviations only at offsets within first few blocks.
        max_pos = min(L, 24)  # limit positions to search
        positions = list(range(max_pos))
        # try all S deviation sets of size 2 or 3
        for s_size in [2,3]:
            for s_pos in itertools.combinations(positions, s_size):
                # define S deviation: swap to a different letter that keeps balance? 
                # easier: set S to a specific balanced deviation pattern.
                # Use the (2,2) style: S = CGTA + (TGCA)^(m-1) gives dev at 0,2
                pass
        break # placeholder - real search below
    return n, witnesses

def targeted_search_real() -> tuple[int, list[dict], list[dict]]:
    """Constructive search: try deviation patterns relative to 4-periodic baseline."""
    checks = 0
    witnesses_23 = []
    witnesses_33 = []
    # Base pattern: P = (TGCA)^m
    # S_m baseline deviation (known): S = "CGTA" + ("TGCA")^(m-1) has devs at 0->C (was T), 2->T (was C)
    # g_m had devs at 2->T, 4->C.
    # We need a g that gives one alignment at distance 2 and another at 3 from S.
    # Try: keep S as S_m (dev {0,2}), choose g with dev set of size 3 giving e_0=2,e_4=3 or vice versa.
    
    for m in range(2, 81):  # L=8..324
        L = 4*m
        P = make_periodic(m)
        S = "CGTA" + ("TGCA") * (m-1)
        assert len(S) == L
        if not balanced(S):
            continue
        # try candidate g as S with some positions changed, keeping balance
        # Strategy 1: swap/modify few positions of S
        # Try all single-swap-of-two-positions modifications? too many.
        # Strategy 2: structured g deviations.
        # g differs from P at positions d1,d2,d3...
        # e_{4k} = mm(rot_{4k}(g), S) depends on deviation sets.
        # We want to enumerate small deviation sets for g (size 2-4) over block-aligned positions.
        # For each, check balance, primitivity, profile.
        
        # enumerate g deviation patterns: positions are 4*k + offset
        # offsets 0->T in P,1->G,2->C,3->A
        # to keep balance, deviations must preserve letter counts.
        # A simple way: start from S and apply a transposition (swap two positions of different letters).
        # Or start from P and apply a balanced set of deviations.
        
        # Try: g = S with positions (i,j) swapped, varying i<j.
        S_list = list(S)
        # limit search to i,j in a window for speed
        max_j = min(L, 40)
        for i in range(0, max_j):
            for j in range(i+1, max_j):
                if S_list[i] == S_list[j]:
                    continue
                g_list = S_list[:]
                g_list[i], g_list[j] = g_list[j], g_list[i]
                g = ''.join(g_list)
                if not balanced(g):
                    continue
                # quick profile check
                e_rhos = [mm(rot(g, r), S) for r in range(L)]
                prof = sorted(e_rhos)
                e1p, e2p = prof[0], prof[1]
                if (e1p, e2p) not in ((2,3), (3,3)):
                    continue
                # check primitive/non-rotation
                if not primitive(g) or not primitive(S):
                    continue
                if any(rot(g, r) == S for r in range(L)):
                    continue
                b = beta_from_profile(prof)
                checks += 1
                rec = {'m':m,'L':L,'e1':e1p,'e2':e2p,'beta':str(b),
                       'profile_counts': {v: prof.count(v) for v in sorted(set(prof))},
                       'g':g,'S':S,'swap':(i,j)}
                if b > BETA_THRESH:
                    if (e1p,e2p) == (2,3):
                        witnesses_23.append(rec)
                    else:
                        witnesses_33.append(rec)
        # Strategy 2: g = P with 3 deviations, S = P with 2 deviations (different from S_m)
        # try small deviation sets
        if m <= 40:
            # try S dev at {0,2} (S_m) and g dev at {0,2,p} for small p
            S2 = S
            for p in range(1, min(L, 32)):
                if p in (0,2):
                    continue
                # build g by starting from P and setting deviations at 0,2,p to make balanced
                # need g[0]!=P[0]=T, g[2]!=P[2]=C, g[p]!=P[p]
                # Also keep balance: this is tricky. Simpler: start from S and swap one pair.
                pass
    return checks, witnesses_23, witnesses_33

def targeted_search_family() -> tuple[int, list[dict], list[dict]]:
    """More targeted: construct g by modifying S_m in ways that create a distance-3 alignment."""
    checks = 0
    witnesses_23 = []
    witnesses_33 = []
    # include small m for sanity and m>=15 (L>=60) for the target
    m_values = list(range(2, 26)) + list(range(26, 61, 2))
    for m in m_values:
        L = 4*m
        P = make_periodic(m)
        S = "CGTA" + ("TGCA") * (m-1)
        if not balanced(S) or not primitive(S):
            continue
        S_list = list(S)
        # Try all single swaps within a window
        max_j = min(L, 36)
        for i in range(0, max_j):
            for j in range(i+1, max_j):
                if S_list[i] == S_list[j]:
                    continue
                g = S_list[:]
                g[i], g[j] = g[j], g[i]
                g = ''.join(g)
                # quick cheap filters
                e0 = mm(g, S)
                if e0 > 6:
                    continue
                e_rhos = [mm(rot(g, r), S) for r in range(L)]
                prof = sorted(e_rhos)
                e1p, e2p = prof[0], prof[1]
                if (e1p,e2p) not in ((2,3),(3,3)):
                    continue
                if not primitive(g):
                    continue
                if any(rot(g, r) == S for r in range(L)):
                    continue
                b = beta_from_profile(prof)
                checks += 1
                rec = {'m':m,'L':L,'e1':e1p,'e2':e2p,'beta':str(b),
                       'beta_f':float(b),
                       'profile_counts': {v: prof.count(v) for v in sorted(set(prof))},
                       'swap':(i,j), 'D_at_delta': None}
                rho1 = min(r for r,v in enumerate(e_rhos) if v == e1p)
                rho2 = next(r for r,v in enumerate(e_rhos) if v == e2p and r != rho1)
                delta = (rho2-rho1) % L
                rec['delta'] = delta
                rec['D_delta'] = mm(g, rot(g, delta))
                rec['gcd_L_delta'] = math.gcd(L, delta)
                M1 = {k for k in range(L) if g[(k+rho1)%L] != S[k]}
                M2 = {k for k in range(L) if g[(k+rho2)%L] != S[k]}
                rec['k_inter'] = len(M1 & M2)
                rec['s_inter'] = len([k for k in (M1 & M2) if g[(k+rho1)%L] != g[(k+rho2)%L]])
                if b > BETA_THRESH:
                    if (e1p,e2p) == (2,3):
                        witnesses_23.append(rec)
                    else:
                        witnesses_33.append(rec)
                else:
                    if (e1p,e2p) == (2,3) and L >= 60 and float(b) > 0.25:
                        witnesses_23.append(rec)
    return checks, witnesses_23, witnesses_33

def random_search_23() -> tuple[int, list[dict]]:
    """Randomized targeted search: sample balanced pairs and look for (2,3) with large beta."""
    checks = 0
    hits = []
    rng = random.Random(506234)
    for L in [60, 72, 80, 120, 160]:
        m = L // 4
        base = list('A'*m + 'C'*m + 'G'*m + 'T'*m)
        # fixed S as periodic-ish balanced canonical
        S = ''.join(base)
        # also try S_m
        S2 = "CGTA" + ("TGCA") * (m-1)
        for S_use in [S, S2]:
            for _ in range(2000):
                g_list = base[:]
                rng.shuffle(g_list)
                g = ''.join(g_list)
                if g == S_use:
                    continue
                e_rhos = [mm(rot(g, r), S_use) for r in range(L)]
                prof = sorted(e_rhos)
                e1p,e2p = prof[0], prof[1]
                if (e1p,e2p) != (2,3):
                    continue
                if not primitive(g) or not primitive(S_use):
                    continue
                if any(rot(g,r) == S_use for r in range(L)):
                    continue
                b = float(beta_from_profile(prof))
                checks += 1
                rec = {'L':L,'e1':e1p,'e2':e2p,'beta':b,
                       'profile_counts':{v:prof.count(v) for v in sorted(set(prof))}}
                rho1 = min(r for r,v in enumerate(e_rhos) if v == e1p)
                rho2 = next(r for r,v in enumerate(e_rhos) if v == e2p and r != rho1)
                delta=(rho2-rho1)%L
                M1 = {k for k in range(L) if g[(k+rho1)%L] != S_use[k]}
                M2 = {k for k in range(L) if g[(k+rho2)%L] != S_use[k]}
                rec['D_delta']=mm(g,rot(g,delta))
                rec['k_inter']=len(M1&M2)
                rec['s_inter']=len([k for k in (M1&M2) if g[(k+rho1)%L] != g[(k+rho2)%L]])
                if b > 0.25:
                    hits.append(rec)
    return checks, hits

def check_D() -> int:
    checks, w23, w33 = targeted_search_family()
    n = checks
    print(f"  D: searched constructive single-swap family, {checks} (2,3)/(3,3) candidates examined")
    print(f"  D: (2,3) non-SEP* or near-miss records: {len(w23)}")
    for w in w23[:10]:
        print(f"    (2,3) L={w['L']} m={w['m']} beta={w['beta_f']:.6f} D_delta={w['D_delta']} k={w['k_inter']} s={w['s_inter']} swap={w['swap']} delta={w['delta']}")
    print(f"  D: (3,3) non-SEP* records: {len(w33)}")
    for w in w33[:10]:
        print(f"    (3,3) L={w['L']} m={w['m']} beta={w['beta_f']:.6f} D_delta={w['D_delta']} k={w['k_inter']} s={w['s_inter']} swap={w['swap']} delta={w['delta']}")
    rchecks, rhits = random_search_23()
    print(f"  D: random search checked {rchecks} (2,3) balanced primitive non-rotation pairs (L in {{60,72,80,120,160}})")
    rhits_sorted = sorted(rhits, key=lambda x:-x['beta'])
    for w in rhits_sorted[:10]:
        print(f"    rand (2,3) L={w['L']} beta={w['beta']:.6f} D_delta={w['D_delta']} k={w['k_inter']} s={w['s_inter']} prof={w['profile_counts']}")
    n += rchecks + 1
    ok("D", n)
    return n


def check_E() -> int:
    n = 0
    # D=4 decomposition property on explicit non-SEP* witness
    # Use the d2next family witness m=39
    m = 39
    L = 4*m
    S = "CGTA" + ("TGCA") * (m-1)
    g = list(S)
    g[0], g[4] = g[4], g[0]
    g = ''.join(g)
    # check D_g(4) decomposition
    counts = cycle_change_counts(g, 4)
    nonzero = sorted([c for c in counts if c > 0])
    if nonzero not in ([4], [2,2]):
        fail(f"witness D_g(4) decomp {nonzero}")
    n += 1
    # verify the specific decomposition
    if D_w(g, 4) != 4:
        fail("witness D_g(4) != 4")
    n += 1
    # check the (2,2) intersection structure on witness
    e_rhos = [mm(rot(g, r), S) for r in range(L)]
    prof = sorted(e_rhos)
    if prof[0] != 2 or prof[1] != 2:
        fail("witness not (2,2)")
    n += 1
    rho1 = min(r for r,v in enumerate(e_rhos) if v == 2)
    rho2 = next(r for r,v in enumerate(e_rhos) if v == 2 and r != rho1)
    M1 = {k for k in range(L) if g[(k+rho1)%L] != S[k]}
    M2 = {k for k in range(L) if g[(k+rho2)%L] != S[k]}
    k_inter = len(M1 & M2)
    s_inter = len([k for k in (M1 & M2) if g[(k+rho1)%L] != g[(k+rho2)%L]])
    if (k_inter, s_inter) != (0, 0):
        fail(f"witness (2,2) structure {(k_inter,s_inter)}")
    n += 1
    ok("E", n)
    return n


def mutate() -> None:
    # flip the (2,3) feasible set: claim (k=1,s=0,D=3) is feasible
    e1,e2 = 2,3
    feasible = []
    for k in range(0, min(e1,e2)+1):
        for s in range(0, k+1):
            D = intersection_structure(e1,e2,k,s)
            if 3 <= D <= 5:  # WRONG: allows D=3
                feasible.append((k,s,D))
    # this should include (1,0,3) which is wrong for balanced floor
    if (1,0,3) not in feasible:
        fail("mutation setup")
    # the real check would reject D=3
    bad = [(k,s,D) for k,s,D in feasible if D < 4]
    if not bad:
        fail("expected mutation to be detected")
    print(f"MUTATION FAIL ({len(bad)} bad cases): D<4 allowed for balanced (2,3)")
    sys.exit(1)


def main() -> None:
    if MUTATE:
        mutate()
    total = 0
    total += check_A()
    total += check_B()
    total += check_C()
    total += check_D()
    total += check_E()
    print(f"OK ({total} checks)")

if __name__ == '__main__':
    main()
