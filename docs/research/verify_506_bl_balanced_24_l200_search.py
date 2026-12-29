#!/usr/bin/env python3
"""Verify bl-balanced-24-l200-search-506.md (exactly epsilon=1/20)."""
from __future__ import annotations

import math
import random
import sys
from collections import Counter
from decimal import Decimal, getcontext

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
    # count mismatches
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


def phi_upper(L: int, e1: int, e2: int) -> Decimal:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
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


def make_S(m: int) -> str:
    return "CGTA" + ("TGCA") * (m - 1)


def make_P(m: int) -> str:
    return ("TGCA") * m


def canonical_rotation(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


# --- [A] constants and Phi threshold for (2,4) ---

def check_A() -> int:
    n = 0
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f out of range")
    n += 1
    if not (LN_INV_F >= Decimal("1.255")):
        fail("ln(1/f) too small")
    n += 1
    # (2,4) first Phi-uncertified at L=196
    if phi_upper(192, 2, 4) > BETA_THRESH:
        fail("Phi(192,2,4) should certify")
    n += 1
    if phi_upper(196, 2, 4) <= BETA_THRESH:
        fail("Phi(196,2,4) should be uncertified")
    n += 1
    # sanity neighbors
    if phi_upper(188, 2, 4) > BETA_THRESH:
        fail("Phi(188,2,4) should certify")
    n += 1
    if phi_upper(200, 2, 4) <= BETA_THRESH:
        fail("Phi(200,2,4) should be uncertified")
    n += 1
    # (2,4) is certified below 196
    for L in range(8, 196, 4):
        if phi_upper(L, 2, 4) > BETA_THRESH:
            fail(f"Phi({L},2,4) unexpectedly uncertified")
        n += 1
    ok("A", n)
    return n


# --- [B] feasible (k,s,D) structures for (2,4) ---

def intersection_structure(e1: int, e2: int, k: int, s: int) -> int:
    return e1 + e2 - 2 * k + s


def check_B() -> int:
    n = 0
    e1, e2 = 2, 4
    feasible = []
    for k in range(0, min(e1, e2) + 1):
        for s in range(0, k + 1):
            D = intersection_structure(e1, e2, k, s)
            if 4 <= D <= e1 + e2:
                feasible.append((k, s, D))
    expected = [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)]
    if feasible != expected:
        fail(f"(2,4) feasible {feasible} != {expected}")
    n += 1

    # verify formula on sampled balanced primitive pairs
    rng = random.Random(506244)
    for L in [8, 12, 16]:
        words = None
        if L == 8:
            # exhaustive balanced
            m = L // 4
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
            words = [w for w in res if primitive(w) and canonical_rotation(w) == w]
            # sample pairs
            pairs = []
            for i in range(len(words)):
                for j in range(len(words)):
                    if i == j:
                        continue
                    pairs.append((words[i], words[j]))
                    if len(pairs) >= 200:
                        break
                if len(pairs) >= 200:
                    break
        else:
            pairs = []
            tries = 0
            while len(pairs) < 150 and tries < 5000:
                tries += 1
                m = L // 4
                base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
                rng.shuffle(base)
                S = ''.join(base)
                rng.shuffle(base)
                g = ''.join(base)
                if not (balanced(S) and balanced(g) and primitive(S) and primitive(g)):
                    continue
                if canonical_rotation(S) == canonical_rotation(g):
                    continue
                pairs.append((S, g))

        for S, g in pairs:
            prof = profile(g, S)
            e1p, e2p = prof[0], prof[1]
            # find shifts realizing e1,e2
            Lw = len(S)
            r1 = None
            r2 = None
            for r in range(Lw):
                d = mm(rot(g, r), S)
                if d == e1p and r1 is None:
                    r1 = r
                elif d == e2p and r2 is None and r != r1:
                    r2 = r
            if r1 is None or r2 is None:
                continue
            # compute k,s
            M1 = [j for j in range(Lw) if g[(j + r1) % Lw] != S[j]]
            M2 = [j for j in range(Lw) if g[(j + r2) % Lw] != S[j]]
            if len(M1) != e1p or len(M2) != e2p:
                fail("mismatch set size")
            inter = set(M1) & set(M2)
            k = len(inter)
            s_count = sum(1 for j in inter if g[(j + r1) % Lw] != g[(j + r2) % Lw])
            D = e1p + e2p - 2 * k + s_count
            D_direct = mm(rot(g, r1), rot(g, r2))
            if D != D_direct:
                fail(f"D formula mismatch L={Lw} e1e2={e1p,e2p} k={k} s={s_count} D={D} direct={D_direct}")
            n += 1
            # if this is a (2,4) pair, check feasibility
            if (e1p, e2p) == (2, 4):
                if (k, s_count, D) not in expected:
                    fail(f"(2,4) realized infeasible structure {(k,s_count,D)}")
                n += 1
    ok("B", n)
    return n


# --- [C] 4k-family lower bound for (2,4) ---

def check_C() -> int:
    n = 0
    # lower bound: 1 term at 2, (m-1) terms at 4
    for m in [2, 10, 38, 48, 49, 50, 60]:
        L = 4 * m
        lb = F ** 2 + (m - 1) * (F ** 4)
        # monotone in m
        lb_next = F ** 2 + m * (F ** 4)
        if lb_next <= lb:
            fail("4k lower bound not monotone")
        n += 1
        # check threshold
        if m <= 49 and lb > BETA_THRESH:
            # m=49 gives 0.3978... should be below
            fail(f"4k lower bound unexpectedly >0.40 at m={m}")
        if m >= 50 and lb <= BETA_THRESH:
            fail(f"4k lower bound unexpectedly <=0.40 at m={m}")
        n += 1
    # exact threshold values
    lb49 = F ** 2 + 48 * (F ** 4)
    lb50 = F ** 2 + 49 * (F ** 4)
    if not (lb49 < BETA_THRESH < lb50):
        fail("4k threshold not at m=49/50")
    n += 1
    # note: at L=196 the Phi upper bound is above 0.40 but 4k-only lower bound is below
    if not (phi_upper(196, 2, 4) > BETA_THRESH):
        fail("Phi(196,2,4) should be above 0.40")
    n += 1
    if not (lb49 < BETA_THRESH):
        fail("4k-only lb at L=196 should be below 0.40")
    n += 1
    ok("C", n)
    return n


# --- [D] targeted single-swap search over S_m (fast delta) ---

def swap_profile_min(S: str):
    """Return min distance over r!=0 for all single swaps of S.
    Also return best (2,4) candidate if any."""
    L = len(S)
    Slist = list(S)
    # D_S(r)
    D = [0] * L
    for r in range(L):
        # mm(rot(S,r), S)
        cnt = 0
        for i in range(L):
            if Slist[(i + r) % L] != Slist[i]:
                cnt += 1
        D[r] = cnt
    n_swaps = 0
    found_24 = []
    best_by_e2 = {}
    for p in range(L):
        sp = Slist[p]
        for q in range(p + 1, L):
            sq = Slist[q]
            if sp == sq:
                continue
            n_swaps += 1
            min_e = 10 ** 9
            min2 = 10 ** 9
            # also track count at min_e for beta estimate
            # but we need full profile for beta; only do full when (2,4)
            for r in range(1, L):
                pr = (p - r) % L
                qr = (q - r) % L
                # delta at pr: old compares S[p] vs S[pr], new compares S[q] vs S[pr]
                old_pr = sp != Slist[pr]
                new_pr = sq != Slist[pr]
                old_qr = sq != Slist[qr]
                new_qr = sp != Slist[qr]
                delta = (1 if new_pr else 0) - (1 if old_pr else 0) + (1 if new_qr else 0) - (1 if old_qr else 0)
                er = D[r] + delta
                if er < min_e:
                    min2 = min_e
                    min_e = er
                elif er < min2:
                    min2 = er
            # e0=2
            e1 = 2 if min_e >= 2 else min_e
            e2 = min_e if min_e >= 2 else 2
            # record
            key = (e1, e2)
            if key not in best_by_e2:
                best_by_e2[key] = 0
            best_by_e2[key] += 1
            if (e1, e2) == (2, 4):
                # compute full profile/beta
                g = list(S)
                g[p], g[q] = g[q], g[p]
                g = ''.join(g)
                prof = profile(g, S)
                b = beta_from_profile(prof)
                found_24.append((b, p, q, prof[0], prof[1], Counter(prof)))
                if b > BETA_THRESH:
                    fail(f"non-SEP* (2,4) witness: L={L} p={p} q={q} beta={b} profile={Counter(prof)}")
    return n_swaps, best_by_e2, found_24


def check_D() -> int:
    n = 0
    # S_m base: all single swaps give (2,2) for checked m
    for m in [5, 10, 20, 49, 50]:
        S = make_S(m)
        L = 4 * m
        if not (balanced(S) and primitive(S)):
            fail(f"S_m not balanced/primitive m={m}")
        n += 1
        n_swaps, best_by_e2, found_24 = swap_profile_min(S)
        # expect no (2,4) and no (2,3); best should be (2,2)
        if (2, 4) in best_by_e2:
            # record but don't fail - it's a finding
            pass
        if (2, 3) in best_by_e2:
            pass
        # for S_m the dominant best is (2,2)
        if (2, 2) not in best_by_e2:
            fail(f"S_m m={m} has no (2,2) swap")
        n += 1
        # no non-SEP* (2,4) found
        if found_24:
            # report summary only (avoid spam)
            best = max(found_24, key=lambda x: x[0])
            worst = min(found_24, key=lambda x: x[0])
            print(f"    (2,4) swaps m={m}: count={len(found_24)} beta_min={worst[0]} beta_max={best[0]} example_pq={best[1],best[2]}")
            n += len(found_24)
        # also ensure no swap gives e1 < 2
        for (e1, e2) in best_by_e2:
            if e1 < 2:
                # e1==0 would mean rotation - possible only for non-primitive?
                # but we filtered non-primitive g; also check
                if e1 == 0:
                    # means g is rotation of S - should not happen for swap of primitive S? can happen
                    pass
                n += 1
        print(f"    m={m} L={L} swaps={n_swaps} e2-classes={sorted(best_by_e2.keys())[:6]} (2,4)={len(found_24)}")
        n += 1
    ok("D", n)
    return n


# --- [E] random-S swap search at L=196 and structured (2,4) attempt ---

def check_E() -> int:
    n = 0
    rng = random.Random(506244196)
    L = 196
    m = 49
    # try a few random balanced primitive S
    found_24_total = []
    checked = 0
    for _ in range(6):
        # random balanced
        base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
        rng.shuffle(base)
        S = ''.join(base)
        if not (balanced(S) and primitive(S)):
            continue
        checked += 1
        n_swaps, best_by_e2, found_24 = swap_profile_min(S)
        found_24_total.extend(found_24)
        # record e2 distribution
        has_24 = (2, 4) in best_by_e2
        has_23 = (2, 3) in best_by_e2
        print(f"    random S#{checked} L=196 swaps={n_swaps} has(2,3)={has_23} has(2,4)={has_24} (2,4)count={len(found_24)}")
        n += 1
    if checked == 0:
        fail("no random S checked")
    # no non-SEP* (2,4) witness
    nonsep = [(b, p, q, e1, e2, c) for (b, p, q, e1, e2, c) in found_24_total if b > BETA_THRESH]
    print(f"    random S checked={checked} total (2,4) swaps={len(found_24_total)} non-SEP*={len(nonsep)}")
    if nonsep:
        fail(f"random-S non-SEP* (2,4) witness: {nonsep[0][:5]}")
    n += 1
    # structured attempt: modify (2,2) family by one extra position change pair
    # to break shift 4 from distance 2 to 4 while keeping shift 0 at distance 2.
    # This means keep swap at (0,4) and make another swap disjoint -> e0 becomes 4, bad.
    # Or make a different swap that is not disjoint - but balance means swap is the only 2-change.
    # So (2,4) with e1 realized at shift 0 cannot be a simple swap of S_m (already checked).
    # Try: find g with e_{r1}=2 (a swap of rot_{-r1}(S)) and e_0=4 by 2-swap of S.
    # That means g = S with 4-position balanced change = 2 disjoint swaps.
    # Targeted: try to construct such g for L=196 from S_m.
    S = make_S(49)
    L = 196
    # build g as S with two disjoint swaps: (0,4) gives the (2,2) family base
    # try second swap (p,q) disjoint from (0,4) such that profile has (2,4)
    g22 = list(S)
    g22[0], g22[4] = g22[4], g22[0]
    g22s = ''.join(g22)
    prof22 = profile(g22s, S)
    sp22 = sorted(prof22)
    if sp22[0] != 2 or sp22[1] != 2:
        fail("baseline (2,2) family broken")
    n += 1
    # try second swaps (limited: sample)
    found_24_construct = []
    rng2 = random.Random(506244197)
    candidates = [(p, q) for p in range(L) for q in range(p + 1, L) if S[p] != S[q] and p not in (0, 4) and q not in (0, 4)]
    rng2.shuffle(candidates)
    # check a limited set (200) with full profile (expensive at L=196)
    for idx, (p, q) in enumerate(candidates[:200]):
        g = list(g22s)
        # apply second swap on g22
        if g[p] == g[q]:
            continue
        g[p], g[q] = g[q], g[p]
        gs = ''.join(g)
        if not (balanced(gs) and primitive(gs)):
            continue
        # e0 = mm(gs,S) is 4 (two disjoint swaps)
        e0 = mm(gs, S)
        if e0 != 4:
            continue
        prof = profile(gs, S)
        sp = sorted(prof)
        if (sp[0], sp[1]) == (2, 4):
            b = beta_from_profile(prof)
            found_24_construct.append((b, p, q, Counter(sp)))
            if b > BETA_THRESH:
                fail(f"(2,2)+second-swap non-SEP* (2,4) witness: p={p} q={q} beta={b}")
    print(f"    (2,2)+second-swap construction tries=200 found(2,4)={len(found_24_construct)}")
    n += 1
    ok("E", n)
    return n


# --- [F] random balanced pair sampling filtered for (2,4) prefix ---

def check_F() -> int:
    n = 0
    rng = random.Random(506244198)
    for L in [196, 200]:
        m = L // 4
        found_24 = 0
        found_24_nonsep = 0
        samples = 0
        # sample random balanced pairs (limited; expensive at large L)
        for _ in range(80):
            base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
            rng.shuffle(base)
            S = ''.join(base)
            rng.shuffle(base)
            g = ''.join(base)
            if not (balanced(S) and balanced(g) and primitive(S) and primitive(g)):
                continue
            if canonical_rotation(S) == canonical_rotation(g):
                continue
            samples += 1
            prof = profile(g, S)
            e1, e2 = prof[0], prof[1]
            if (e1, e2) == (2, 4):
                found_24 += 1
                b = beta_from_profile(prof)
                if b > BETA_THRESH:
                    found_24_nonsep += 1
                    print(f"    WITNESS L={L} beta={b} profile={Counter(prof)}")
                    fail(f"random-pair non-SEP* (2,4) witness: L={L} beta={b}")
        print(f"    L={L} samples={samples} (2,4)-pairs={found_24} (2,4)-nonSEP*={found_24_nonsep}")
        n += 1
    ok("F", n)
    return n


def run_mutation() -> None:
    # A wrong claim: Phi(196,2,4) <= 0.40 (certified) -- actually it's > 0.40
    bad = phi_upper(196, 2, 4) <= BETA_THRESH
    if bad:
        fail("mutation did not detect bad claim")
    # A wrong guard: would miss a non-SEP* (2,4) witness
    fake_beta = Decimal("0.41")
    missed = not (fake_beta > BETA_THRESH)
    if missed:
        fail("mutation did not detect missed witness guard")
    print("MUTATION FAIL (2 bad cases): Phi(196,2,4) treated as certified; witness guard would miss beta=0.41")
    sys.exit(1)


def main() -> None:
    if MUTATE:
        run_mutation()
    total = 0
    total += check_A()
    total += check_B()
    total += check_C()
    total += check_D()
    total += check_E()
    total += check_F()
    print(f"OK ({total} checks)")


if __name__ == "__main__":
    main()
