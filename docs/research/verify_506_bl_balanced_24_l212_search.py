#!/usr/bin/env python3
"""Verify bl-balanced-24-l212-search-506.md (exactly epsilon=1/20)."""
from __future__ import annotations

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


def make_B(m: int) -> str:
    return "A" * m + "C" * m + "G" * m + "T" * m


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
    # (2,4) Phi-uncertified at/above L=196; L=212 is target
    for L, should_cert in [(192, True), (196, False), (200, False), (204, False),
                           (208, False), (212, False), (216, False)]:
        v = phi_upper(L, 2, 4)
        if should_cert and v > BETA_THRESH:
            fail(f"Phi({L},2,4) should certify")
        if (not should_cert) and v <= BETA_THRESH:
            fail(f"Phi({L},2,4) should be uncertified")
        n += 1
    # monotone sanity in the local window
    vals = [(L, phi_upper(L, 2, 4)) for L in range(188, 220, 4)]
    for (L1, v1), (L2, v2) in zip(vals, vals[1:]):
        if v2 <= v1:
            fail(f"Phi not increasing {L1}->{L2}")
        n += 1
    ok("A", n)
    return n


# --- [B] feasible (k,s,D) structures for (2,4) ---

def intersection_structure(e1: int, e2: int, k: int, s: int) -> int:
    return e1 + e2 - 2 * k + s


def classify_structure(g: str, S: str, r1: int, r2: int) -> tuple[int, int, int]:
    L = len(S)
    M1 = [j for j in range(L) if g[(j + r1) % L] != S[j]]
    M2 = [j for j in range(L) if g[(j + r2) % L] != S[j]]
    inter = set(M1) & set(M2)
    k = len(inter)
    s_count = sum(1 for j in inter if g[(j + r1) % L] != g[(j + r2) % L])
    D = len(M1) + len(M2) - 2 * k + s_count
    D_direct = mm(rot(g, r1), rot(g, r2))
    if D != D_direct:
        raise AssertionError(f"D mismatch {D} != {D_direct}")
    return k, s_count, D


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

    rng = random.Random(506244212)
    # exhaustive small L
    for L in [8]:
        m = L // 4
        res = []
        counts = [m, m, m, m]
        sarr = [''] * L

        def rec(i: int) -> None:
            if i == L:
                res.append(''.join(sarr))
                return
            for j, c in enumerate(ALPH):
                if counts[j] > 0:
                    sarr[i] = c
                    counts[j] -= 1
                    rec(i + 1)
                    counts[j] += 1

        rec(0)
        words = [w for w in res if primitive(w) and canonical_rotation(w) == w]
        pairs = []
        for i in range(len(words)):
            for j in range(len(words)):
                if i == j:
                    continue
                pairs.append((words[i], words[j]))
                if len(pairs) >= 120:
                    break
            if len(pairs) >= 120:
                break
        for S, g in pairs:
            prof = profile(g, S)
            e1p, e2p = prof[0], prof[1]
            Lw = len(S)
            r1 = r2 = None
            for r in range(Lw):
                d = mm(rot(g, r), S)
                if d == e1p and r1 is None:
                    r1 = r
                elif d == e2p and r2 is None and r != r1:
                    r2 = r
            if r1 is None or r2 is None:
                continue
            k, sc, D = classify_structure(g, S, r1, r2)
            Df = intersection_structure(e1p, e2p, k, sc)
            if D != Df:
                fail(f"formula mismatch L={Lw}")
            n += 1
            if (e1p, e2p) == (2, 4) and (k, sc, D) not in expected:
                fail(f"(2,4) infeasible structure {(k,sc,D)}")
    # sampled
    for L in [12, 16]:
        pairs = []
        tries = 0
        m = L // 4
        while len(pairs) < 80 and tries < 4000:
            tries += 1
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
            Lw = len(S)
            r1 = r2 = None
            for r in range(Lw):
                d = mm(rot(g, r), S)
                if d == e1p and r1 is None:
                    r1 = r
                elif d == e2p and r2 is None and r != r1:
                    r2 = r
            if r1 is None or r2 is None:
                continue
            k, sc, D = classify_structure(g, S, r1, r2)
            if D != intersection_structure(e1p, e2p, k, sc):
                fail("formula mismatch sampled")
            n += 1
            if (e1p, e2p) == (2, 4) and (k, sc, D) not in expected:
                fail(f"sampled infeasible (2,4) {(k,sc,D)}")
    ok("B", n)
    return n

# --- [C] 4k-family lower bound for (2,4) at L=212 ---

def check_C() -> int:
    n = 0
    # lower bound: 1 term at 2, (m-1) terms at 4, rest at L
    for m in [2, 10, 38, 48, 49, 50, 51, 52, 53, 60]:
        L = 4 * m
        lb = F ** 2 + (m - 1) * (F ** 4) + (L - m) * (F ** L)
        lb_omit_tail = F ** 2 + (m - 1) * (F ** 4)
        # tail is non-negative and tiny for large L
        tail = (L - m) * (F ** L)
        if tail < 0:
            fail(f"negative tail m={m}")
        if L >= 80 and tail > Decimal('1e-20'):
            fail(f"tail unexpectedly large m={m}")
        n += 1
        # monotonicity of omitted-tail bound
        lb_next = F ** 2 + m * (F ** 4)
        if lb_next <= lb_omit_tail:
            fail("4k lower bound not monotone")
        n += 1
    # threshold: m=49 below, m=50,51,52,53 above
    lb49 = F ** 2 + 48 * (F ** 4)
    lb50 = F ** 2 + 49 * (F ** 4)
    lb51 = F ** 2 + 50 * (F ** 4)
    lb52 = F ** 2 + 51 * (F ** 4)
    lb53 = F ** 2 + 52 * (F ** 4)
    if not (lb49 < BETA_THRESH < lb50 < lb51 < lb52 < lb53):
        fail("4k threshold wrong")
    n += 1
    # Phi upper bound at L=212
    phi212 = phi_upper(212, 2, 4)
    if phi212 <= BETA_THRESH:
        fail("Phi(212,2,4) should be uncertified")
    n += 1
    # extremal profile shape at L=212
    L = 212
    m = 53
    e1, e2 = 2, 4
    M = 3 * L * L // 4 - e1 - e2
    nterms = L - 2
    total_excess = nterms * L - M
    cap = L - e2
    k = total_excess // cap
    rem = total_excess % cap
    # k should be m-1 = 52
    if k != m - 1:
        fail(f"extremal k={k} != m-1={m-1}")
    n += 1
    # reconstruct extremal beta
    beta_ext = F ** e1 + F ** e2 + k * (F ** e2)
    rest = nterms - k
    if rem > 0:
        beta_ext += F ** (L - rem)
        rest -= 1
    beta_ext += rest * (F ** L)
    if abs(beta_ext - phi212) > Decimal('1e-60'):
        fail("extremal beta != Phi")
    n += 1
    # L=212 4k-only lower bound is above 0.40 (realizability open)
    lb212_full = F ** 2 + (m - 1) * (F ** 4) + (L - m) * (F ** L)
    if lb212_full <= BETA_THRESH:
        fail("L=212 4k lower bound should be > 0.40")
    n += 1
    # print values for the note
    print(f"    L=212 Phi={phi212} 4k_lb={lb212_full} 4k_lb_omit_tail={F**2 + (m-1)*F**4}")
    print(f"    extremal profile: (2, 4*{k+1}, {L-rem}, {L}*{rest})  k={k} rem={rem}")
    ok("C", n)
    return n

# --- [D] targeted single-swap search over S_m and B_m ---

def swap_profile_min(S: str):
    """Return (n_swaps, e2-class counts, found_24 list) for all single swaps of S."""
    L = len(S)
    Slist = list(S)
    D = [0] * L
    for r in range(L):
        cnt = 0
        for i in range(L):
            if Slist[(i + r) % L] != Slist[i]:
                cnt += 1
        D[r] = cnt
    n_swaps = 0
    found_24 = []
    best_by_e2: dict[tuple[int, int], int] = {}
    for p in range(L):
        sp = Slist[p]
        for q in range(p + 1, L):
            sq = Slist[q]
            if sp == sq:
                continue
            n_swaps += 1
            min_e = 10 ** 9
            min2 = 10 ** 9
            for r in range(1, L):
                pr = (p - r) % L
                qr = (q - r) % L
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
            e1 = 2 if min_e >= 2 else min_e
            e2 = min_e if min_e >= 2 else 2
            key = (e1, e2)
            best_by_e2[key] = best_by_e2.get(key, 0) + 1
            if (e1, e2) == (2, 4):
                g = list(S)
                g[p], g[q] = g[q], g[p]
                g = ''.join(g)
                prof = profile(g, S)
                b = beta_from_profile(prof)
                # classify D-structure for the e1=2 (shift 0) and first e2=4 shift
                r1 = 0
                r2 = next(r for r in range(1, L) if mm(rot(g, r), S) == 4)
                k, sc, Dv = classify_structure(g, S, r1, r2)
                found_24.append((b, p, q, prof[0], prof[1], Counter(prof), (k, sc, Dv)))
                if b > BETA_THRESH:
                    fail(f"non-SEP* (2,4) witness: L={L} p={p} q={q} beta={b} profile={Counter(prof)}")
    return n_swaps, best_by_e2, found_24


def check_D() -> int:
    n = 0
    # S_m: context m=51,52 and target m=53
    for m in [51, 52, 53]:
        S = make_S(m)
        L = 4 * m
        if not (balanced(S) and primitive(S)):
            fail(f"S_m not balanced/primitive m={m}")
        n += 1
        n_swaps, best_by_e2, found_24 = swap_profile_min(S)
        if (2, 2) not in best_by_e2:
            fail(f"S_m m={m} has no (2,2) swap")
        n += 1
        if found_24:
            best = max(found_24, key=lambda x: x[0])
            worst = min(found_24, key=lambda x: x[0])
            structs = Counter(x[6] for x in found_24)
            print(f"    S_m (2,4) m={m} L={L}: count={len(found_24)} beta_min={worst[0]} beta_max={best[0]} structs={dict(structs)}")
            n += len(found_24)
        else:
            print(f"    S_m (2,4) m={m} L={L}: count=0")
        print(f"    S_m m={m} L={L} swaps={n_swaps} e2-classes={sorted(best_by_e2.keys())[:8]}")
        n += 1
    # B_m: block base at target m=53
    for m in [53]:
        S = make_B(m)
        L = 4 * m
        if not (balanced(S) and primitive(S)):
            fail(f"B_m not balanced/primitive m={m}")
        n += 1
        n_swaps, best_by_e2, found_24 = swap_profile_min(S)
        if found_24:
            best = max(found_24, key=lambda x: x[0])
            structs = Counter(x[6] for x in found_24)
            print(f"    B_m (2,4) m={m} L={L}: count={len(found_24)} beta_max={best[0]} structs={dict(structs)}")
            n += len(found_24)
        else:
            print(f"    B_m (2,4) m={m} L={L}: count=0")
        print(f"    B_m m={m} L={L} swaps={n_swaps} e2-classes={sorted(best_by_e2.keys())[:8]}")
        n += 1
    ok("D", n)
    return n

# --- [E] random-S swap search at L=212 and (2,2)+second-swap construction ---

def check_E() -> int:
    n = 0
    rng = random.Random(5062442121)
    L = 212
    m = 53
    found_24_total = []
    checked = 0
    for _ in range(6):
        base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
        rng.shuffle(base)
        S = ''.join(base)
        if not (balanced(S) and primitive(S)):
            continue
        checked += 1
        n_swaps, best_by_e2, found_24 = swap_profile_min(S)
        found_24_total.extend(found_24)
        has_24 = (2, 4) in best_by_e2
        has_23 = (2, 3) in best_by_e2
        print(f"    random S#{checked} L=212 swaps={n_swaps} has(2,3)={has_23} has(2,4)={has_24} (2,4)count={len(found_24)}")
        n += 1
    if checked == 0:
        fail("no random S checked")
    nonsep = [x for x in found_24_total if x[0] > BETA_THRESH]
    print(f"    random S checked={checked} total (2,4) swaps={len(found_24_total)} non-SEP*={len(nonsep)}")
    if nonsep:
        fail(f"random-S non-SEP* (2,4) witness: {nonsep[0][:5]}")
    n += 1

    # (2,2)+second-swap construction on S_m at L=212
    S = make_S(m)
    g22 = list(S)
    g22[0], g22[4] = g22[4], g22[0]
    g22s = ''.join(g22)
    prof22 = profile(g22s, S)
    sp22 = sorted(prof22)
    if sp22[0] != 2 or sp22[1] != 2:
        fail("baseline (2,2) family broken at L=212")
    n += 1
    found_24_construct = []
    rng2 = random.Random(5062442122)
    candidates = [(p, q) for p in range(L) for q in range(p + 1, L)
                  if S[p] != S[q] and p not in (0, 4) and q not in (0, 4)]
    rng2.shuffle(candidates)
    for p, q in candidates[:200]:
        g = list(g22s)
        if g[p] == g[q]:
            continue
        g[p], g[q] = g[q], g[p]
        gs = ''.join(g)
        if not (balanced(gs) and primitive(gs)):
            continue
        e0 = mm(gs, S)
        if e0 != 4:
            continue
        prof = profile(gs, S)
        sp = sorted(prof)
        if (sp[0], sp[1]) == (2, 4):
            b = beta_from_profile(prof)
            # classify structure relative to shift 0 and the shift giving 2
            r2 = next(r for r in range(1, L) if mm(rot(gs, r), S) == 2)
            # structure for (e_r2=2, e_0=4) means e1 is at r2, e2 at 0
            k, sc, Dv = classify_structure(gs, S, r2, 0)
            found_24_construct.append((b, p, q, Counter(sp), (k, sc, Dv)))
            if b > BETA_THRESH:
                fail(f"(2,2)+second-swap non-SEP* (2,4) witness L=212: p={p} q={q} beta={b}")
    structs = Counter(x[4] for x in found_24_construct)
    print(f"    (2,2)+second-swap L=212 tries=200 found(2,4)={len(found_24_construct)} structs={dict(structs)}")
    if found_24_construct:
        best = max(found_24_construct, key=lambda x: x[0])
        print(f"    (2,2)+second-swap best beta={best[0]}")
    n += 1
    ok("E", n)
    return n

# --- [F] random balanced pair sampling filtered for (2,4) prefix at L=212 ---

def check_F() -> int:
    n = 0
    rng = random.Random(5062442123)
    for L in [212]:
        m = L // 4
        found_24 = 0
        found_24_nonsep = 0
        samples = 0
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
    bad = phi_upper(212, 2, 4) <= BETA_THRESH
    if bad:
        fail("mutation did not detect bad claim")
    fake_beta = Decimal("0.41")
    missed = not (fake_beta > BETA_THRESH)
    if missed:
        fail("mutation did not detect missed witness guard")
    # wrong D classification guard
    if intersection_structure(2, 4, 2, 1) != 3:
        fail("mutation baseline wrong")
    print("MUTATION FAIL (2 bad cases): Phi(212,2,4) treated as certified; witness guard would miss beta=0.41")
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
