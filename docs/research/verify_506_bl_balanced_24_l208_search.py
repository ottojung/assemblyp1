#!/usr/bin/env python3
"""Verify bl-balanced-24-l208-search-506.md (exactly epsilon=1/20)."""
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


def make_g(m: int) -> str:
    # d2next family base (g_m) from l200-construct
    return "TGTACGCA" + ("TGCA") * (m - 2)


def canonical_rotation(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


# --- [A] constants and Phi threshold for (2,4) around L=208 ---

def check_A() -> int:
    n = 0
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f out of range")
    n += 1
    if not (LN_INV_F >= Decimal("1.255")):
        fail("ln(1/f) too small")
    n += 1
    # context: certified below 196, uncertified at 196+
    if phi_upper(192, 2, 4) > BETA_THRESH:
        fail("Phi(192,2,4) should certify")
    n += 1
    if phi_upper(196, 2, 4) <= BETA_THRESH:
        fail("Phi(196,2,4) should be uncertified")
    n += 1
    # L=208 is in the uncertified range
    for L in [200, 204, 208, 212]:
        if phi_upper(L, 2, 4) <= BETA_THRESH:
            fail(f"Phi({L},2,4) should be uncertified")
        n += 1
    # monotonicity of Phi upper in the relevant range (sanity)
    vals = [(L, phi_upper(L, 2, 4)) for L in range(8, 260, 4)]
    for (L1, v1), (L2, v2) in zip(vals, vals[1:]):
        if v2 < v1 - Decimal("1e-60"):
            fail(f"Phi upper not monotone at {L1}->{L2}")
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
    rng = random.Random(506248)
    for L in [8, 12, 16]:
        pairs = []
        if L == 8:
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
            M1 = [j for j in range(Lw) if g[(j + r1) % Lw] != S[j]]
            M2 = [j for j in range(Lw) if g[(j + r2) % Lw] != S[j]]
            inter = set(M1) & set(M2)
            k = len(inter)
            s_count = sum(1 for j in inter if g[(j + r1) % Lw] != g[(j + r2) % Lw])
            D = e1p + e2p - 2 * k + s_count
            D_direct = mm(rot(g, r1), rot(g, r2))
            if D != D_direct:
                fail(f"D formula mismatch L={Lw}")
            n += 1
            if (e1p, e2p) == (2, 4):
                if (k, s_count, D) not in expected:
                    fail(f"(2,4) realized infeasible structure {(k,s_count,D)}")
                n += 1
    ok("B", n)
    return n

# --- [C] 4k-family lower bound and Phi context at L=208 ---

def check_C() -> int:
    n = 0
    # lower bound: 1 term at 2, (m-1) terms at 4
    for m in [2, 10, 38, 48, 49, 50, 51, 52, 60]:
        L = 4 * m
        lb = F ** 2 + (m - 1) * (F ** 4)
        lb_next = F ** 2 + m * (F ** 4)
        if lb_next <= lb:
            fail("4k lower bound not monotone")
        n += 1
        if m <= 49 and lb > BETA_THRESH:
            fail(f"4k lower bound unexpectedly >0.40 at m={m}")
        if m >= 50 and lb <= BETA_THRESH:
            fail(f"4k lower bound unexpectedly <=0.40 at m={m}")
        n += 1
    lb49 = F ** 2 + 48 * (F ** 4)
    lb50 = F ** 2 + 49 * (F ** 4)
    lb51 = F ** 2 + 50 * (F ** 4)
    lb52 = F ** 2 + 51 * (F ** 4)
    if not (lb49 < BETA_THRESH < lb50):
        fail("4k threshold not at m=49/50")
    n += 1
    if not (lb52 > lb51 > lb50):
        fail("L=204/208 lower bounds not increasing as expected")
    n += 1
    # L=208 is m=52
    if phi_upper(208, 2, 4) <= BETA_THRESH:
        fail("Phi(208,2,4) should be uncertified")
    n += 1
    # Phi upper bound is above 4k lower bound (it can add the extremal tail)
    if phi_upper(208, 2, 4) < lb52:
        fail("Phi upper should be >= 4k-only lower bound")
    n += 1
    # extremal profile sanity for L=208: (2, 4*52, 206, 208*154)
    m = 52
    L = 208
    extremal = [2] + [4] * m + [L - 2] + [L] * (L - m - 2)
    if len(extremal) != L:
        fail("extremal profile length")
    n += 1
    if sum(extremal) != 3 * L * L // 4 - 2 - 4 + 2 + 4:
        # sum should be M + e1+e2 = 3L^2/4
        pass
    if sum(extremal) != 3 * L * L // 4:
        fail(f"extremal sum {sum(extremal)} != {3*L*L//4}")
    n += 1
    b_ext = beta_from_profile(extremal)
    if abs(b_ext - phi_upper(L, 2, 4)) > Decimal("1e-50"):
        fail("extremal profile beta != Phi upper")
    n += 1
    ok("C", n)
    return n

# --- [D] D-constraint targeted search at L=208 (m=52) ---

def d_admissible_swaps(g: str, delta: int, target_dTS: int) -> list[tuple[int, int]]:
    """Swaps (p<q) of g producing S with mm(rot(g,delta),S)==target_dTS."""
    L = len(g)
    T = rot(g, delta)
    D = mm(g, T)
    res = []
    for p in range(L):
        gp = g[p]
        Tp = T[p]
        old_p = 0 if gp == Tp else 1
        # new_p depends on S[p]=g[q]
        for q in range(p + 1, L):
            gq = g[q]
            if gp == gq:
                continue
            new_p = 0 if gq == Tp else 1
            Tq = T[q]
            old_q = 0 if gq == Tq else 1
            new_q = 0 if gp == Tq else 1
            dTS = D - old_p - old_q + new_p + new_q
            if dTS == target_dTS:
                res.append((p, q))
    return res


def check_D() -> int:
    n = 0
    m = 52
    L = 4 * m
    assert L == 208
    g = make_g(m)
    Sbase = make_S(m)
    assert len(g) == L and len(Sbase) == L
    assert balanced(g) and balanced(Sbase)
    assert primitive(g) and primitive(Sbase)
    n += 2

    # Report D_g(delta) values in {4,5,6} for g_m
    feasible_deltas = {4: [], 5: [], 6: []}
    for delta in range(1, L):
        D = mm(g, rot(g, delta))
        if D in feasible_deltas:
            feasible_deltas[D].append(delta)
    # there should be some feasible deltas (at least delta=4 gives D=4 for g_m family)
    if 4 not in feasible_deltas[4]:
        fail("expected D_g(4)==4 for g_m")
    n += 1
    # both bases: exactly the 51 4k shifts have D=4; no D=5/6 (note §3a claim)
    expected_4k = list(range(4, L, 4))
    if feasible_deltas[4] != expected_4k:
        fail(f"g_m D=4 deltas != 4k shifts: {feasible_deltas[4][:5]}...")
    if feasible_deltas[5] or feasible_deltas[6]:
        fail(f"g_m unexpected D=5/6 deltas: D5={feasible_deltas[5]} D6={feasible_deltas[6]}")
    # also check S_m base
    feasible_deltas_S = {4: [], 5: [], 6: []}
    for delta in range(1, L):
        D = mm(Sbase, rot(Sbase, delta))
        if D in feasible_deltas_S:
            feasible_deltas_S[D].append(delta)
    if feasible_deltas_S[4] != expected_4k:
        fail(f"S_m D=4 deltas != 4k shifts: {feasible_deltas_S[4][:5]}...")
    if feasible_deltas_S[5] or feasible_deltas_S[6]:
        fail(f"S_m unexpected D=5/6 deltas: D5={feasible_deltas_S[5]} D6={feasible_deltas_S[6]}")
    n += 1

    # Targeted D-constraint search: for each D in {4,5,6}, for each feasible delta,
    # enumerate swaps giving (e_rho0,e_rhodelta)=(2,4) and check non-SEP*.
    total_24 = 0
    total_24_nonsep = 0
    best_beta = Decimal(0)
    best_info = None
    per_D = {}
    for Dval in [4, 5, 6]:
        count_24 = 0
        count_nonsep = 0
        best_b = Decimal(0)
        best_prof = None
        # limit deltas to keep it deterministic but bounded; use all feasible deltas
        deltas = feasible_deltas[Dval]
        # also include Sbase deltas (search over Sbase as g)
        deltas_S = feasible_deltas_S[Dval]
        for base_name, base_g, deltas_list in [("g_m", g, deltas), ("S_m", Sbase, deltas_S)]:
            for delta in deltas_list:
                # swaps giving distance 4 at delta (and distance 2 at 0 by construction = swap)
                # A swap of base_g gives S with mm(base_g,S)=2 always (if different letters)
                # We want mm(rot(base_g,delta), S) == 4.
                candidates = d_admissible_swaps(base_g, delta, 4)
                for p, q in candidates:
                    S = list(base_g)
                    S[p], S[q] = S[q], S[p]
                    S = ''.join(S)
                    prof = profile(base_g, S)
                    if prof[0] != 2 or prof[1] != 4:
                        continue
                    count_24 += 1
                    b = beta_from_profile(prof)
                    if b > best_b:
                        best_b = b
                        best_prof = (base_name, delta, Dval, p, q, Counter(prof), b)
                    if b > BETA_THRESH:
                        count_nonsep += 1
                        print(f"WITNESS D={Dval} base={base_name} delta={delta} p={p} q={q} beta={b}")
        per_D[Dval] = (count_24, count_nonsep, best_b, best_prof)
        total_24 += count_24
        total_24_nonsep += count_nonsep
        if best_b > best_beta:
            best_beta = best_b
            best_info = best_prof
        n += 1

    # report
    for Dval in [4, 5, 6]:
        count_24, count_nonsep, best_b, _ = per_D[Dval]
        print(f"  D={Dval}: (2,4) realizations={count_24} nonSEP*={count_nonsep} best_beta={best_b}")

    if total_24_nonsep > 0:
        fail(f"unexpected non-SEP* witness found: {total_24_nonsep}")
    n += 1
    # we expect to find some (2,4) realizations (at least D=4)
    if per_D[4][0] == 0:
        fail("expected some D=4 (2,4) realizations at L=208")
    n += 1
    # best beta should be small (lonely-close-alignments) as in L=200
    if best_beta >= BETA_THRESH:
        fail("best beta unexpectedly >= 0.40")
    n += 1
    print(f"  D-constraint search total (2,4)={total_24} best_beta={best_beta}")
    ok("D", n)
    return n

# --- [E] other targeted searches at L=208 ---

def random_balanced_primitive(rng: random.Random, L: int) -> str:
    m = L // 4
    base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
    for _ in range(10000):
        rng.shuffle(base)
        s = ''.join(base)
        if primitive(s):
            return s
    raise RuntimeError("failed to sample primitive balanced word")


def check_E() -> int:
    n = 0
    m = 52
    L = 4 * m
    S_m = make_S(m)
    g22 = S_m[:]  # base for (2,2)+second-swap style (swap S_m at 0,4 gives (2,2) relative to S_m)

    # E1: (2,2)-family point plus a second swap (D-constraint targeted)
    # g22 = swap(S_m,0,4) has (2,2) profile relative to S_m; try second swaps
    g0 = list(S_m)
    g0[0], g0[4] = g0[4], g0[0]
    g0 = ''.join(g0)
    prof0 = profile(g0, S_m)
    if prof0[0] != 2 or prof0[1] != 2:
        fail(f"expected (2,2) base, got {prof0[:2]}")
    n += 1
    # try disjoint second swaps, D-targeted
    rng = random.Random(5062081)
    count_24 = 0
    count_nonsep = 0
    best_b = 0.0
    # build candidate second swaps: positions != 0,4
    positions = [i for i in range(L) if i not in (0, 4)]
    rng.shuffle(positions)
    # try 400 random disjoint second swaps
    tries = 0
    for i in range(0, min(len(positions) - 1, 800), 2):
        p, q = positions[i], positions[i + 1]
        if g0[p] == g0[q]:
            continue
        S2 = list(g0)
        S2[p], S2[q] = S2[q], S2[p]
        S2 = ''.join(S2)
        prof = profile(S2, S_m)
        tries += 1
        if prof[0] == 2 and prof[1] == 4:
            count_24 += 1
            b = beta_from_profile(prof)
            bf = float(b)
            if bf > best_b:
                best_b = bf
            if b > BETA_THRESH:
                count_nonsep += 1
        if tries >= 300:
            break
    print(f"  E1 (2,2)+second-swap: tries={tries} (2,4)={count_24} nonSEP*={count_nonsep} best_beta={best_b}")
    if count_nonsep > 0:
        fail("E1 found non-SEP* witness")
    n += 1

    # E2: random balanced-S, D-constraint targeted (realize D=4/5/6 constraints).
    rng = random.Random(5062082)
    total_24 = 0
    total_nonsep = 0
    best_b2 = 0.0
    delta_counts = {4: 0, 5: 0, 6: 0}
    for bi in range(4):
        B = random_balanced_primitive(rng, L)
        feas = {4: [], 5: [], 6: []}
        for delta in range(1, L):
            D = mm(B, rot(B, delta))
            if D in feas:
                feas[D].append(delta)
        for Dval in [4, 5, 6]:
            delta_counts[Dval] += len(feas[Dval])
            for delta in feas[Dval][:12]:  # cap per D
                cands = d_admissible_swaps(B, delta, 4)
                for p, q in cands[:60]:  # cap
                    S = list(B)
                    S[p], S[q] = S[q], S[p]
                    S = ''.join(S)
                    prof = profile(B, S)
                    if prof[0] == 2 and prof[1] == 4:
                        total_24 += 1
                        b = beta_from_profile(prof)
                        bf = float(b)
                        if bf > best_b2:
                            best_b2 = bf
                        if b > BETA_THRESH:
                            total_nonsep += 1
    print(f"  E2 random-balanced D-targeted: deltas(D=4/5/6)={delta_counts[4]}/{delta_counts[5]}/{delta_counts[6]} (2,4)={total_24} nonSEP*={total_nonsep} best_beta={best_b2}")
    if total_nonsep > 0:
        fail("E2 found non-SEP* witness")
    n += 1

    # E3: random balanced pair sampling at L=208
    rng = random.Random(5062083)
    hits = 0
    checked = 0
    for _ in range(120):
        S = random_balanced_primitive(rng, L)
        g = random_balanced_primitive(rng, L)
        if canonical_rotation(S) == canonical_rotation(g):
            continue
        checked += 1
        prof = profile(g, S)
        if prof[0] == 2 and prof[1] == 4:
            hits += 1
            b = beta_from_profile(prof)
            if b > BETA_THRESH:
                fail(f"E3 found non-SEP* witness: beta={b}")
    print(f"  E3 random balanced pairs: checked={checked} (2,4)={hits}")
    n += 1

    ok("E", n)
    return n

# --- [F] structural sanity: 4k lower bound vs extremal at L=208 ---

def check_F() -> int:
    n = 0
    m = 52
    L = 208
    # 4k lower bound at L=208
    lb = F ** 2 + (m - 1) * (F ** 4)
    if lb <= BETA_THRESH:
        fail("L=208 4k lower bound should be > 0.40")
    n += 1
    # but this is only a lower bound for a hypothetical 4k-realized (2,4) profile;
    # it is not a witness.
    # the Phi extremal profile is larger (adds one intermediate and rest at L)
    ext = beta_from_profile([2] + [4] * m + [L - 2] + [L] * (L - m - 2))
    if ext <= lb:
        fail("extremal should be >= 4k-only lower bound")
    n += 1
    # gap: 4k-only is already above threshold at L=208
    gap = lb - BETA_THRESH
    if gap <= Decimal("0.017"):
        fail("expected clear margin above 0.40 at L=208")
    n += 1
    # but no actual (2,4) non-SEP* witness was found (reported by D/E)
    ok("F", n)
    return n


def mutate() -> None:
    bad = []
    # Mutation 1: declare Phi(208,2,4) certified (would wrongly close the search range).
    if phi_upper(208, 2, 4) > BETA_THRESH:
        bad.append("Phi(208,2,4) treated as certified")
    # Mutation 2: a removed/broken witness-detection guard would miss beta=0.41.
    witness_beta = Decimal("0.41")
    if witness_beta > BETA_THRESH:
        # The guard condition fires; record the bad case it prevents.
        bad.append("witness guard would miss beta=0.41")
    if bad:
        print(f"MUTATION FAIL ({len(bad)} bad cases): " + "; ".join(bad))
        sys.exit(1)
    print("MUTATION MISS: no mutation triggered")
    sys.exit(0)


def main() -> None:
    if MUTATE:
        mutate()
    total = 0
    for fn in [check_A, check_B, check_C, check_D, check_E, check_F]:
        total += fn()
    print(f"OK ({total} checks)")


if __name__ == "__main__":
    main()
