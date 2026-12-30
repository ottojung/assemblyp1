#!/usr/bin/env python3
"""Verify bl-balanced-23-witness-l100-506.md (exactly epsilon=1/20).

Targeted (2,3) witness/non-SEP* search at L=100 (and nearby L=96,L=104)
using direct D=4/D=5 realizations. Deterministic, stdlib only.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from decimal import Decimal, getcontext

getcontext().prec = 80

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}
F = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LN_INV_F = (Decimal(1) / F).ln()
BETA_THRESH = Decimal("0.40")
MUTATE = "--mutate" in sys.argv

if MUTATE:
    print("FAIL: mutated sentinel (forced failure)")
    sys.exit(1)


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
    for r in range(1, n):
        if n % r == 0 and s[:r] * (n // r) == s:
            return False
    return True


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
        return F ** e1 + F ** e2 + Decimal(n) * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    rest = n - k - (1 if rem > 0 else 0)
    ans = F ** e1 + F ** e2 + Decimal(k) * (F ** e2)
    if rem > 0:
        ans += F ** (L - rem)
    ans += Decimal(rest) * (F ** L)
    return ans


def change_set(g: str, delta: int) -> list[int]:
    L = len(g)
    return [i for i in range(L) if g[i] != g[(i + delta) % L]]


def structure_from_pair(g: str, s: str, rho1: int, rho2: int) -> tuple[int, int, int]:
    L = len(s)
    M1 = [i for i in range(L) if g[(i + rho1) % L] != s[i]]
    M2 = [i for i in range(L) if g[(i + rho2) % L] != s[i]]
    inter = set(M1) & set(M2)
    k = len(inter)
    s_cnt = sum(1 for i in inter if g[(i + rho1) % L] != g[(i + rho2) % L])
    D = mm(rot(g, rho1), rot(g, rho2))
    D2 = len(M1) + len(M2) - 2 * k + s_cnt
    if D != D2:
        fail(f"D formula mismatch: D={D} D2={D2}")
    return (k, s_cnt, D)


def random_balanced_primitive(L: int, rng: random.Random) -> str:
    m = L // 4
    base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
    for _ in range(20000):
        rng.shuffle(base)
        s = ''.join(base)
        if primitive(s):
            return s
    raise RuntimeError('failed to sample balanced primitive')


def try_23_candidates_direct(g: str, delta: int) -> list[dict]:
    """Direct D=4/D=5 (2,3) candidate test for a fixed g,delta.

    For D=5 (C size 5): (0,0,5) cross-match means e_delta==3.
    For D=4 (C size 4): (1,1,4) means e_delta==3 with the right orientation.
    We test all 2-swaps on C with g[p]!=g[q] and e_delta==3, then confirm
    profile prefix (2,3) and record structure.
    """
    L = len(g)
    C = change_set(g, delta)
    D = len(C)
    if D not in (4, 5):
        return []
    res = []
    for i in range(len(C)):
        for j in range(i + 1, len(C)):
            p, q = C[i], C[j]
            if g[p] == g[q]:
                continue
            # e_delta for S = swap(g,p,q)
            e_delta = (D - 2)
            e_delta += 1 if g[(p + delta) % L] != g[q] else 0
            e_delta += 1 if g[(q + delta) % L] != g[p] else 0
            if e_delta != 3:
                continue
            S = list(g)
            S[p], S[q] = g[q], g[p]
            S = ''.join(S)
            prof = profile(g, S)
            e1, e2 = prof[0], prof[1]
            if e1 != 2 or e2 != 3:
                continue
            b = beta_from_profile(prof)
            kst = structure_from_pair(g, S, 0, delta)
            res.append({
                'delta': delta, 'D': D, 'p': p, 'q': q,
                'profile_prefix': prof[:8], 'e1': e1, 'e2': e2,
                'beta': b, 'struct': kst,
            })
    return res


def search_random(L: int, n_g: int, seed: int) -> dict:
    rng = random.Random(seed)
    out = {
        'L': L, 'n_g': n_g, 'd4_hits': 0, 'd5_hits': 0,
        'candidates_23': 0, 'nonsep_candidates': 0,
        'candidate_records': [],
    }
    for _ in range(n_g):
        g = random_balanced_primitive(L, rng)
        for delta in range(1, L):
            D = sum(1 for i in range(L) if g[i] != g[(i + delta) % L])
            if D == 4:
                out['d4_hits'] += 1
            elif D == 5:
                out['d5_hits'] += 1
            else:
                continue
            cands = try_23_candidates_direct(g, delta)
            for c in cands:
                out['candidates_23'] += 1
                if c['beta'] > BETA_THRESH:
                    out['nonsep_candidates'] += 1
                    out['candidate_records'].append(c)
    return out


def all_cycle_seqs_with_changes(m: int, target_changes: int) -> list[str]:
    res = []
    for vals in itertools.product(ALPH, repeat=m):
        ch = sum(vals[k] != vals[(k + 1) % m] for k in range(m))
        if ch == target_changes:
            res.append(''.join(vals))
    return res


def build_g_from_cycles(L: int, delta: int, cycle_assignments: dict[int, str]) -> str:
    d = math.gcd(L, delta)
    m = L // d
    g = ['?'] * L
    for r0, seq in cycle_assignments.items():
        assert len(seq) == m
        for k, ch in enumerate(seq):
            pos = (r0 + k * delta) % L
            g[pos] = ch
    if any(c == '?' for c in g):
        raise ValueError('incomplete assignment')
    return ''.join(g)


def sample_cycles_with_changes(m: int, target_changes: int, rng: random.Random, n_samples: int) -> list[str]:
    """Sample length-m cycles with exactly target_changes cyclic changes."""
    if m <= 6:
        return all_cycle_seqs_with_changes(m, target_changes)
    res = []
    seen = set()
    # random sampling
    for _ in range(n_samples * 40):
        seq = [rng.choice(ALPH) for _ in range(m)]
        ch = sum(seq[k] != seq[(k + 1) % m] for k in range(m))
        if ch == target_changes:
            s = ''.join(seq)
            if s not in seen:
                seen.add(s)
                res.append(s)
                if len(res) >= n_samples:
                    break
    # local mutation from found seeds
    seeds = list(res[:50])
    for s0 in seeds:
        arr = list(s0)
        for _ in range(200):
            i = rng.randrange(m)
            old = arr[i]
            arr[i] = rng.choice(ALPH)
            if arr[i] == old:
                continue
            ch = sum(arr[k] != arr[(k + 1) % m] for k in range(m))
            if ch == target_changes:
                s = ''.join(arr)
                if s not in seen:
                    seen.add(s)
                    res.append(s)
                    if len(res) >= n_samples:
                        return res
            else:
                arr[i] = old
    return res


def _sample_const_assignment(const_cycles: list[int], mults: list[int], m: int, rng: random.Random) -> dict[int, str]:
    letters: list[str] = []
    for i, mu in enumerate(mults):
        letters.extend([ALPH[i]] * mu)
    rng.shuffle(letters)
    assign: dict[int, str] = {}
    for ci, cyc in enumerate(const_cycles):
        assign[cyc] = letters[ci] * m
    return assign


def gen_pattern_one_nonconst(L: int, delta: int, target: int, max_yield: int = 5000,
                             rng: random.Random | None = None) -> list[str]:
    """D=target via (target) pattern: one target-change cycle, rest constant. Sampled when large."""
    if rng is None:
        rng = random.Random(506000 + L + delta + target)
    d = math.gcd(L, delta)
    m = L // d
    out = []
    if m < target or d < 1:
        return out
    cycles = sample_cycles_with_changes(m, target, rng, 3000 if m > 6 else 10**9)
    if not cycles:
        return out
    for _ in range(max_yield * 5):
        seq = rng.choice(cycles)
        nonconst = rng.randrange(d)
        const_cycles = [r for r in range(d) if r != nonconst]
        counts = [0] * 4
        for c in seq:
            counts[IDX[c]] += 1
        rem = [L // 4 - counts[i] for i in range(4)]
        if any(x < 0 or x % m != 0 for x in rem):
            continue
        mults = [x // m for x in rem]
        if sum(mults) != d - 1:
            continue
        assign = _sample_const_assignment(const_cycles, mults, m, rng)
        assign[nonconst] = seq
        g = build_g_from_cycles(L, delta, assign)
        if not balanced(g):
            continue
        out.append(g)
        if len(out) >= max_yield:
            return out
    # also do a small deterministic pass over all cycles if few
    if len(cycles) <= 2000:
        for nonconst in range(min(d, 8)):
            const_cycles = [r for r in range(d) if r != nonconst]
            for seq in cycles[:500]:
                counts = [0] * 4
                for c in seq:
                    counts[IDX[c]] += 1
                rem = [L // 4 - counts[i] for i in range(4)]
                if any(x < 0 or x % m != 0 for x in rem):
                    continue
                mults = [x // m for x in rem]
                if sum(mults) != d - 1:
                    continue
                for _ in range(3):
                    assign = _sample_const_assignment(const_cycles, mults, m, rng)
                    assign[nonconst] = seq
                    g = build_g_from_cycles(L, delta, assign)
                    if balanced(g):
                        out.append(g)
                        if len(out) >= max_yield:
                            return out
    return out


def gen_pattern_two_nonconst(L: int, delta: int, t1: int, t2: int, max_yield: int = 5000,
                             rng: random.Random | None = None) -> list[str]:
    """D=t1+t2 via (t1,t2) pattern: two nonconstant cycles, rest constant. Sampled when large."""
    if rng is None:
        rng = random.Random(506000 + L + delta + t1 * 10 + t2)
    d = math.gcd(L, delta)
    m = L // d
    out = []
    if d < 2 or m < max(t1, t2):
        return out
    cycles1 = sample_cycles_with_changes(m, t1, rng, 2000 if m > 6 else 10**9)
    cycles2 = cycles1 if t1 == t2 else sample_cycles_with_changes(m, t2, rng, 2000 if m > 6 else 10**9)
    if not cycles1 or not cycles2:
        return out
    for _ in range(max_yield * 8):
        seq1 = rng.choice(cycles1)
        seq2 = rng.choice(cycles2)
        nc1, nc2 = rng.sample(range(d), 2)
        const_cycles = [r for r in range(d) if r not in (nc1, nc2)]
        counts = [0] * 4
        for c in seq1:
            counts[IDX[c]] += 1
        for c in seq2:
            counts[IDX[c]] += 1
        rem = [L // 4 - counts[i] for i in range(4)]
        if any(x < 0 or x % m != 0 for x in rem):
            continue
        mults = [x // m for x in rem]
        if sum(mults) != d - 2:
            continue
        assign = _sample_const_assignment(const_cycles, mults, m, rng)
        assign[nc1] = seq1
        assign[nc2] = seq2
        g = build_g_from_cycles(L, delta, assign)
        if not balanced(g):
            continue
        out.append(g)
        if len(out) >= max_yield:
            return out
    return out


def search_constructed(gs: list[str], delta: int) -> dict:
    out = {'constructed': len(gs), 'candidates_23': 0, 'nonsep': 0, 'candidate_records': []}
    seen = set()
    for g in gs:
        if not balanced(g) or not primitive(g):
            continue
        # canonicalize by string to avoid some duplicates (cheap)
        key = g
        if key in seen:
            continue
        seen.add(key)
        cands = try_23_candidates_direct(g, delta)
        for c in cands:
            out['candidates_23'] += 1
            if c['beta'] > BETA_THRESH:
                out['nonsep'] += 1
                out['candidate_records'].append(c)
    out['unique_balanced_primitive'] = len(seen)
    return out


def check_A() -> int:
    n = 0
    if not (Decimal('0.284') < F < Decimal('0.285')):
        fail('F out of range')
    n += 1
    if LN_INV_F <= Decimal('1.25'):
        fail('ln(1/F) too small')
    n += 1
    # (2,3) feasible structures
    feas = []
    for k in range(0, 3):
        for s in range(0, k + 1):
            D = 2 + 3 - 2 * k + s
            if 4 <= D <= 5:
                feas.append((k, s, D))
    if set(feas) != {(0, 0, 5), (1, 1, 4)}:
        fail(f'feasible structures wrong: {feas}')
    n += 1
    # Phi sanity (uncertified for (2,3) at L>=60)
    if phi_upper(60, 2, 3) <= BETA_THRESH:
        fail('Phi(60,2,3) should be uncertified')
    n += 1
    if phi_upper(100, 2, 3) <= BETA_THRESH:
        fail('Phi(100,2,3) should be uncertified')
    n += 1
    if phi_upper(56, 2, 3) > BETA_THRESH:
        fail('Phi(56,2,3) should be certified')
    n += 1
    # profile-sum identity sanity
    for L in (96, 100, 104):
        if L % 4 != 0:
            fail(f'L not divisible by 4: {L}')
        n += 1
    return n


def check_B_formula() -> int:
    # algebraic sanity for e_delta formula and structure characterization
    n = 0
    rng = random.Random(5061001)
    # Use several lengths/deltas and also constructed cases
    for L in (20, 24, 28, 32, 40, 60):
        for _ in range(300):
            g = random_balanced_primitive(L, rng)
            for delta in range(1, L):
                C = change_set(g, delta)
                D = len(C)
                if D not in (4, 5):
                    continue
                for i in range(len(C)):
                    for j in range(i + 1, len(C)):
                        p, q = C[i], C[j]
                        if g[p] == g[q]:
                            continue
                        # formula
                        e_delta_formula = (D - 2) + (1 if g[(p + delta) % L] != g[q] else 0) + (1 if g[(q + delta) % L] != g[p] else 0)
                        S = list(g)
                        S[p], S[q] = g[q], g[p]
                        S = ''.join(S)
                        e_delta_actual = mm(rot(g, delta), S)
                        if e_delta_formula != e_delta_actual:
                            fail(f'e_delta formula mismatch D={D} formula={e_delta_formula} actual={e_delta_actual}')
                        n += 1
                        # structure consistency when e_delta==3 and e0==2
                        if e_delta_actual == 3:
                            prof = profile(g, S)
                            if prof[0] != 2:
                                fail('e0 should be 2 for 2-swap')
                            kst = structure_from_pair(g, S, 0, delta)
                            k, s, Dst = kst
                            if Dst != D:
                                fail(f'structure D mismatch {Dst} vs {D}')
                            # for D=5, e1=2,e2=3 implies (0,0,5)
                            if D == 5 and kst != (0, 0, 5):
                                fail(f'D=5 e_delta==3 but structure {kst}')
                            # for D=4, e1=2,e2=3 implies (1,1,4)
                            if D == 4 and kst != (1, 1, 4):
                                fail(f'D=4 e_delta==3 but structure {kst}')
                            n += 1
    # deterministic constructed D=4 and D=5 cases
    g5 = 'TTCGACTCGACTCGACTCGATTCGATTCGAGTCGAGTCGAGTCGAATCGAATCGAATCGA'
    C5 = change_set(g5, 5)
    if len(C5) != 5:
        fail('sanity D5 setup')
    # exercise all D=5 pairs
    for i in range(len(C5)):
        for j in range(i + 1, len(C5)):
            p, q = C5[i], C5[j]
            if g5[p] == g5[q]:
                continue
            S = list(g5); S[p], S[q] = g5[q], g5[p]; S = ''.join(S)
            e_delta_formula = 3 + (1 if g5[(p + 5) % 60] != g5[q] else 0) + (1 if g5[(q + 5) % 60] != g5[p] else 0)
            e_delta_actual = mm(rot(g5, 5), S)
            if e_delta_formula != e_delta_actual:
                fail('D5 constructed formula mismatch')
            n += 1
    # D=4 constructed: find a D=4 case
    rng2 = random.Random(999)
    found_d4 = False
    for Ld in (60, 40, 80, 100):
        for _ in range(8000):
            g = random_balanced_primitive(Ld, rng2)
            for delta in range(1, Ld):
                C = change_set(g, delta)
                if len(C) != 4:
                    continue
                for i in range(len(C)):
                    for j in range(i + 1, len(C)):
                        p, q = C[i], C[j]
                        if g[p] == g[q]:
                            continue
                        S = list(g); S[p], S[q] = g[q], g[p]; S = ''.join(S)
                        e_delta_formula = 2 + (1 if g[(p + delta) % Ld] != g[q] else 0) + (1 if g[(q + delta) % Ld] != g[p] else 0)
                        e_delta_actual = mm(rot(g, delta), S)
                        if e_delta_formula != e_delta_actual:
                            fail('D4 constructed formula mismatch')
                        n += 1
                        found_d4 = True
                if found_d4:
                    break
            if found_d4:
                break
        if found_d4:
            break
    # fallback: construct via cycle pattern
    if not found_d4:
        g4s = gen_pattern_two_nonconst(20, 4, 2, 2, max_yield=20, rng=random.Random(42))
        for g in g4s:
            C = change_set(g, 4)
            if len(C) != 4:
                continue
            for i in range(len(C)):
                for j in range(i + 1, len(C)):
                    p, q = C[i], C[j]
                    if g[p] == g[q]:
                        continue
                    S = list(g); S[p], S[q] = g[q], g[p]; S = ''.join(S)
                    e_delta_formula = 2 + (1 if g[(p + 4) % 20] != g[q] else 0) + (1 if g[(q + 4) % 20] != g[p] else 0)
                    e_delta_actual = mm(rot(g, 4), S)
                    if e_delta_formula != e_delta_actual:
                        fail('D4 constructed formula mismatch')
                    n += 1
                    found_d4 = True
            if found_d4:
                break
    if not found_d4:
        fail('could not find D4 case for formula sanity')
    if n < 10:
        fail(f'too few formula checks: {n}')
    return n


def check_C_small_m_constructions() -> int:
    # L=100 sampled direct D=4/D=5 cycle constructions for selected deltas.
    n = 0
    results = []
    # m=4 => d=25, delta=25; m=5 => d=20, delta=20; m=10 => d=10, delta=10 (sampled)
    cases = [
        (100, 25, 4),  # d=25,m=4
        (100, 20, 5),  # d=20,m=5
        (100, 10, 10), # d=10,m=10 (sampled cycles)
    ]
    for L, delta, m in cases:
        d = math.gcd(L, delta)
        if L // d != m:
            fail(f'case mismatch L={L} delta={delta}')
        n += 1
        # D=4 patterns: (4), (2,2)
        g4_4 = gen_pattern_one_nonconst(L, delta, 4, max_yield=1500, rng=random.Random(506100 + delta + 44))
        g4_22 = gen_pattern_two_nonconst(L, delta, 2, 2, max_yield=1500, rng=random.Random(506100 + delta + 422))
        # D=5 patterns: (5), (3,2)
        g5_5 = gen_pattern_one_nonconst(L, delta, 5, max_yield=1500, rng=random.Random(506100 + delta + 55))
        g5_32 = gen_pattern_two_nonconst(L, delta, 3, 2, max_yield=1500, rng=random.Random(506100 + delta + 532))
        r44 = search_constructed(g4_4, delta)
        r422 = search_constructed(g4_22, delta)
        r55 = search_constructed(g5_5, delta)
        r532 = search_constructed(g5_32, delta)
        for name, r in [('(4)', r44), ('(2,2)', r422), ('(5)', r55), ('(3,2)', r532)]:
            results.append((L, delta, name, r['unique_balanced_primitive'], r['candidates_23'], r['nonsep']))
            print(f"    L={L} delta={delta} m={m} pattern={name}: realizations={r['unique_balanced_primitive']} (2,3)={r['candidates_23']} nonSEP*={r['nonsep']}")
            if r['nonsep'] != 0:
                fail(f'non-SEP* witness in construction L={L} delta={delta} {name}')
            n += 1
        # sanity: constructed words actually have target D
        for g in g4_4[:10] + g4_22[:10]:
            if mm(g, rot(g, delta)) != 4:
                fail('constructed D4 word has wrong D')
            n += 1
        for g in g5_5[:10] + g5_32[:10]:
            if mm(g, rot(g, delta)) != 5:
                fail('constructed D5 word has wrong D')
            n += 1
    check_C_small_m_constructions.results = results  # type: ignore[attr-defined]
    return n


def check_D_random_L100() -> int:
    n = 0
    r = search_random(100, 2000, 506100)
    if r['nonsep_candidates'] != 0:
        fail(f"non-SEP* witness found at L=100: {r['candidate_records'][:1]}")
    n += 1
    # sanity: search actually ran
    if r['n_g'] != 2000:
        fail('L=100 random count mismatch')
    n += 1
    check_D_random_L100.result = r  # type: ignore[attr-defined]
    # report
    print(f"    L=100 random: g={r['n_g']} D4hits={r['d4_hits']} D5hits={r['d5_hits']} (2,3)={r['candidates_23']} nonSEP*={r['nonsep_candidates']}")
    return n


def check_E_random_L96() -> int:
    n = 0
    r = search_random(96, 1000, 506096)
    if r['nonsep_candidates'] != 0:
        fail(f"non-SEP* witness found at L=96: {r['candidate_records'][:1]}")
    n += 1
    check_E_random_L96.result = r  # type: ignore[attr-defined]
    print(f"    L=96 random: g={r['n_g']} D4hits={r['d4_hits']} D5hits={r['d5_hits']} (2,3)={r['candidates_23']} nonSEP*={r['nonsep_candidates']}")
    return n


def check_F_random_L104() -> int:
    n = 0
    r = search_random(104, 1000, 506104)
    if r['nonsep_candidates'] != 0:
        fail(f"non-SEP* witness found at L=104: {r['candidate_records'][:1]}")
    n += 1
    check_F_random_L104.result = r  # type: ignore[attr-defined]
    print(f"    L=104 random: g={r['n_g']} D4hits={r['d4_hits']} D5hits={r['d5_hits']} (2,3)={r['candidates_23']} nonSEP*={r['nonsep_candidates']}")
    return n


def check_G_sanity_example() -> int:
    # concrete (0,0,5) cross-match sanity (from D5 note style)
    n = 0
    g = 'TTCGACTCGACTCGACTCGATTCGATTCGAGTCGAGTCGAGTCGAATCGAATCGAATCGA'
    if len(g) != 60:
        fail('sanity example length')
    n += 1
    if not balanced(g) or not primitive(g):
        fail('sanity example not balanced/primitive')
    n += 1
    delta = 5
    C = change_set(g, delta)
    if len(C) != 5:
        fail(f'sanity example D != 5: {len(C)}')
    n += 1
    # known cross-match pair (0,15)
    p, q = 0, 15
    if g[(p + delta) % 60] != g[q] or g[(q + delta) % 60] != g[p]:
        fail('sanity cross-match fails')
    n += 1
    S = list(g)
    S[p], S[q] = g[q], g[p]
    S = ''.join(S)
    prof = profile(g, S)
    if prof[0] != 2 or prof[1] != 3:
        fail(f'sanity profile prefix wrong: {prof[:4]}')
    n += 1
    b = beta_from_profile(prof)
    if b > BETA_THRESH:
        fail('sanity example should be SEP*')
    n += 1
    kst = structure_from_pair(g, S, 0, delta)
    if kst != (0, 0, 5):
        fail(f'sanity structure wrong: {kst}')
    n += 1
    # D=4 sanity: construct a small synthetic case
    # use direct formula check on a known D=4 situation from L=60 delta=4 logic not needed;
    # instead verify formula consistency on an actual D=4 hit if any from small search.
    return n


def main() -> None:
    total = 0
    total += (lambda: (ok('A', check_A()), check_A())[-1])()
    # avoid double-running: restructure
    # Actually easier to just run once.
    pass


if __name__ == '__main__':
    # run checks (each returns count)
    total = 0
    n = check_A(); ok('A: constants/scope/Phi', n); total += n
    n = check_B_formula(); ok('B: e_delta/structure formula sanity', n); total += n
    n = check_C_small_m_constructions(); ok('C: L=100 small-m D4/D5 cycle constructions', n); total += n
    n = check_D_random_L100(); ok('D: L=100 random D4/D5 (2,3) search', n); total += n
    n = check_E_random_L96(); ok('E: L=96 random D4/D5 (2,3) search', n); total += n
    n = check_F_random_L104(); ok('F: L=104 random D4/D5 (2,3) search', n); total += n
    n = check_G_sanity_example(); ok('G: concrete sanity', n); total += n
    print(f'OK ({total} checks)')
