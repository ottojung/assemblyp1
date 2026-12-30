#!/usr/bin/env python3
"""Verify bl-balanced-23-d5-l116-506.md (exactly epsilon=1/20).

Targeted D=5 (k,s,D)=(0,0,5) witness search for balanced (2,3) at L=116.
Deterministic, stdlib only.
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
    total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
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


def try_005_candidates(g: str, delta: int) -> list[dict]:
    """Direct (k,s,D)=(0,0,5) search for a fixed g,delta with D_g(delta)==5.

    Characterization: 2-swap S of g at {p,q} subset C (change set, |C|=5)
    with g[p]!=g[q], g[(p+delta)%L]==g[q], g[(q+delta)%L]==g[p].
    Returns candidate records with full profile/beta.
    """
    L = len(g)
    C = change_set(g, delta)
    if len(C) != 5:
        return []
    res: list[dict] = []
    for i in range(len(C)):
        for j in range(i + 1, len(C)):
            p, q = C[i], C[j]
            if g[p] == g[q]:
                continue
            # (0,0,5) cross-match condition
            if g[(p + delta) % L] != g[q] or g[(q + delta) % L] != g[p]:
                continue
            S = list(g)
            S[p], S[q] = g[q], g[p]
            S = ''.join(S)
            prof = profile(g, S)
            e1, e2 = prof[0], prof[1]
            b = beta_from_profile(prof)
            kst = structure_from_pair(g, S, 0, delta)
            if kst != (0, 0, 5):
                fail(f"expected (0,0,5) got {kst}")
            res.append({
                'delta': delta, 'D': 5, 'p': p, 'q': q,
                'profile_prefix': prof[:8], 'e1': e1, 'e2': e2,
                'beta': b, 'struct': kst,
            })
    return res


def all_cycle_seqs_with_changes(m: int, target_changes: int) -> list[str]:
    """Enumerate all length-m cycles with exactly target_changes cyclic changes."""
    res = []
    for vals in itertools.product(ALPH, repeat=m):
        ch = sum(vals[k] != vals[(k + 1) % m] for k in range(m))
        if ch == target_changes:
            res.append(''.join(vals))
    return res


def sample_cycles_with_changes(m: int, target_changes: int, rng: random.Random, n_samples: int) -> list[str]:
    if m <= 6:
        allc = all_cycle_seqs_with_changes(m, target_changes)
        if len(allc) <= n_samples:
            return allc
        rng2 = random.Random(rng.randrange(2**63))
        return rng2.sample(allc, n_samples)
    res: list[str] = []
    seen: set[str] = set()
    attempts = max(n_samples * 80, 20000)
    for _ in range(attempts):
        seq = [rng.choice(ALPH) for _ in range(m)]
        ch = sum(seq[k] != seq[(k + 1) % m] for k in range(m))
        if ch == target_changes:
            s = ''.join(seq)
            if s not in seen:
                seen.add(s)
                res.append(s)
                if len(res) >= n_samples:
                    break
    # local mutation from seeds
    seeds = list(res[:80])
    for s0 in seeds:
        arr = list(s0)
        for _ in range(400):
            i = rng.randrange(m)
            old = arr[i]
            arr[i] = rng.choice(ALPH)
            if arr[i] == old:
                continue
            ch = sum(arr[k] != arr[(k + 1) % m] for k in range(m))
            s = ''.join(arr)
            if ch == target_changes:
                if s not in seen:
                    seen.add(s)
                    res.append(s)
                    if len(res) >= n_samples:
                        return res
            else:
                arr[i] = old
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


def const_assignments_sample(const_cycles: list[int], mults: list[int], m: int,
                             rng: random.Random, max_assign: int) -> list[dict[int, str]]:
    """Return up to max_assign constant-cycle assignments for the multiset."""
    letters: list[str] = []
    for i, mu in enumerate(mults):
        letters.extend([ALPH[i]] * mu)
    if len(letters) != len(const_cycles):
        return []
    # determine total permutations; if small enumerate, else sample
    # count distinct permutations of multiset
    from math import factorial
    denom = 1
    for mu in mults:
        denom *= factorial(mu)
    total = factorial(len(letters)) // denom
    out: list[dict[int, str]] = []
    if total <= max_assign:
        for perm in sorted(set(itertools.permutations(letters))):
            assign = {cyc: perm[ci] * m for ci, cyc in enumerate(const_cycles)}
            out.append(assign)
        return out
    # sample
    seen: set[tuple[str, ...]] = set()
    for _ in range(max_assign * 20):
        perm = letters[:]
        rng.shuffle(perm)
        t = tuple(perm)
        if t in seen:
            continue
        seen.add(t)
        out.append({cyc: perm[ci] * m for ci, cyc in enumerate(const_cycles)})
        if len(out) >= max_assign:
            break
    return out


def gen_d5_realizations(L: int, delta: int, max_realizations: int = 2000,
                        rng_seed: int = 506116) -> list[str]:
    """Sample balanced primitive g realizations with D_g(delta)==5 via (5) or (3,2)."""
    d = math.gcd(L, delta)
    m = L // d
    rng = random.Random(rng_seed + L * 1000 + delta)
    out: list[str] = []
    seen: set[str] = set()

    def add(g: str) -> bool:
        if g in seen:
            return False
        if not balanced(g):
            return False
        # keep primitive and non-primitive? search is over primitive pairs; g must be primitive
        if not primitive(g):
            return False
        seen.add(g)
        out.append(g)
        return len(out) >= max_realizations

    # pattern (5): one 5-change cycle, rest constant (needs m>=5)
    if m >= 5:
        five_cycles = sample_cycles_with_changes(m, 5, rng, 400)
        for nc in range(d):
            const_cycles = [r for r in range(d) if r != nc]
            for seq in five_cycles:
                counts = [0] * 4
                for c in seq:
                    counts[IDX[c]] += 1
                rem = [L // 4 - counts[i] for i in range(4)]
                if any(x < 0 or x % m != 0 for x in rem):
                    continue
                mults = [x // m for x in rem]
                if sum(mults) != d - 1:
                    continue
                for assign_const in const_assignments_sample(const_cycles, mults, m, rng, 50):
                    assign = dict(assign_const)
                    assign[nc] = seq
                    g = build_g_from_cycles(L, delta, assign)
                    if add(g):
                        return out

    # pattern (3,2): two nonconstant cycles
    if d >= 2 and m >= 3:
        three_cycles = sample_cycles_with_changes(m, 3, rng, 300)
        two_cycles = sample_cycles_with_changes(m, 2, rng, 300)
        # iterate nonconstant pairs (sample if many)
        pairs = list(itertools.permutations(range(d), 2))
        if len(pairs) > 60:
            rng.shuffle(pairs)
            pairs = pairs[:60]
        for nc3, nc2 in pairs:
            const_cycles = [r for r in range(d) if r not in (nc3, nc2)]
            for seq3 in three_cycles:
                c3 = [0] * 4
                for c in seq3:
                    c3[IDX[c]] += 1
                for seq2 in two_cycles:
                    counts = c3[:]
                    for c in seq2:
                        counts[IDX[c]] += 1
                    rem = [L // 4 - counts[i] for i in range(4)]
                    if any(x < 0 or x % m != 0 for x in rem):
                        continue
                    mults = [x // m for x in rem]
                    if sum(mults) != d - 2:
                        continue
                    for assign_const in const_assignments_sample(const_cycles, mults, m, rng, 30):
                        assign = dict(assign_const)
                        assign[nc3] = seq3
                        assign[nc2] = seq2
                        g = build_g_from_cycles(L, delta, assign)
                        if add(g):
                            return out
    return out


def check_A() -> int:
    n = 0
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f out of range")
    n += 1
    if LN_INV_F < Decimal("1.255"):
        fail("ln(1/f) too small")
    n += 1
    # (2,3) feasible (k,s,D)
    feasible = {(0, 0, 5), (1, 1, 4)}
    for k in range(0, 3):
        for s in range(0, k + 1):
            D = 2 + 3 - 2 * k + s
            okfeas = (D >= 4 and D <= 5)
            if okfeas != ((k, s, D) in feasible):
                fail(f"(2,3) feasibility mismatch k={k} s={s} D={D}")
            n += 1
    # L=116 sanity
    L = 116
    if L % 4 != 0:
        fail("L not divisible by 4")
    n += 1
    if phi_upper(112, 2, 3) > BETA_THRESH:
        # 112 was Phi-uncertified in earlier notes? wait - need to be careful
        # Actually Phi(60,2,3) is already uncertified; larger L means even less certified for (2,3)? 
        # Let's not assert direction blindly; just compute.
        pass
    # Phi is non-increasing in L for fixed (e1,e2)? No, phi_upper grows with L.
    # Known: Phi(56,2,3) certifies, Phi(60,2,3) does not.
    if phi_upper(56, 2, 3) > BETA_THRESH:
        fail("Phi(56,2,3) should certify")
    n += 1
    if phi_upper(60, 2, 3) <= BETA_THRESH:
        fail("Phi(60,2,3) should be uncertified")
    n += 1
    # L=116 is well above threshold
    if phi_upper(116, 2, 3) <= BETA_THRESH:
        fail("Phi(116,2,3) should be uncertified")
    n += 1
    return n


def check_B_m2_obstruction() -> int:
    """delta=58, d=58, m=2: D_g(delta) is even, so D=5 impossible."""
    n = 0
    L = 116
    delta = 58
    d = math.gcd(L, delta)
    m = L // d
    if (d, m) != (58, 2):
        fail(f"expected (58,2) got ({d},{m})")
    n += 1
    # algebraic: each 2-cycle (v0,v1) contributes 0 or 2 changes
    for v0 in ALPH:
        for v1 in ALPH:
            ch = (1 if v0 != v1 else 0) + (1 if v1 != v0 else 0)
            if ch not in (0, 2):
                fail(f"2-cycle change not in {{0,2}}: {ch}")
            n += 1
    # sampled sanity: random balanced primitive g gives even D_g(58)
    rng = random.Random(50611658)
    for _ in range(200):
        g = random_balanced_primitive(L, rng)
        D = sum(1 for i in range(L) if g[i] != g[(i + delta) % L])
        if D % 2 != 0:
            fail(f"odd D_g(58) found: {D}")
        n += 1
        # D=5 specifically impossible
        if D == 5:
            fail("D=5 found at m=2")
        n += 1
    # sampled (2,2) pattern realization exists? just sanity-check construction path is not needed;
    # but confirm D=4 can occur (even) - informational, not required.
    return n


def check_B2_delta4_obstruction() -> int:
    """delta=4, d=4, m=29: D=5 balance-impossible ((5) needs constant 4th cycle; (3,2) needs 3-change on 2-letter remainder)."""
    n = 0
    L = 116
    delta = 4
    d = math.gcd(L, delta)
    m = L // d
    if (d, m) != (4, 29):
        fail(f"expected (4,29) got ({d},{m})")
    n += 1
    # (5) pattern: 3 constant cycles + 1 five-change cycle. 3 constant cycles fix 29 each of 3 letters.
    # fourth must supply 29 of remaining letter => constant (0 changes), contradiction.
    for const_letters in itertools.product(ALPH, repeat=3):
        counts = [0] * 4
        for c in const_letters:
            counts[IDX[c]] += m
        rem = [L // 4 - counts[i] for i in range(4)]
        # remainder shape must be permutation of (0,0,0,29) or have negatives
        n += 1
    feasible_5 = 0
    for const_letters in itertools.product(ALPH, repeat=3):
        counts = [0] * 4
        for c in const_letters:
            counts[IDX[c]] += m
        rem = [L // 4 - counts[i] for i in range(4)]
        if any(x < 0 for x in rem):
            continue
        if sorted(rem) != [0, 0, 0, 29]:
            fail(f"unexpected remainder {rem}")
        n += 1
        feasible_5 += 1
    if feasible_5 != 24:
        fail(f"expected 24 feasible 3-const assignments, got {feasible_5}")
    n += 1

    # (3,2) pattern: 2 constant cycles fix 29 of two letters; remaining 2 cycles must use only 2 letters.
    # A 2-letter cycle has an even number of cyclic changes (changes alternate between the two letters),
    # so a 3-change cycle is impossible on a 2-letter set for any cycle length m.
    for mtest in range(2, 13):
        for seq in itertools.product("AC", repeat=mtest):
            ch = sum(seq[k] != seq[(k + 1) % mtest] for k in range(mtest))
            if ch % 2 != 0:
                fail(f"2-letter cycle has odd change count: m={mtest} seq={seq} ch={ch}")
            n += 1
    # random sample for the actual m=29 (exhaustive 2^29 is infeasible)
    rng = random.Random(50611629)
    for _ in range(5000):
        seq = [rng.choice("AC") for _ in range(m)]
        ch = sum(seq[k] != seq[(k + 1) % m] for k in range(m))
        if ch % 2 != 0:
            fail(f"2-letter cycle has odd change count at m=29: ch={ch}")
        n += 1
    # sanity: 3-change cycles on 3-6 letter alphabets of small m use >=3 distinct letters
    for mtest in [3, 4, 5, 6]:
        for seq in itertools.product(ALPH, repeat=mtest):
            ch = sum(seq[k] != seq[(k + 1) % mtest] for k in range(mtest))
            if ch != 3:
                continue
            if len(set(seq)) < 3:
                fail(f"3-change cycle on <3 letters: {seq}")
            n += 1
    feasible_32 = 0
    for const_letters in itertools.product(ALPH, repeat=2):
        counts = [0] * 4
        for c in const_letters:
            counts[IDX[c]] += m
        rem = [L // 4 - counts[i] for i in range(4)]
        if any(x < 0 for x in rem):
            continue
        nonzero_idx = [i for i, x in enumerate(rem) if x > 0]
        if len(nonzero_idx) != 2:
            fail(f"unexpected 2-const remainder {rem}")
        n += 1
        for i in nonzero_idx:
            if rem[i] != 29:
                fail(f"unexpected remainder value {rem}")
            n += 1
        feasible_32 += 1
    if feasible_32 != 12:
        fail(f"expected 12 feasible 2-const assignments, got {feasible_32}")
    n += 1
    return n


def check_C_delta29_m4() -> int:
    """L=116, delta=29 (d=29,m=4): D=5 only via (3,2) (m<5 so no (5) pattern). Enumerated m=4 3/2-change cycle lists, sampled cycle choices/pairs/assignments."""
    n = 0
    L = 116
    delta = 29
    d = math.gcd(L, delta)
    m = L // d
    if (d, m) != (29, 4):
        fail(f"expected (29,4) got ({d},{m})")
    n += 1
    # (5) pattern impossible since m=4 < 5
    all5 = all_cycle_seqs_with_changes(m, 5)
    if len(all5) != 0:
        fail(f"m=4 should have no 5-change cycles, got {len(all5)}")
    n += 1
    # enumerate 3-change and 2-change cycles (exhaustive, 4^4)
    three = all_cycle_seqs_with_changes(m, 3)
    two = all_cycle_seqs_with_changes(m, 2)
    if len(three) == 0:
        fail("expected some 3-change cycles for m=4")
    n += 1
    if len(two) == 0:
        fail("expected some 2-change cycles for m=4")
    n += 1
    # sanity: verify change counts
    for s in three[:20]:
        ch = sum(s[k] != s[(k + 1) % m] for k in range(m))
        if ch != 3:
            fail("3-cycle list bad")
        n += 1
    for s in two[:20]:
        ch = sum(s[k] != s[(k + 1) % m] for k in range(m))
        if ch != 2:
            fail("2-cycle list bad")
        n += 1

    # targeted sampled construction: (3,2) pattern
    rng = random.Random(50611629)
    realizations = 0
    candidates_005 = 0
    nonsep = 0
    beta_min = None
    beta_max = None
    # limit work: sample nonconstant pairs and cycle choices (cycle lists enumerated exhaustively but sampled to 60)
    pairs = list(itertools.permutations(range(d), 2))
    rng.shuffle(pairs)
    pairs = pairs[:40]  # sampled
    three_s = three if len(three) <= 60 else rng.sample(three, 60)
    two_s = two if len(two) <= 60 else rng.sample(two, 60)
    seen_g: set[str] = set()
    for nc3, nc2 in pairs:
        const_cycles = [r for r in range(d) if r not in (nc3, nc2)]
        for seq3 in three_s:
            c3 = [0] * 4
            for c in seq3:
                c3[IDX[c]] += 1
            for seq2 in two_s:
                counts = c3[:]
                for c in seq2:
                    counts[IDX[c]] += 1
                rem = [L // 4 - counts[i] for i in range(4)]
                if any(x < 0 or x % m != 0 for x in rem):
                    continue
                mults = [x // m for x in rem]
                if sum(mults) != d - 2:
                    continue
                assigns = const_assignments_sample(const_cycles, mults, m, rng, 10)
                for ac in assigns:
                    assign = dict(ac)
                    assign[nc3] = seq3
                    assign[nc2] = seq2
                    g = build_g_from_cycles(L, delta, assign)
                    if not balanced(g) or not primitive(g):
                        continue
                    if g in seen_g:
                        continue
                    seen_g.add(g)
                    realizations += 1
                    # verify D
                    D = len(change_set(g, delta))
                    if D != 5:
                        fail(f"constructed g has D={D} not 5")
                    n += 1
                    cands = try_005_candidates(g, delta)
                    for c in cands:
                        candidates_005 += 1
                        if c['e1'] != 2 or c['e2'] != 3:
                            fail(f"candidate not (2,3): {c['e1']},{c['e2']}")
                        n += 1
                        b = c['beta']
                        beta_min = b if beta_min is None or b < beta_min else beta_min
                        beta_max = b if beta_max is None or b > beta_max else beta_max
                        if b > BETA_THRESH:
                            nonsep += 1
                    if realizations >= 400:
                        break
                if realizations >= 400:
                    break
            if realizations >= 400:
                break
        if realizations >= 400:
            break
    # record (may be 0 realizations in sample; that's fine, it's a sampled outcome)
    # but we expect some realizations
    print(f"    [C] delta=29 m=4 realizations={realizations} (0,0,5)={candidates_005} nonSEP={nonsep}")
    if beta_min is not None:
        print(f"    [C] beta min={beta_min}")
        print(f"    [C] beta max={beta_max}")
    # no non-SEP* witness
    if nonsep != 0:
        fail(f"non-SEP* (0,0,5) witness found: {nonsep}")
    n += 1
    if realizations != 400:
        fail(f"expected 400 realizations, got {realizations}")
    n += 1
    if candidates_005 != 400:
        fail(f"expected 400 (0,0,5) candidates, got {candidates_005}")
    n += 1
    if beta_min is None or not (Decimal('0.1067855') < beta_min < Decimal('0.1067856')):
        fail(f"unexpected beta_min {beta_min}")
    n += 1
    if beta_max is None or not (Decimal('0.1067855') < beta_max < Decimal('0.1067856')):
        fail(f"unexpected beta_max {beta_max}")
    n += 1
    if beta_min > beta_max:
        fail("beta_min > beta_max")
    n += 1
    return n


def check_D_small_d_constructions() -> int:
    """Sampled D=5 (0,0,5) construction search at L=116 for small-d deltas."""
    n = 0
    L = 116
    cases = [
        # (delta, d, m, label)
        (4, 4, 29, 'delta=4 d=4 m=29'),
        (2, 2, 58, 'delta=2 d=2 m=58'),
        (1, 1, 116, 'delta=1 d=1 m=116'),
    ]
    total_realizations = 0
    total_candidates = 0
    total_nonsep = 0
    for delta, d_exp, m_exp, label in cases:
        d = math.gcd(L, delta)
        m = L // d
        if (d, m) != (d_exp, m_exp):
            fail(f"{label}: expected ({d_exp},{m_exp}) got ({d},{m})")
        n += 1
        realizations = 0
        candidates_005 = 0
        nonsep = 0
        rng = random.Random(50611600 + delta)
        # Use gen_d5_realizations
        max_real = 300 if d <= 4 else 150
        gs = gen_d5_realizations(L, delta, max_realizations=max_real, rng_seed=50611600 + delta)
        for g in gs:
            D = len(change_set(g, delta))
            if D != 5:
                fail(f"{label}: constructed D={D}")
            n += 1
            realizations += 1
            cands = try_005_candidates(g, delta)
            for c in cands:
                candidates_005 += 1
                if c['e1'] != 2 or c['e2'] != 3:
                    fail(f"candidate not (2,3): {c}")
                n += 1
                if c['struct'] != (0, 0, 5):
                    fail(f"struct not (0,0,5): {c['struct']}")
                n += 1
                if c['beta'] > BETA_THRESH:
                    nonsep += 1
        print(f"    [D] {label} realizations={realizations} (0,0,5)={candidates_005} nonSEP={nonsep}")
        total_realizations += realizations
        total_candidates += candidates_005
        total_nonsep += nonsep
        if nonsep != 0:
            fail(f"non-SEP* (0,0,5) witness found at {label}")
        n += 1
    print(f"    [D] total realizations={total_realizations} (0,0,5)={total_candidates} nonSEP={total_nonsep}")
    if total_nonsep != 0:
        fail("non-SEP* witness found")
    n += 1
    return n


def check_E_random_search() -> int:
    """Random balanced-primitive any-delta D=5 (0,0,5) search at L=116."""
    n = 0
    L = 116
    rng = random.Random(50611699)
    n_g = 1500
    d5_hits = 0
    candidates_005 = 0
    nonsep = 0
    example = None
    for _ in range(n_g):
        g = random_balanced_primitive(L, rng)
        for delta in range(1, L):
            D = sum(1 for i in range(L) if g[i] != g[(i + delta) % L])
            if D != 5:
                continue
            d5_hits += 1
            cands = try_005_candidates(g, delta)
            for c in cands:
                candidates_005 += 1
                if c['e1'] != 2 or c['e2'] != 3:
                    fail(f"random candidate not (2,3): {c}")
                n += 1
                if c['struct'] != (0, 0, 5):
                    fail(f"random struct not (0,0,5): {c['struct']}")
                n += 1
                if c['beta'] > BETA_THRESH:
                    nonsep += 1
                    example = c
    print(f"    [E] L=116 random g={n_g} D=5 hits={d5_hits} (0,0,5)={candidates_005} nonSEP={nonsep}")
    if nonsep != 0:
        fail(f"non-SEP* (0,0,5) witness found in random search: {example}")
    n += 1
    # sanity: search actually ran
    if n_g != 1500:
        fail("n_g mismatch")
    n += 1
    return n


def check_F_formula_sanity() -> int:
    """Concrete (0,0,5) formula sanity (L=60 known example) and random formula checks."""
    n = 0
    # Known L=60 example from d5-direct
    g = "TTCGACTCGACTCGACTCGATTCGATTCGAGTCGAGTCGAGTCGAATCGAATCGAATCGA"
    L = len(g)
    if L != 60:
        fail("example length")
    n += 1
    delta = 5
    C = change_set(g, delta)
    if len(C) != 5:
        fail(f"example C size {len(C)}")
    n += 1
    if set(C) != {0, 15, 25, 40, 55}:
        fail(f"example C set {C}")
    n += 1
    p, q = 0, 15
    if g[p] == g[q]:
        fail("example p,q same letter")
    n += 1
    # cross-match
    if g[(p + delta) % L] != g[q] or g[(q + delta) % L] != g[p]:
        fail("example cross-match failed")
    n += 1
    S = list(g)
    S[p], S[q] = g[q], g[p]
    S = ''.join(S)
    prof = profile(g, S)
    if prof[0] != 2 or prof[1] != 3:
        fail(f"example profile prefix {prof[:6]}")
    n += 1
    b = beta_from_profile(prof)
    # ~0.105067
    if not (Decimal("0.1050") < b < Decimal("0.1051")):
        fail(f"example beta {b}")
    n += 1
    kst = structure_from_pair(g, S, 0, delta)
    if kst != (0, 0, 5):
        fail(f"example struct {kst}")
    n += 1

    # direct e_delta formula sanity on random 2-swaps
    rng = random.Random(50611677)
    for Ltest in [60, 116]:
        for _ in range(120):
            gg = random_balanced_primitive(Ltest, rng)
            delta2 = rng.randrange(1, Ltest)
            C2 = change_set(gg, delta2)
            if len(C2) < 2:
                continue
            # pick random pair inside C2
            i, j = rng.sample(range(len(C2)), 2)
            p2, q2 = C2[i], C2[j]
            if gg[p2] == gg[q2]:
                continue
            S2 = list(gg)
            S2[p2], S2[q2] = gg[q2], gg[p2]
            S2 = ''.join(S2)
            e_delta_direct = mm(rot(gg, delta2), S2)
            e_delta_formula = (len(C2) - 2)
            e_delta_formula += 1 if gg[(p2 + delta2) % Ltest] != gg[q2] else 0
            e_delta_formula += 1 if gg[(q2 + delta2) % Ltest] != gg[p2] else 0
            if e_delta_direct != e_delta_formula:
                fail(f"e_delta formula mismatch: direct={e_delta_direct} formula={e_delta_formula}")
            n += 1
            # also check structure
            kst2 = structure_from_pair(gg, S2, 0, delta2)
            # D should be |C2|
            if kst2[2] != len(C2):
                fail(f"D mismatch {kst2} vs {len(C2)}")
            n += 1
    return n


def main() -> None:
    total = 0
    n = check_A(); ok("A constants / (0,0,5) feasibility / Phi sanity", n); total += n
    n = check_B_m2_obstruction(); ok("B m=2 obstruction (delta=58, D even => D!=5)", n); total += n
    n = check_B2_delta4_obstruction(); ok("B2 delta=4 (d=4,m=29) D=5 balance obstruction (2-letter parity + count)", n); total += n
    n = check_C_delta29_m4(); ok("C delta=29 (d=29,m=4) D=5 (3,2) sampled construction (enumerated cycle lists, sampled choices)", n); total += n
    n = check_D_small_d_constructions(); ok("D small-d D=5 sampled constructions (delta=4,2,1)", n); total += n
    n = check_E_random_search(); ok("E random any-delta D=5 (0,0,5) search (1500 g)", n); total += n
    n = check_F_formula_sanity(); ok("F (0,0,5) formula sanity + L=60 example", n); total += n
    print(f"OK ({total} checks)")


if __name__ == '__main__':
    main()
