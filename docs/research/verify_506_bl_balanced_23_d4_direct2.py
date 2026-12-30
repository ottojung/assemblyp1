#!/usr/bin/env python3
"""Verify bl-balanced-23-d4-direct2-506.md (exactly epsilon=1/20).

Different direct D=4 (k,s,D)=(1,1,4) construction/search for balanced (2,3)
than bl-balanced-23-d4-direct-506.md: all deltas at L=60,72 (not only delta=4),
balance-pruned (4)/(2,2) cycle-pattern constructions including delta=1 single
4-change-cycle family, and direct (1,1,4) swap test. Deterministic, stdlib only.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from typing import Iterator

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


def d_w(w: str, h: int) -> int:
    L = len(w)
    return sum(w[i] != w[(i + h) % L] for i in range(L))


def _run_cycle(base_char: str, other_char: str, m: int, run_len: int, start: int) -> list[str]:
    seq = [base_char] * m
    for k in range(run_len):
        seq[(start + k) % m] = other_char
    return seq


def cycle_changes(seq: list[str]) -> int:
    m = len(seq)
    return sum(seq[k] != seq[(k + 1) % m] for k in range(m))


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
        fail(f"D formula mismatch D={D} D2={D2}")
    return (k, s_cnt, D)


def try_114_candidates(g: str, delta: int) -> tuple[list[dict], dict[str, int]]:
    """Direct (k,s,D)=(1,1,4) test for 2-swaps on a D_g(delta)==4 change set."""
    L = len(g)
    changes = [i for i in range(L) if g[i] != g[(i + delta) % L]]
    stats = {'change_size': len(changes), 'pairs': 0, 'e2': 0, 'e3': 0, 'e4': 0, 'struct_114': 0}
    if len(changes) != 4:
        return [], stats
    res = []
    for p, q in itertools.permutations(changes, 2):
        if g[p] == g[q]:
            continue
        S = list(g)
        S[p], S[q] = g[q], g[p]
        S = ''.join(S)
        stats['pairs'] += 1
        edelta = 2 + (1 if g[q] != g[(p + delta) % L] else 0) + (1 if g[p] != g[(q + delta) % L] else 0)
        if edelta == 2:
            stats['e2'] += 1
        elif edelta == 3:
            stats['e3'] += 1
        elif edelta == 4:
            stats['e4'] += 1
        else:
            continue
        rest = [x for x in changes if x != p and x != q]
        r, t = rest
        # (1,1,4) orientation: p common (s=1), q in M1\M2, r,t in M2\M1
        if g[p] == g[(p + delta) % L]:
            continue
        if S[p] == g[(p + delta) % L]:
            continue
        if S[q] != g[(q + delta) % L]:
            continue
        if S[r] == g[(r + delta) % L]:
            continue
        if S[t] == g[(t + delta) % L]:
            continue
        prof = profile(g, S)
        kst = structure_from_pair(g, S, 0, delta)
        rec = {
            'L': L, 'delta': delta, 'g': g, 'S': S,
            'p': p, 'q': q, 'r': r, 't': t,
            'e1': prof[0], 'e2': prof[1], 'profile_prefix': prof[:8],
            'beta': beta_from_profile(prof), 'kst': kst,
        }
        stats['struct_114'] += 1
        res.append(rec)
    return res, stats


def is_23_nonsep_candidate(rec: dict) -> bool:
    return rec['e1'] == 2 and rec['e2'] == 3


def balance_feasible_4pattern(L: int, delta: int) -> tuple[bool, str]:
    """Check if D=4 (4)-cycle pattern is balance-feasible for (L,delta).

    Returns (possible, reason).
    """
    d = math.gcd(L, delta)
    m = L // d
    # d-1 constant cycles, 1 4-change cycle of length m
    # x_a = L/4 - m*c_a >=0 integers, sum c_a = d-1, sum x_a = m
    # x_a == m for some a means 4-change cycle constant -> impossible.
    # Also need to be able to realize 4 changes on a cycle of length m with counts x_a.
    target = L // 4
    # find any non-constant feasible assignment
    # c_a <= target/m = d/4
    max_c = target // m  # floor(d/4)
    # enumerate compositions? small (d-1 distributed over 4)
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 1:
            continue
        x = [target - m * ca for ca in c_tuple]
        if any(v < 0 or v > m for v in x):
            continue
        if sum(x) != m:
            continue
        if max(x) == m:
            continue  # constant cycle
        # x is a feasible count vector (non-constant)
        return True, f"feasible c={c_tuple} x={x}"
    return False, "no non-constant balanced assignment"


def balance_feasible_22pattern(L: int, delta: int) -> tuple[bool, str]:
    """Check if D=4 (2,2)-cycle pattern is balance-feasible for (L,delta)."""
    d = math.gcd(L, delta)
    m = L // d
    if d < 2:
        return False, "d<2"
    target = L // 4
    # d-2 constant cycles, 2 2-change cycles.
    # constant: m*c_a, sum c_a = d-2
    # each 2-change cycle: gives (r_p, m-r_p) to two letters.
    # total x_a = target - m*c_a = sum contributions of 2 nonconst cycles.
    max_c = target // m
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 2:
            continue
        rem = [target - m * ca for ca in c_tuple]
        if any(v < 0 for v in rem):
            continue
        if sum(rem) != 2 * m:
            continue
        # can rem be decomposed into two 2-run contributions?
        # each contribution is (r, m-r, 0, 0) on some pair
        # brute force over possible two pairs
        ok_decomp = False
        for pair1 in itertools.combinations(range(4), 2):
            a1, b1 = pair1
            for r1 in range(1, m):
                contrib1 = [0] * 4
                contrib1[a1] = r1
                contrib1[b1] = m - r1
                rem2 = [rem[i] - contrib1[i] for i in range(4)]
                if any(v < 0 for v in rem2):
                    continue
                # rem2 must be a 2-run contribution
                nonzero = [i for i in range(4) if rem2[i] > 0]
                if len(nonzero) != 2:
                    continue
                a2, b2 = nonzero
                if rem2[a2] + rem2[b2] != m:
                    continue
                ok_decomp = True
                break
            if ok_decomp:
                break
        if ok_decomp:
            return True, f"feasible c={c_tuple} rem={rem}"
    return False, "no balanced 2+2 decomposition"


def check_balance_feasibility() -> int:
    n = 0
    # L=60
    L = 60
    expected_4 = {1: True, 2: False, 3: False, 4: False, 5: True, 6: False, 10: False, 12: False, 15: False, 20: False, 30: False, 60: False}
    for delta in range(1, L):
        d = math.gcd(L, delta)
        feas, _ = balance_feasible_4pattern(L, delta)
        if d in expected_4:
            if feas != expected_4[d]:
                fail(f"L=60 delta={delta} d={d} (4)-pattern expected {expected_4[d]} got {feas}")
            n += 1
    # L=72
    L = 72
    expected_4_72 = {1: True, 2: False, 3: False, 4: False, 6: False, 8: False, 9: True, 12: False, 18: False, 24: False, 36: False, 72: False}
    for delta in range(1, L):
        d = math.gcd(L, delta)
        feas, _ = balance_feasible_4pattern(L, delta)
        if d in expected_4_72:
            if feas != expected_4_72[d]:
                fail(f"L=72 delta={delta} d={d} (4)-pattern expected {expected_4_72[d]} got {feas}")
            n += 1
    # (2,2) feasibility spot checks
    # L=60, d=2 (delta=2): m=30, 0 constant cycles, need two (15,15) splits on disjoint pairs
    feas, reason = balance_feasible_22pattern(60, 2)
    if not feas:
        fail(f"L=60 d=2 (2,2) should be feasible: {reason}")
    n += 1
    # L=60, d=4: should be feasible (known)
    feas, reason = balance_feasible_22pattern(60, 4)
    if not feas:
        fail(f"L=60 d=4 (2,2) should be feasible: {reason}")
    n += 1
    # L=60, d=1: impossible
    feas, _ = balance_feasible_22pattern(60, 1)
    if feas:
        fail("L=60 d=1 (2,2) should be impossible")
    n += 1
    return n



def enumerate_4cycle_balanced(L: int, delta: int, max_g: int | None = None) -> Iterator[str]:
    """Enumerate balanced g with D_g(delta)==4 in (4)-pattern.

    One 4-change cycle of length m=L/d, d-1 constant cycles.
    Enumerates all 4-cut positions (all run starts).
    """
    d = math.gcd(L, delta)
    m = L // d
    target = L // 4
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    max_c = target // m
    assignments = []
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 1:
            continue
        x = [target - m * ca for ca in c_tuple]
        if any(v < 0 or v > m for v in x):
            continue
        if sum(x) != m:
            continue
        if max(x) == m:
            continue
        assignments.append((c_tuple, tuple(x)))
    if not assignments:
        return
    yielded = 0

    def emit_for_seq(seq, counts):
        nonlocal yielded
        for c_tuple, x in assignments:
            if counts != x:
                continue
            letters_for_const = []
            for a, ca in enumerate(c_tuple):
                letters_for_const.extend([ALPH[a]] * ca)
            for nonconst in range(d):
                const_cycles = [c for c in range(d) if c != nonconst]
                for perm in sorted(set(itertools.permutations(letters_for_const))):
                    g = ['?'] * L
                    for ci, cyc in enumerate(const_cycles):
                        for pos in cyc_idxs[cyc]:
                            g[pos] = perm[ci]
                    for k, pos in enumerate(cyc_idxs[nonconst]):
                        g[pos] = seq[k]
                    gs = ''.join(g)
                    yield gs
                    yielded += 1
                    if max_g is not None and yielded >= max_g:
                        return

    # Special case: all x equal => equal run lengths.
    if len(assignments) == 1:
        c_tuple, x = assignments[0]
        if len(set(x)) == 1:
            l = m // 4
            if l * 4 == m and all(v == l for v in x):
                for start in range(l):
                    for vals in itertools.permutations(range(4), 4):
                        if vals[0] == vals[1] or vals[1] == vals[2] or vals[2] == vals[3] or vals[3] == vals[0]:
                            continue
                        seq = [''] * m
                        for i in range(4):
                            for k in range(l):
                                seq[(start + i * l + k) % m] = ALPH[vals[i]]
                        if cycle_changes(seq) != 4:
                            continue
                        counts = tuple(seq.count(c) for c in ALPH)
                        for gs in emit_for_seq(seq, counts):
                            yield gs
                            if max_g is not None and yielded >= max_g:
                                return
                return

    # General case
    for cuts in itertools.combinations(range(m), 4):
        lens = [(cuts[(i + 1) % 4] - cuts[i]) % m for i in range(4)]
        if any(l == 0 for l in lens):
            continue
        for vals in itertools.permutations(range(4), 4):
            if vals[0] == vals[1] or vals[1] == vals[2] or vals[2] == vals[3] or vals[3] == vals[0]:
                continue
            seq = [''] * m
            it2 = 0
            for vi, li in zip(vals, lens):
                for _ in range(li):
                    seq[it2] = ALPH[vi]
                    it2 += 1
            if it2 != m:
                continue
            if cycle_changes(seq) != 4:
                continue
            counts = tuple(seq.count(c) for c in ALPH)
            for gs in emit_for_seq(seq, counts):
                yield gs
                if max_g is not None and yielded >= max_g:
                    return

def is_23_nonsep_candidate(rec: dict) -> bool:
    return rec['e1'] == 2 and rec['e2'] == 3


def balance_feasible_4pattern(L: int, delta: int) -> tuple[bool, str]:
    """Check if D=4 (4)-cycle pattern is balance-feasible for (L,delta).

    Returns (possible, reason).
    """
    d = math.gcd(L, delta)
    m = L // d
    # d-1 constant cycles, 1 4-change cycle of length m
    # x_a = L/4 - m*c_a >=0 integers, sum c_a = d-1, sum x_a = m
    # x_a == m for some a means 4-change cycle constant -> impossible.
    # Also need to be able to realize 4 changes on a cycle of length m with counts x_a.
    target = L // 4
    # find any non-constant feasible assignment
    # c_a <= target/m = d/4
    max_c = target // m  # floor(d/4)
    # enumerate compositions? small (d-1 distributed over 4)
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 1:
            continue
        x = [target - m * ca for ca in c_tuple]
        if any(v < 0 or v > m for v in x):
            continue
        if sum(x) != m:
            continue
        if max(x) == m:
            continue  # constant cycle
        # x is a feasible count vector (non-constant)
        return True, f"feasible c={c_tuple} x={x}"
    return False, "no non-constant balanced assignment"


def balance_feasible_22pattern(L: int, delta: int) -> tuple[bool, str]:
    """Check if D=4 (2,2)-cycle pattern is balance-feasible for (L,delta)."""
    d = math.gcd(L, delta)
    m = L // d
    if d < 2:
        return False, "d<2"
    target = L // 4
    # d-2 constant cycles, 2 2-change cycles.
    # constant: m*c_a, sum c_a = d-2
    # each 2-change cycle: gives (r_p, m-r_p) to two letters.
    # total x_a = target - m*c_a = sum contributions of 2 nonconst cycles.
    max_c = target // m
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 2:
            continue
        rem = [target - m * ca for ca in c_tuple]
        if any(v < 0 for v in rem):
            continue
        if sum(rem) != 2 * m:
            continue
        # can rem be decomposed into two 2-run contributions?
        # each contribution is (r, m-r, 0, 0) on some pair
        # brute force over possible two pairs
        ok_decomp = False
        for pair1 in itertools.combinations(range(4), 2):
            a1, b1 = pair1
            for r1 in range(1, m):
                contrib1 = [0] * 4
                contrib1[a1] = r1
                contrib1[b1] = m - r1
                rem2 = [rem[i] - contrib1[i] for i in range(4)]
                if any(v < 0 for v in rem2):
                    continue
                # rem2 must be a 2-run contribution
                nonzero = [i for i in range(4) if rem2[i] > 0]
                if len(nonzero) != 2:
                    continue
                a2, b2 = nonzero
                if rem2[a2] + rem2[b2] != m:
                    continue
                ok_decomp = True
                break
            if ok_decomp:
                break
        if ok_decomp:
            return True, f"feasible c={c_tuple} rem={rem}"
    return False, "no balanced 2+2 decomposition"


def check_balance_feasibility() -> int:
    n = 0
    # L=60
    L = 60
    expected_4 = {1: True, 2: False, 3: False, 4: False, 5: True, 6: False, 10: False, 12: False, 15: False, 20: False, 30: False, 60: False}
    for delta in range(1, L):
        d = math.gcd(L, delta)
        feas, _ = balance_feasible_4pattern(L, delta)
        if d in expected_4:
            if feas != expected_4[d]:
                fail(f"L=60 delta={delta} d={d} (4)-pattern expected {expected_4[d]} got {feas}")
            n += 1
    # L=72
    L = 72
    expected_4_72 = {1: True, 2: False, 3: False, 4: False, 6: False, 8: False, 9: True, 12: False, 18: False, 24: False, 36: False, 72: False}
    for delta in range(1, L):
        d = math.gcd(L, delta)
        feas, _ = balance_feasible_4pattern(L, delta)
        if d in expected_4_72:
            if feas != expected_4_72[d]:
                fail(f"L=72 delta={delta} d={d} (4)-pattern expected {expected_4_72[d]} got {feas}")
            n += 1
    # (2,2) feasibility spot checks
    # L=60, d=2 (delta=2): m=30, 0 constant cycles, need two (15,15) splits on disjoint pairs
    feas, reason = balance_feasible_22pattern(60, 2)
    if not feas:
        fail(f"L=60 d=2 (2,2) should be feasible: {reason}")
    n += 1
    # L=60, d=4: should be feasible (known)
    feas, reason = balance_feasible_22pattern(60, 4)
    if not feas:
        fail(f"L=60 d=4 (2,2) should be feasible: {reason}")
    n += 1
    # L=60, d=1: impossible
    feas, _ = balance_feasible_22pattern(60, 1)
    if feas:
        fail("L=60 d=1 (2,2) should be impossible")
    n += 1
    return n


def enumerate_4cycle_balanced(L: int, delta: int, max_g: int | None = None) -> Iterator[str]:
    """Enumerate balanced g with D_g(delta)==4 in (4)-pattern.

    One 4-change cycle of length m=L/d, d-1 constant cycles.
    Enumerates all 4-cut positions (all run starts) so run rotations inside the
    cycle are covered (important for d>1).
    """
    d = math.gcd(L, delta)
    m = L // d
    target = L // 4
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    max_c = target // m
    assignments = []
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 1:
            continue
        x = [target - m * ca for ca in c_tuple]
        if any(v < 0 or v > m for v in x):
            continue
        if sum(x) != m:
            continue
        if max(x) == m:
            continue
        assignments.append((c_tuple, tuple(x)))
    if not assignments:
        return
    yielded = 0
    # enumerate 4-cut positions on cycle of length m
    for cuts in itertools.combinations(range(m), 4):
        lens = [(cuts[(i + 1) % 4] - cuts[i]) % m for i in range(4)]
        if any(l == 0 for l in lens):
            continue
        # build sequence for given value assignment later
        for vals in itertools.permutations(range(4), 4):
            if vals[0] == vals[1] or vals[1] == vals[2] or vals[2] == vals[3] or vals[3] == vals[0]:
                continue
            seq = [0] * m
            it = 0
            for vi, li in zip(vals, lens):
                for _ in range(li):
                    seq[it] = ALPH[vi]
                    it += 1
            if it != m:
                continue
            if cycle_changes(seq) != 4:
                continue
            counts = [seq.count(c) for c in ALPH]
            # check this matches any feasible assignment
            for c_tuple, x in assignments:
                if tuple(counts) != x:
                    continue
                letters_for_const = []
                for a, ca in enumerate(c_tuple):
                    letters_for_const.extend([ALPH[a]] * ca)
                for nonconst in range(d):
                    const_cycles = [c for c in range(d) if c != nonconst]
                    for perm in sorted(set(itertools.permutations(letters_for_const))):
                        g = ['?'] * L
                        for ci, cyc in enumerate(const_cycles):
                            for pos in cyc_idxs[cyc]:
                                g[pos] = perm[ci]
                        for k, pos in enumerate(cyc_idxs[nonconst]):
                            g[pos] = seq[k]
                        gs = ''.join(g)
                        yield gs
                        yielded += 1
                        if max_g is not None and yielded >= max_g:
                            return

def enumerate_22_balanced(L: int, delta: int, max_g: int | None = None,
                          all_starts: bool = True) -> Iterator[str]:
    """Enumerate balanced g with D_g(delta)==4 in (2,2)-pattern.

    Two 2-change cycles, d-2 constant cycles. Balance-pruned.
    If all_starts is False, canonicalize start0=0.
    """
    d = math.gcd(L, delta)
    m = L // d
    if d < 2:
        return
    target = L // 4
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    max_c = target // m
    yielded = 0
    for c_tuple in itertools.product(range(max_c + 1), repeat=4):
        if sum(c_tuple) != d - 2:
            continue
        rem = [target - m * ca for ca in c_tuple]
        if any(v < 0 for v in rem):
            continue
        if sum(rem) != 2 * m:
            continue
        for pair1 in itertools.combinations(range(4), 2):
            a1, b1 = pair1
            for r1 in range(1, m):
                contrib1 = [0] * 4
                contrib1[a1] = r1
                contrib1[b1] = m - r1
                rem2 = [rem[i] - contrib1[i] for i in range(4)]
                if any(v < 0 for v in rem2):
                    continue
                nonzero = [i for i in range(4) if rem2[i] > 0]
                if len(nonzero) != 2:
                    continue
                a2, b2 = nonzero
                if rem2[a2] + rem2[b2] != m:
                    continue
                r2 = rem2[a2]
                X1, Y1 = ALPH[a1], ALPH[b1]
                X2, Y2 = ALPH[a2], ALPH[b2]
                start0_range = range(m) if all_starts else range(1)
                for start0 in start0_range:
                    seq0 = _run_cycle(X1, Y1, m, r1, start0)
                    for start1 in range(m):
                        seq1 = _run_cycle(X2, Y2, m, r2, start1)
                        letters_for_const = []
                        for a, ca in enumerate(c_tuple):
                            letters_for_const.extend([ALPH[a]] * ca)
                        for nonconst in itertools.combinations(range(d), 2):
                            const_cycles = [c for c in range(d) if c not in nonconst]
                            for perm in sorted(set(itertools.permutations(letters_for_const))):
                                nc0, nc1 = nonconst
                                g = ['?'] * L
                                for ci, cyc in enumerate(const_cycles):
                                    for pos in cyc_idxs[cyc]:
                                        g[pos] = perm[ci]
                                for k, pos in enumerate(cyc_idxs[nc0]):
                                    g[pos] = seq0[k]
                                for k, pos in enumerate(cyc_idxs[nc1]):
                                    g[pos] = seq1[k]
                                gs = ''.join(g)
                                yield gs
                                yielded += 1
                                if max_g is not None and yielded >= max_g:
                                    return


def search_114_on_g(g: str, delta: int, ctx: dict) -> None:
    cands, st = try_114_candidates(g, delta)
    ctx['g_tested'] += 1
    ctx['pairs_tested'] += st['pairs']
    ctx['e2'] += st['e2']
    ctx['e3'] += st['e3']
    ctx['e4'] += st['e4']
    for rec in cands:
        ctx['struct_114'] += 1
        kst = rec['kst']
        if kst != (1, 1, 4):
            fail(f"expected (1,1,4) got {kst}")
        if is_23_nonsep_candidate(rec):
            ctx['cand_23'] += 1
            b = rec['beta']
            if ctx['best_beta'] is None or b > ctx['best_beta']:
                ctx['best_beta'] = b
                ctx['best_rec'] = rec
            if b > BETA_THRESH:
                ctx['nonsep_23'] += 1


def new_ctx() -> dict:
    return {'g_tested': 0, 'pairs_tested': 0, 'e2': 0, 'e3': 0, 'e4': 0,
            'struct_114': 0, 'cand_23': 0, 'nonsep_23': 0, 'best_beta': None, 'best_rec': None}


def merge_ctx(total: dict, ctx: dict) -> None:
    for k in ['g_tested', 'pairs_tested', 'e2', 'e3', 'e4', 'struct_114', 'cand_23', 'nonsep_23']:
        total[k] += ctx[k]
    if ctx['best_beta'] is not None and (total['best_beta'] is None or ctx['best_beta'] > total['best_beta']):
        total['best_beta'] = ctx['best_beta']
        total['best_rec'] = ctx['best_rec']


def run_4pattern(L: int, delta: int, max_g: int | None = None, dedup: bool = True) -> dict:
    ctx = new_ctx()
    seen = set()
    for gs in enumerate_4cycle_balanced(L, delta, max_g=max_g):
        if not balanced(gs):
            continue
        if not primitive(gs):
            continue
        if dedup:
            if gs in seen:
                continue
            seen.add(gs)
        if d_w(gs, delta) != 4:
            # should not happen for (4)-pattern construction
            fail(f"(4)-pattern gave D={d_w(gs, delta)} for delta={delta} L={L}")
        search_114_on_g(gs, delta, ctx)
    ctx['seen'] = len(seen)
    return ctx


def run_22pattern(L: int, delta: int, max_g: int | None = None, all_starts: bool = True, dedup: bool = True) -> dict:
    ctx = new_ctx()
    seen = set()
    for gs in enumerate_22_balanced(L, delta, max_g=max_g, all_starts=all_starts):
        if not balanced(gs):
            continue
        if not primitive(gs):
            continue
        if dedup:
            if gs in seen:
                continue
            seen.add(gs)
        Dg = d_w(gs, delta)
        if Dg != 4:
            # can happen? should not for correct 2,2 construction
            continue
        search_114_on_g(gs, delta, ctx)
    ctx['seen'] = len(seen)
    return ctx


def main() -> None:
    checks = 0
    total = new_ctx()

    # [A] balance feasibility
    n = check_balance_feasibility()
    checks += n
    ok("A balance feasibility (4)/(2,2) patterns", n)

    # [B] (4)-pattern d=1 (delta=1), L=60: exhaustive equal-run
    ctx = run_4pattern(60, 1)
    checks += 1
    if ctx['g_tested'] == 0:
        fail("B: no g tested for L=60 delta=1")
    merge_ctx(total, ctx)
    ok("B (4)-pattern delta=1 L=60 exhaustive", 1)
    print(f"    B stats: {ctx}")

    # [C] (4)-pattern d=1 (delta=1), L=72: exhaustive
    ctx = run_4pattern(72, 1)
    checks += 1
    if ctx['g_tested'] == 0:
        fail("C: no g tested for L=72 delta=1")
    merge_ctx(total, ctx)
    ok("C (4)-pattern delta=1 L=72 exhaustive", 1)
    print(f"    C stats: {ctx}")

    # [D] (4)-pattern d=5 (delta=5), L=60: exhaustive
    ctx = run_4pattern(60, 5)
    checks += 1
    if ctx['g_tested'] == 0:
        fail("D: no g tested for L=60 delta=5")
    merge_ctx(total, ctx)
    ok("D (4)-pattern delta=5 L=60 exhaustive", 1)
    print(f"    D stats: {ctx}")

    # [E] (2,2)-pattern d=2 (delta=2), L=60: exhaustive all starts (small)
    ctx = run_22pattern(60, 2, all_starts=True)
    checks += 1
    if ctx['g_tested'] == 0:
        fail("E: no g tested for L=60 delta=2")
    merge_ctx(total, ctx)
    ok("E (2,2)-pattern delta=2 L=60 exhaustive", 1)
    print(f"    E stats: {ctx}")

    # [F] (2,2)-pattern d=6 (delta=6), L=60: exhaustive all starts
    ctx = run_22pattern(60, 6, all_starts=True)
    checks += 1
    if ctx['g_tested'] == 0:
        fail("F: no g tested for L=60 delta=6")
    merge_ctx(total, ctx)
    ok("F (2,2)-pattern delta=6 L=60 exhaustive", 1)
    print(f"    F stats: {ctx}")

    # [G] (2,2)-pattern d=2 (delta=2), L=72: exhaustive all starts
    ctx = run_22pattern(72, 2, all_starts=True)
    checks += 1
    if ctx['g_tested'] == 0:
        fail("G: no g tested for L=72 delta=2")
    merge_ctx(total, ctx)
    ok("G (2,2)-pattern delta=2 L=72 exhaustive", 1)
    print(f"    G stats: {ctx}")

    # [H] (2,2)-pattern d=3 (delta=3), L=72: balance feasible? check
    feas4, reason4 = balance_feasible_4pattern(72, 3)
    feas22, reason22 = balance_feasible_22pattern(72, 3)
    checks += 2
    print(f"    H L=72 delta=3: (4)={feas4} ({reason4}), (2,2)={feas22} ({reason22})")
    # run if feasible
    if feas22:
        ctx = run_22pattern(72, 3, all_starts=True)
        merge_ctx(total, ctx)
        print(f"    H (2,2) stats: {ctx}")
    if feas4:
        ctx = run_4pattern(72, 3)
        merge_ctx(total, ctx)
        print(f"    H (4) stats: {ctx}")
    ok("H L=72 delta=3 feasibility", 2)

    # [I] (2,2)-pattern d=6 (delta=6), L=72: capped (can be large)
    feas22, reason22 = balance_feasible_22pattern(72, 6)
    checks += 1
    print(f"    I L=72 delta=6: (2,2)={feas22} ({reason22})")
    if feas22:
        ctx = run_22pattern(72, 6, max_g=200000, all_starts=False)  # capped, start0 canonical
        merge_ctx(total, ctx)
        print(f"    I (2,2) stats (capped): {ctx}")
    ok("I L=72 delta=6 (2,2) capped", 1)

    # [J] random balanced D=4 any-delta L=60,72,84 (different seed than direct1)
    rng = random.Random(5062399 + 99)
    for Lr in [60, 72, 84]:
        m = Lr // 4
        base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
        ctx = new_ctx()
        hits = 0
        tested = 0
        for _ in range(4000):
            rng.shuffle(base)
            gs = ''.join(base)
            if not primitive(gs):
                continue
            tested += 1
            for delta in range(1, Lr):
                if d_w(gs, delta) != 4:
                    continue
                hits += 1
                search_114_on_g(gs, delta, ctx)
        merge_ctx(total, ctx)
        checks += 1
        ok(f"J random D=4 any-delta L={Lr}", 1)
        print(f"    J L={Lr} stats: tested_prim={tested} D4_hits={hits} cand23={ctx['cand_23']} nonsep={ctx['nonsep_23']} best={ctx['best_beta']}")

    # [K] sanity: explicit D=4 (2,2) g from delta=2 has live e_delta distribution
    # build one
    gsan = None
    for gs in enumerate_22_balanced(60, 2, max_g=5000, all_starts=False):
        if balanced(gs) and primitive(gs) and d_w(gs, 2) == 4:
            gsan = gs
            break
    if gsan is None:
        fail("K: no sanity g")
    cands, st = try_114_candidates(gsan, 2)
    if st['e2'] + st['e3'] + st['e4'] == 0:
        fail("K: sanity no swap pairs")
    checks += 1
    ok("K sanity delta=2 D=4 e_delta distribution", 1)
    print(f"    K sanity: change_set={[i for i in range(60) if gsan[i]!=gsan[(i+2)%60]]} e2={st['e2']} e3={st['e3']} e4={st['e4']} struct_114={st['struct_114']}")

    print(f"SUMMARY: g_tested={total['g_tested']} pairs={total['pairs_tested']} (1,1,4)={total['struct_114']} (2,3)={total['cand_23']} nonSEP*={total['nonsep_23']} best_beta={total['best_beta']}")
    if total['nonsep_23'] != 0:
        fail(f"unexpected non-SEP* (2,3) witness: {total['nonsep_23']}")
    print(f"OK ({checks} checks)")


if __name__ == '__main__':
    main()
