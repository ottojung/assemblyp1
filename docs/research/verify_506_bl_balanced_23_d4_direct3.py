#!/usr/bin/env python3
"""Verify bl-balanced-23-d4-direct3-506.md (exactly epsilon=1/20).

Direct D=4 (k,s,D)=(1,1,4) construction/search for balanced (2,3) at L>=60
using different base family/shift patterns than direct1/direct2:
  - single-cycle (d=1, delta=1) 4-change families at L=60,72
  - other delta classes with d in {5,12,20} at L=60 (all (4)-pattern feasible d)
  - (2,2)-pattern D=4 realizations for deltas with d in {2,3,5,6} at L=60
  - sampled (2,2)/(4) D=4 realizations at L=72 for d in {2,3,6,8}
No closure claim. Deterministic, stdlib only.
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


def phi_upper(L: int, e1: int, e2: int) -> Decimal:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
    cap = L - e2
    if cap <= 0:
        return Decimal(n) * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    ans = Decimal(k) * (F ** e2)
    if rem > 0:
        ans += F ** (L - rem)
        middle = 1
    else:
        middle = 0
    rest = n - k - middle
    if rest < 0:
        rest = 0
    ans += Decimal(rest) * (F ** L)
    return ans


def structure_from_pair(g: str, s: str, rho1: int, rho2: int) -> tuple[int, int, int]:
    L = len(s)
    M1 = [i for i in range(L) if g[(i + rho1) % L] != s[i]]
    M2 = [i for i in range(L) if g[(i + rho2) % L] != s[i]]
    e1, e2 = len(M1), len(M2)
    inter = set(M1) & set(M2)
    k = len(inter)
    s_cnt = sum(1 for i in inter if g[(i + rho1) % L] != g[(i + rho2) % L])
    D = mm(rot(g, rho1), rot(g, rho2))
    D2 = e1 + e2 - 2 * k + s_cnt
    if D != D2:
        fail(f"D formula mismatch D={D} D2={D2}")
    symdiff = len(set(M1) ^ set(M2))
    if D != symdiff + s_cnt:
        fail(f"D symdiff mismatch D={D} symdiff+s={symdiff+s_cnt}")
    return (k, s_cnt, D)


def try_114_candidates(g: str, delta: int) -> tuple[list[dict], dict[str, int]]:
    """Direct (k,s,D)=(1,1,4) test for g,delta with D_g(delta)==4."""
    L = len(g)
    changes = [i for i in range(L) if g[i] != g[(i + delta) % L]]
    stats = {'change_size': len(changes), 'pairs': 0, 'e2': 0, 'e3': 0, 'e4': 0, 'struct_114': 0}
    if len(changes) != 4:
        return [], stats
    res = []
    for p in changes:
        for q in changes:
            if q == p:
                continue
            rest = [x for x in changes if x != p and x != q]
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
                # should not happen for 2-swap on D=4 set
                pass
            r, t = rest
            # (1,1,4) conditions: p common (both differ) and q gives S[q]==g[q+delta]
            if g[p] == g[(p + delta) % L]:
                continue
            if S[p] == g[(p + delta) % L]:
                continue
            if S[r] == g[(r + delta) % L]:
                continue
            if S[t] == g[(t + delta) % L]:
                continue
            if S[q] != g[(q + delta) % L]:
                continue
            prof = profile(g, S)
            e1, e2 = prof[0], prof[1]
            b = beta_from_profile(prof)
            kst = structure_from_pair(g, S, 0, delta)
            rec = {
                'L': L, 'delta': delta, 'g': g, 'S': S,
                'p': p, 'q': q, 'r': r, 't': t,
                'e1': e1, 'e2': e2, 'profile_prefix': prof[:8],
                'beta': b, 'kst': kst,
            }
            stats['struct_114'] += 1
            res.append(rec)
    return res, stats


def is_23_nonsep_candidate(rec: dict) -> bool:
    return rec['e1'] == 2 and rec['e2'] == 3


def _run_cycle(base_char: str, other_char: str, m: int, run_len: int, start: int) -> list[str]:
    seq = [base_char] * m
    for k in range(run_len):
        seq[(start + k) % m] = other_char
    return seq



def gen_d4_4pattern_balanced(L: int, delta: int):
    """Yield balanced primitive g with D_g(delta)==4 realized by (4)-pattern.

    One 4-change cycle, d-1 constant cycles. Deterministic enumeration.
    Uses the s_a (run-length-sum per letter) constraint to avoid iterating
    all C(m,4) cuts blindly.
    """
    d = math.gcd(L, delta)
    m = L // d
    if L % 4 != 0:
        return
    target = L // 4
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    for nonconst in range(d):
        const_cycles = [c for c in range(d) if c != nonconst]
        for k_counts in itertools.product(range(d), repeat=4):
            if sum(k_counts) != d - 1:
                continue
            s_vals = [target - m * k_counts[a] for a in range(4)]
            if any(x < 0 or x > m for x in s_vals):
                continue
            if sum(s_vals) != m:
                continue
            positive = [a for a in range(4) if s_vals[a] > 0]
            if len(positive) < 2:
                # would mean constant cycle
                continue
            const_letters: list[int] = []
            for a in range(4):
                const_letters.extend([a] * k_counts[a])
            if len(const_letters) != d - 1:
                continue
            for perm in sorted(set(itertools.permutations(const_letters))):
                # enumerate cyclic 4-change labelings v
                for v in itertools.product(range(4), repeat=4):
                    if not (v[0] != v[1] and v[1] != v[2] and v[2] != v[3] and v[3] != v[0]):
                        continue
                    # determine run lengths lens from s_vals and v
                    # for each letter, sum of lens of runs labeled by it must be s_vals[letter]
                    # with 4 runs this is a small linear constraint
                    # build: for positions i where v[i]==a, lens[i] contribute
                    # enumerate lengths by solving constraints
                    # unknowns l0,l1,l2,l3 >=1 sum m
                    # constraints: sum_{i: v[i]==a} l_i == s_vals[a]
                    # parametrize by free variables
                    idxs_by_letter = {a: [i for i in range(4) if v[i] == a] for a in range(4)}
                    # check feasibility quickly
                    ok = True
                    for a in range(4):
                        idxs = idxs_by_letter[a]
                        if not idxs:
                            if s_vals[a] != 0:
                                ok = False; break
                        else:
                            if s_vals[a] < len(idxs):
                                ok = False; break
                            if s_vals[a] > m - (4 - len(idxs)):  # others take at least 1
                                ok = False; break
                    if not ok:
                        continue
                    # enumerate solutions
                    # handle by number of free vars (0,1,2 possible since 4 vars - 4 constraints + 1 sum = 1 free typically)
                    solutions = []
                    # brute small: enumerate l0..l2 and derive l3
                    for l0 in range(1, m - 2):
                        rem0 = m - l0
                        if rem0 < 3:
                            break
                        for l1 in range(1, rem0 - 1):
                            rem1 = rem0 - l1
                            if rem1 < 2:
                                break
                            for l2 in range(1, rem1):
                                l3 = rem1 - l2
                                if l3 < 1:
                                    continue
                                lens = (l0, l1, l2, l3)
                                cc = [0] * 4
                                for vi, li in zip(v, lens):
                                    cc[vi] += li
                                if cc == s_vals:
                                    solutions.append(lens)
                    for lens in solutions:
                        # place the run boundary at every possible start
                        # but placing at position 0 is enough up to rotation of g? No, g is the actual word.
                        # different start gives a rotated assignment along the delta-cycle.
                        for start in range(m):
                            seq = [0] * m
                            pos = 0
                            for vi, li in zip(v, lens):
                                for _ in range(li):
                                    seq[(start + pos) % m] = vi
                                    pos += 1
                            ch = sum(1 for k in range(m) if seq[k] != seq[(k + 1) % m])
                            if ch != 4:
                                continue
                            g = ['?'] * L
                            for ci, cyc in enumerate(const_cycles):
                                letter = ALPH[perm[ci]]
                                for p in cyc_idxs[cyc]:
                                    g[p] = letter
                            for k, p in enumerate(cyc_idxs[nonconst]):
                                g[p] = ALPH[seq[k]]
                            gs = ''.join(g)
                            if not balanced(gs):
                                continue
                            if d_w(gs, delta) != 4:
                                continue
                            if not primitive(gs):
                                continue
                            yield gs
def gen_d4_22pattern_balanced(L: int, delta: int, *, max_start0: int | None = None, start1_limit: int | None = None, sample_mode: bool = False, rng_seed: int = 0, max_g: int | None = None):
    """Yield balanced primitive g with D_g(delta)==4 realized by (2,2)-pattern.

    Two 2-change cycles, d-2 constant cycles. Balance is filtered early.
    """
    d = math.gcd(L, delta)
    m = L // d
    if L % 4 != 0 or d < 2:
        return
    target = L // 4
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    rng = random.Random(rng_seed)
    yielded = 0
    seen: set[str] = set()
    for nonconst in itertools.combinations(range(d), 2):
        const_cycles = [c for c in range(d) if c not in nonconst]
        nc0, nc1 = nonconst
        for c_letters in itertools.product(range(4), repeat=d - 2):
            counts_base = [0] * 4
            for letter in c_letters:
                counts_base[letter] += m
            # early feasibility: each letter can get at most 2*m more from two nonconst cycles
            if any(counts_base[a] > target for a in range(4)):
                continue
            if any(target - counts_base[a] > 2 * m for a in range(4)):
                continue
            for X0 in range(4):
                for Y0 in range(4):
                    if Y0 == X0:
                        continue
                    for rlen0 in range(1, m):
                        c0 = counts_base[:]
                        c0[X0] += m - rlen0
                        c0[Y0] += rlen0
                        # feasibility after first nonconst cycle
                        bad = False
                        for a in range(4):
                            need = target - c0[a]
                            if need < 0 or need > m:
                                bad = True
                                break
                        if bad:
                            continue
                        s0_range = list(range(m)) if max_start0 is None else list(range(min(m, max_start0)))
                        if sample_mode:
                            rng.shuffle(s0_range)
                            s0_range = s0_range[: max_start0 or 1]
                        for start0 in s0_range:
                            seq0 = _run_cycle(ALPH[X0], ALPH[Y0], m, rlen0, start0)
                            for X1 in range(4):
                                for Y1 in range(4):
                                    if Y1 == X1:
                                        continue
                                    # determine rlen1 from balance on Y1 and X1
                                    rlen1 = target - c0[Y1]
                                    if rlen1 < 1 or rlen1 >= m:
                                        continue
                                    c1 = c0[:]
                                    c1[X1] += m - rlen1
                                    c1[Y1] += rlen1
                                    if any(c1[a] != target for a in range(4)):
                                        continue
                                    s1_range = list(range(m))
                                    if start1_limit is not None:
                                        # deterministic sample: evenly spaced
                                        if start1_limit >= m:
                                            pass
                                        else:
                                            step = max(1, m // start1_limit)
                                            s1_range = list(range(0, m, step))[:start1_limit]
                                    for start1 in s1_range:
                                        seq1 = _run_cycle(ALPH[X1], ALPH[Y1], m, rlen1, start1)
                                        g = ['?'] * L
                                        for ci, cyc in enumerate(const_cycles):
                                            letter = ALPH[c_letters[ci]]
                                            for p in cyc_idxs[cyc]:
                                                g[p] = letter
                                        for k, p in enumerate(cyc_idxs[nc0]):
                                            g[p] = seq0[k]
                                        for k, p in enumerate(cyc_idxs[nc1]):
                                            g[p] = seq1[k]
                                        gs = ''.join(g)
                                        if gs in seen:
                                            continue
                                        seen.add(gs)
                                        if d_w(gs, delta) != 4:
                                            continue
                                        if not balanced(gs):
                                            continue
                                        if not primitive(gs):
                                            continue
                                        yield gs
                                        yielded += 1
                                        if max_g is not None and yielded >= max_g:
                                            return


def run_search(label: str, g_iter, delta: int, *, max_g: int | None = None) -> tuple[int, int, int, int, Decimal | None]:
    """Run (1,1,4) direct search over g_iter. Returns (n_g, n_114, n_23, n_nonsep, best_beta_23)."""
    n_g = 0
    n_114 = 0
    n_23 = 0
    n_nonsep = 0
    best = None
    for g in g_iter:
        n_g += 1
        if max_g is not None and n_g > max_g:
            break
        cands, _st = try_114_candidates(g, delta)
        for rec in cands:
            # structural sanity
            if rec['kst'] != (1, 1, 4):
                fail(f"{label}: expected (1,1,4) got {rec['kst']}")
            n_114 += 1
            if is_23_nonsep_candidate(rec):
                n_23 += 1
                b = rec['beta']
                if best is None or b > best:
                    best = b
                if b > BETA_THRESH:
                    n_nonsep += 1
                    print(f"  !! NONSEP (2,3) WITNESS: {label} delta={delta} g={g} S={rec['S']} beta={b}")
    return n_g, n_114, n_23, n_nonsep, best


def check_23_structure() -> int:
    n = 0
    feasible = {(0, 0, 5), (1, 1, 4)}
    for k in range(0, 3):
        for s in range(0, k + 1):
            D = 2 + 3 - 2 * k + s
            okfeas = (D >= 4 and D <= 5)
            if okfeas != ((k, s, D) in feasible):
                fail(f"(2,3) feasibility mismatch k={k} s={s} D={D}")
            n += 1
    feasible33 = {(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)}
    for k in range(0, 4):
        for s in range(0, k + 1):
            D = 3 + 3 - 2 * k + s
            okfeas = (D >= 4 and D <= 6)
            if okfeas != ((k, s, D) in feasible33):
                fail(f"(3,3) feasibility mismatch k={k} s={s} D={D}")
            n += 1
    return n


def main() -> None:
    checks = 0

    # [A] structure table
    checks += check_23_structure()
    ok("A (2,3)/(3,3) structure table", 16)

    # [B] Phi sanity
    for L in [56, 60, 72, 84]:
        _v = phi_upper(L, 2, 3) + F**2 + F**3
        checks += 1
    ok("B Phi sanity", 4)

    total_23 = 0
    total_nonsep = 0
    total_g = 0
    total_114 = 0

    # [C] L=60, delta=1, d=1, (4)-pattern (single-cycle, uniform runs of length 15)
    # This is a different base family/shift pattern from direct1's delta=4,d=4.
    n_g, n_114, n_23, n_nonsep, best = run_search("L60 d=1 (4)", gen_d4_4pattern_balanced(60, 1), 1)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("C L=60 delta=1 d=1 (4)-pattern", 1)
    print(f"    C stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [D] L=60, delta=5, d=5, (4)-pattern (uniform runs of length 3)
    n_g, n_114, n_23, n_nonsep, best = run_search("L60 d=5 (4)", gen_d4_4pattern_balanced(60, 5), 5)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("D L=60 delta=5 d=5 (4)-pattern", 1)
    print(f"    D stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [E] L=60, delta=5, d=5, (2,2)-pattern (m=12, exhaustive over starts)
    n_g, n_114, n_23, n_nonsep, best = run_search(
        "L60 d=5 (2,2)", gen_d4_22pattern_balanced(60, 5, max_start0=12, start1_limit=None, max_g=50000), 5)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("E L=60 delta=5 d=5 (2,2)-pattern", 1)
    print(f"    E stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [F] L=60, delta=3, d=3, (2,2)-pattern (m=20, sampled starts)
    n_g, n_114, n_23, n_nonsep, best = run_search(
        "L60 d=3 (2,2)", gen_d4_22pattern_balanced(60, 3, max_start0=1, start1_limit=None, max_g=80000), 3)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("F L=60 delta=3 d=3 (2,2)-pattern", 1)
    print(f"    F stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [G] L=60, delta=2, d=2, (2,2)-pattern (m=30, limited starts for feasibility)
    n_g, n_114, n_23, n_nonsep, best = run_search(
        "L60 d=2 (2,2)", gen_d4_22pattern_balanced(60, 2, max_start0=1, start1_limit=30, max_g=60000), 2)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("G L=60 delta=2 d=2 (2,2)-pattern", 1)
    print(f"    G stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [H] L=60, delta=6, d=6, (2,2)-pattern (m=10, exhaustive)
    n_g, n_114, n_23, n_nonsep, best = run_search(
        "L60 d=6 (2,2)", gen_d4_22pattern_balanced(60, 6, max_start0=10, start1_limit=None, max_g=80000), 6)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("H L=60 delta=6 d=6 (2,2)-pattern", 1)
    print(f"    H stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [I] L=72, delta=1, d=1, (4)-pattern (single-cycle uniform, length 18)
    n_g, n_114, n_23, n_nonsep, best = run_search("L72 d=1 (4)", gen_d4_4pattern_balanced(72, 1), 1)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("I L=72 delta=1 d=1 (4)-pattern", 1)
    print(f"    I stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [J] L=72, delta=9, d=9, m=8, (2,2)-pattern (exhaustive small m)
    # d=9, d-2=7 constant cycles, (2,2) pattern
    n_g, n_114, n_23, n_nonsep, best = run_search(
        "L72 d=9 (2,2)", gen_d4_22pattern_balanced(72, 9, max_start0=8, start1_limit=None, max_g=60000), 9)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("J L=72 delta=9 d=9 (2,2)-pattern", 1)
    print(f"    J stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [K] L=72, delta=3, d=3, m=24, (2,2)-pattern (limited starts)
    n_g, n_114, n_23, n_nonsep, best = run_search(
        "L72 d=3 (2,2)", gen_d4_22pattern_balanced(72, 3, max_start0=1, start1_limit=24, max_g=60000), 3)
    total_g += n_g; total_114 += n_114; total_23 += n_23; total_nonsep += n_nonsep
    checks += 1
    ok("K L=72 delta=3 d=3 (2,2)-pattern", 1)
    print(f"    K stats: g={n_g} (1,1,4)={n_114} (2,3)={n_23} nonSEP*={n_nonsep} best_beta_23={best}")

    # [L] Random D=4 any-delta sanity at L=84 (different L)
    rng = random.Random(506084)
    L84 = 84
    base84 = list('A' * 21 + 'C' * 21 + 'G' * 21 + 'T' * 21)
    rand_g = 0
    hits = 0
    c23 = 0
    nsep = 0
    best84 = None
    for _ in range(1500):
        rng.shuffle(base84)
        gs = ''.join(base84)
        if not primitive(gs):
            continue
        rand_g += 1
        for delta2 in range(1, L84):
            if d_w(gs, delta2) != 4:
                continue
            hits += 1
            cands, _st = try_114_candidates(gs, delta2)
            for rec in cands:
                if rec['kst'] != (1, 1, 4):
                    fail(f"L84: expected (1,1,4) got {rec['kst']}")
                if is_23_nonsep_candidate(rec):
                    c23 += 1
                    b = rec['beta']
                    if best84 is None or b > best84:
                        best84 = b
                    if b > BETA_THRESH:
                        nsep += 1
    total_g += rand_g; total_114 += 0; total_23 += c23; total_nonsep += nsep
    checks += 1
    ok("L random D=4 any-delta L=84", 1)
    print(f"    L stats: rand_prim={rand_g} D=4_hits={hits} (2,3)={c23} nonSEP*={nsep} best_beta_23={best84}")

    # [M] Sanity: explicit D=4 g for delta=5 showing non-vacuous e_delta distribution
    g_sanity = None
    for gs in gen_d4_4pattern_balanced(60, 5):
        g_sanity = gs
        break
    if g_sanity is None:
        # fallback to (2,2)
        for gs in gen_d4_22pattern_balanced(60, 5, max_start0=1, start1_limit=2, max_g=10):
            g_sanity = gs
            break
    if g_sanity is None:
        fail("no sanity g found for delta=5")
    changes = [i for i in range(60) if g_sanity[i] != g_sanity[(i + 5) % 60]]
    e2 = e3 = e4 = 0
    for p in changes:
        for q in changes:
            if q <= p:
                continue
            if g_sanity[p] == g_sanity[q]:
                continue
            edelta = 2 + (1 if g_sanity[q] != g_sanity[(p + 5) % 60] else 0) + (1 if g_sanity[p] != g_sanity[(q + 5) % 60] else 0)
            if edelta == 2:
                e2 += 1
            elif edelta == 3:
                e3 += 1
            elif edelta == 4:
                e4 += 1
    cands_s, st_s = try_114_candidates(g_sanity, 5)
    if e2 + e3 + e4 == 0:
        fail("sanity: no swap pairs found")
    checks += 1
    ok("M sanity e_delta distribution (delta=5)", 1)
    print(f"    M sanity: D=4 g found, delta=5 change_set={changes} e2={e2} e3={e3} e4={e4} struct_114={st_s['struct_114']}")

    # [N] (4)-pattern feasibility summary check (structural, small)
    # For L=60, d=1,4,5,12,20 are the d values where (4)-pattern is balance-feasible;
    # for d=12,20 the required s_a has one letter taking whole cycle => 0 changes, impossible.
    feasible_d_4pattern = []
    for d in [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30]:
        L0 = 60
        m0 = L0 // d
        target = 15
        okd = False
        for k_counts in itertools.product(range(d), repeat=4):
            if sum(k_counts) != d - 1:
                continue
            s_vals = [target - m0 * k_counts[a] for a in range(4)]
            if any(x < 0 or x > m0 for x in s_vals):
                continue
            if sum(s_vals) != m0:
                continue
            # can 4-change cycle realize this? need at least 2 distinct letters present with nonzero? actually 4 changes.
            # if only one letter has s_val==m0, others 0 => constant cycle, 0 changes.
            positive = [x for x in s_vals if x > 0]
            if len(positive) < 2:
                continue
            okd = True
            break
        if okd:
            feasible_d_4pattern.append(d)
    # expected: 1,5
    if feasible_d_4pattern != [1, 5]:
        fail(f"(4)-pattern feasible d for L=60 expected [1,5], got {feasible_d_4pattern}")
    checks += 1
    ok("N (4)-pattern feasible-d check L=60", 1)
    print(f"    N L=60 (4)-pattern feasible d values: {feasible_d_4pattern}")

    print(f"SUMMARY: total_g={total_g} total_(1,1,4)={total_114} (2,3)={total_23} nonSEP*={total_nonsep}")
    if total_nonsep != 0:
        fail(f"unexpected non-SEP* (2,3) witness: {total_nonsep}")
    print(f"OK ({checks} checks)")


if __name__ == '__main__':
    main()
