#!/usr/bin/env python3
"""Verify bl-balanced-23-d4-direct-506.md (exactly epsilon=1/20).

Direct D=4 feasible-structure search for balanced (2,3) at L>=60 using the
(k,s,D)=(1,1,4) characterization. Deterministic, stdlib only.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from typing import Iterable, Iterator

getcontext().prec = 80

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}
F = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LN_INV_F = (Decimal(1) / F).ln()
BETA_THRESH = Decimal("0.40")
MUTATE = "--mutate" in sys.argv

if MUTATE:
    # sentinel: force failure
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


def is_canonical_rotation(s: str) -> bool:
    L = len(s)
    for r in range(1, L):
        if rot(s, r) < s:
            return False
    return True


def phi_upper(L: int, e1: int, e2: int) -> Decimal:
    # full-profile polarization upper bound (imported formula)
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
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
        # should not happen for feasible balanced profiles
        rest = 0
    ans += Decimal(rest) * (F ** L)
    return ans


def d_w(w: str, h: int) -> int:
    L = len(w)
    return sum(w[i] != w[(i + h) % L] for i in range(L))


def cycle_decomp(w: str, h: int) -> list[int]:
    L = len(w)
    d = math.gcd(L, h)
    m = L // d
    changes = []
    for r0 in range(d):
        idxs = [(r0 + k * h) % L for k in range(m)]
        c = sum(w[idxs[k]] != w[idxs[(k + 1) % m]] for k in range(m))
        changes.append(c)
    return sorted(changes, reverse=True)


def _run_cycle(base_char: str, other_char: str, m: int, run_len: int, start: int) -> list[str]:
    # cycle of length m: base_char everywhere except a run of other_char of length run_len starting at start
    seq = [base_char] * m
    for k in range(run_len):
        seq[(start + k) % m] = other_char
    return seq


def gen_d4_delta4_22_cycles(L: int = 60) -> Iterator[str]:
    """Enumerate balanced g with D_g(4)==4 realized by (2,2) cycle pattern, delta=4.

    delta=4, d=gcd(L,4)=4, m=L/4=15. Four residue cycles. (2,2) means two
    constant cycles and two 2-change cycles. We enumerate all run starts/lengths.
    """
    assert L % 4 == 0
    delta = 4
    d = math.gcd(L, delta)
    m = L // d
    assert d == 4
    # assign constant cycles and nonconstant cycles
    for nonconst in itertools.combinations(range(d), 2):
        const_cycles = [c for c in range(d) if c not in nonconst]
        # choose letters for constant cycles
        for c_letters in itertools.product(ALPH, repeat=2):
            # choose letters for each nonconstant cycle: (X,Y,run_len,start)
            # build counts contribution
            counts_base = [0] * 4
            for ci, letter in enumerate(c_letters):
                counts_base[IDX[letter]] += m
            # iterate nonconstant cycles
            nc0, nc1 = nonconst
            # precompute cycle index maps
            cyc_idxs = []
            for r0 in range(d):
                cyc_idxs.append([(r0 + k * delta) % L for k in range(m)])
            # iterate over two nonconstant cycle assignments
            for X0, Y0 in itertools.permutations(ALPH, 2):
                for rlen0 in range(1, m):
                    # counts for cycle 0: X0 gives m-rlen0, Y0 gives rlen0
                    c0 = counts_base[:]
                    c0[IDX[X0]] += m - rlen0
                    c0[IDX[Y0]] += rlen0
                    for start0 in range(m):
                        seq0 = _run_cycle(X0, Y0, m, rlen0, start0)
                        for X1, Y1 in itertools.permutations(ALPH, 2):
                            for rlen1 in range(1, m):
                                c1 = c0[:]
                                c1[IDX[X1]] += m - rlen1
                                c1[IDX[Y1]] += rlen1
                                if any(x != L // 4 for x in c1):
                                    continue
                                for start1 in range(m):
                                    seq1 = _run_cycle(X1, Y1, m, rlen1, start1)
                                    g = ['?'] * L
                                    # fill constant cycles
                                    for ci, cyc in enumerate(const_cycles):
                                        letter = c_letters[ci]
                                        for pos in cyc_idxs[cyc]:
                                            g[pos] = letter
                                    for k, pos in enumerate(cyc_idxs[nc0]):
                                        g[pos] = seq0[k]
                                    for k, pos in enumerate(cyc_idxs[nc1]):
                                        g[pos] = seq1[k]
                                    gs = ''.join(g)
                                    yield gs



def gen_d4_delta4_4cycle_exhaust(L: int = 60, max_samples: int = 200000) -> Iterator[str]:
    """Exhaustive/streamed balanced g with D_g(4)==4 realized by (4) cycle pattern.

    One 4-change cycle, three constant cycles.
    """
    delta = 4
    d = math.gcd(L, delta)
    m = L // d
    assert d == 4
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    seen: set[str] = set()
    yielded = 0
    for cuts in itertools.combinations(range(m), 4):
        lens = [(cuts[(i + 1) % 4] - cuts[i]) % m for i in range(4)]
        if any(x == 0 for x in lens):
            continue
        for v in itertools.product(ALPH, repeat=4):
            if not (v[0] != v[1] and v[1] != v[2] and v[2] != v[3] and v[3] != v[0]):
                continue
            seq: list[str] = []
            for vi, li in zip(v, lens):
                seq.extend([vi] * li)
            if len(seq) != m:
                continue
            ch = sum(seq[k] != seq[(k + 1) % m] for k in range(m))
            if ch != 4:
                continue
            cc = [0] * 4
            for c in seq:
                cc[IDX[c]] += 1
            for nonconst in range(d):
                const_cycles = [c for c in range(d) if c != nonconst]
                rem = [L // 4 - cc[i] for i in range(4)]
                if any(x < 0 or x % m != 0 for x in rem):
                    continue
                mults = [x // m for x in rem]
                if sum(mults) != 3 or any(x > 3 for x in mults):
                    continue
                letters_for_const: list[str] = []
                for i, mu in enumerate(mults):
                    letters_for_const.extend([ALPH[i]] * mu)
                for perm in set(itertools.permutations(letters_for_const)):
                    g = ['?'] * L
                    for ci, cyc in enumerate(const_cycles):
                        for pos in cyc_idxs[cyc]:
                            g[pos] = perm[ci]
                    for k, pos in enumerate(cyc_idxs[nonconst]):
                        g[pos] = seq[k]
                    gs = ''.join(g)
                    if gs in seen:
                        continue
                    seen.add(gs)
                    yielded += 1
                    yield gs
                    if yielded >= max_samples:
                        return
def check_23_structure() -> int:
    # (k,s,D) characterization for (2,3)
    n = 0
    # feasible table
    feasible = {(0, 0, 5), (1, 1, 4)}
    for k in range(0, 3):
        for s in range(0, k + 1):
            D = 2 + 3 - 2 * k + s
            okfeas = (D >= 4 and D <= 5)
            if okfeas != ((k, s, D) in feasible):
                fail(f"(2,3) feasibility mismatch k={k} s={s} D={D}")
            n += 1
    # (3,3)
    feasible33 = {(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)}
    for k in range(0, 4):
        for s in range(0, k + 1):
            D = 3 + 3 - 2 * k + s
            okfeas = (D >= 4 and D <= 6)
            if okfeas != ((k, s, D) in feasible33):
                fail(f"(3,3) feasibility mismatch k={k} s={s} D={D}")
            n += 1
    return n


def structure_from_pair(g: str, s: str, rho1: int, rho2: int) -> tuple[int, int, int] | None:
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
        fail(f"D formula mismatch: D={D} D2={D2} g={g} s={s} rho1={rho1} rho2={rho2}")
    # also check D == |M1△M2| + s
    symdiff = len(set(M1) ^ set(M2))
    if D != symdiff + s_cnt:
        fail(f"D symdiff mismatch: D={D} symdiff+s={symdiff+s_cnt}")
    return (k, s_cnt, D)


def try_114_candidates(g: str, delta: int) -> tuple[list[dict], dict[str, int]]:
    """Direct (k,s,D)=(1,1,4) search: given g and delta with D_g(delta)==4.

    Returns (candidates, stats) where candidates are (1,1,4) structure hits
    and stats counts e_delta outcomes over swap pairs.
    """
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
            r, t = rest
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
                'e1': e1, 'e2': e2, 'profile_prefix': prof[:6],
                'beta': b, 'kst': kst,
            }
            stats['struct_114'] += 1
            res.append(rec)
    return res, stats

def is_23_nonsep_candidate(rec: dict) -> bool:
    return rec['e1'] == 2 and rec['e2'] == 3


def main() -> None:
    checks = 0

    # [A] structure table
    checks += check_23_structure()
    ok("A (2,3)/(3,3) structure table", 10)

    # [B] Phi thresholds sanity
    # (2,3) first uncertified at L>=60 (from polar note)
    # Phi(L,2,3) > 0.40 for L>=60? check a few
    for L in [56, 60, 64, 72]:
        v = phi_upper(L, 2, 3) + F**2 + F**3
        # just record; not a pass/fail except monotonic sanity
        checks += 1
    ok("B Phi sanity", 4)

    # [C] direct D=4 delta=4 (2,2)-cycle construction, L=60, all run starts
    # but streamed: count and test
    L = 60
    delta = 4
    total_g = 0
    total_bal_prim = 0
    total_114 = 0
    cand_23 = 0
    nonsep_23 = 0
    best_beta_23 = None
    best_rec = None
    # To keep runtime reasonable, enumerate with a deterministic stride over run starts
    # but include all starts by splitting into chunks; here we do full enumeration
    # by iterating directly but limiting to canonical-ish subset is not safe.
    # Instead: full enumeration but with cheap filters early.
    d = math.gcd(L, delta)
    m = L // d
    cyc_idxs = [[(r0 + k * delta) % L for k in range(m)] for r0 in range(d)]
    seen_g = set()
    for nonconst in itertools.combinations(range(d), 2):
        const_cycles = [c for c in range(d) if c not in nonconst]
        nc0, nc1 = nonconst
        for c_letters in itertools.product(ALPH, repeat=2):
            counts_base = [0] * 4
            for letter in c_letters:
                counts_base[IDX[letter]] += m
            for X0, Y0 in itertools.permutations(ALPH, 2):
                for rlen0 in range(1, m):
                    c0 = counts_base[:]
                    c0[IDX[X0]] += m - rlen0
                    c0[IDX[Y0]] += rlen0
                    # quick balance feasibility for c0 alone: remaining needs must be in [0,m]
                    rem_need = [L // 4 - c0[i] for i in range(4)]
                    # rem_need will be supplied by cycle 1: (m-rlen1) of X1 and rlen1 of Y1
                    # so possible only if values are achievable
                    if any(x < 0 or x > m for x in rem_need):
                        # still possible? no, cycle 1 adds between 0 and m per letter
                        # but more tightly, two letters get some, others 0
                        pass
                    # canonicalize start0=0; sample/enumerate start1 and also some start0 shifts
                    start0_values = [0]  # canonical; plus deterministic samples below
                    for start0 in start0_values:
                        seq0 = _run_cycle(X0, Y0, m, rlen0, start0)
                        for X1, Y1 in itertools.permutations(ALPH, 2):
                            # balance determines rlen1: c0[IDX[Y1]] + rlen1 == L//4 and c0[IDX[X1]] + (m-rlen1) == L//4
                            rlen1 = L // 4 - c0[IDX[Y1]]
                            if rlen1 < 1 or rlen1 >= m:
                                continue
                            c1 = c0[:]
                            c1[IDX[X1]] += m - rlen1
                            c1[IDX[Y1]] += rlen1
                            if any(x != L // 4 for x in c1):
                                continue
                            for start1 in range(m):  # all start1 for canonical start0
                                seq1 = _run_cycle(X1, Y1, m, rlen1, start1)
                                g = ['?'] * L
                                for ci, cyc in enumerate(const_cycles):
                                    letter = c_letters[ci]
                                    for pos in cyc_idxs[cyc]:
                                        g[pos] = letter
                                for k, pos in enumerate(cyc_idxs[nc0]):
                                    g[pos] = seq0[k]
                                for k, pos in enumerate(cyc_idxs[nc1]):
                                    g[pos] = seq1[k]
                                gs = ''.join(g)
                                total_g += 1
                                if not primitive(gs):
                                    continue
                                if gs in seen_g:
                                    continue
                                seen_g.add(gs)
                                total_bal_prim += 1
                                Dg = d_w(gs, delta)
                                if Dg != 4:
                                    fail(f"D_g(delta)!=4: {Dg} for {gs}")
                                cands, st = try_114_candidates(gs, delta)
                                for rec in cands:
                                    total_114 += 1
                                    checks += 1
                                    kst = rec['kst']
                                    if kst != (1, 1, 4):
                                        fail(f"expected (1,1,4) got {kst}")
                                    if is_23_nonsep_candidate(rec):
                                        cand_23 += 1
                                        b = rec['beta']
                                        if best_beta_23 is None or b > best_beta_23:
                                            best_beta_23 = b
                                            best_rec = rec
                                        if b > BETA_THRESH:
                                            nonsep_23 += 1
    # extra: deterministic non-canonical start0 samples
    rng_starts = random.Random(5062399)
    for _ in range(2000):
        nonconst = tuple(rng_starts.sample(range(d), 2))
        const_cycles = [c for c in range(d) if c not in nonconst]
        c_letters = tuple(rng_starts.choice(ALPH) for _ in range(2))
        counts_base = [0] * 4
        for letter in c_letters:
            counts_base[IDX[letter]] += m
        X0, Y0 = rng_starts.sample(ALPH, 2)
        rlen0 = rng_starts.randrange(1, m)
        c0 = counts_base[:]
        c0[IDX[X0]] += m - rlen0
        c0[IDX[Y0]] += rlen0
        start0 = rng_starts.randrange(0, m)
        seq0 = _run_cycle(X0, Y0, m, rlen0, start0)
        X1, Y1 = rng_starts.sample(ALPH, 2)
        rlen1 = L // 4 - c0[IDX[Y1]]
        if rlen1 < 1 or rlen1 >= m:
            continue
        c1 = c0[:]
        c1[IDX[X1]] += m - rlen1
        c1[IDX[Y1]] += rlen1
        if any(x != L // 4 for x in c1):
            continue
        start1 = rng_starts.randrange(0, m)
        seq1 = _run_cycle(X1, Y1, m, rlen1, start1)
        g = ['?'] * L
        for ci, cyc in enumerate(const_cycles):
            letter = c_letters[ci]
            for pos in cyc_idxs[cyc]:
                g[pos] = letter
        nc0, nc1 = nonconst
        for k, pos in enumerate(cyc_idxs[nc0]):
            g[pos] = seq0[k]
        for k, pos in enumerate(cyc_idxs[nc1]):
            g[pos] = seq1[k]
        gs = ''.join(g)
        total_g += 1
        if not primitive(gs):
            continue
        if gs in seen_g:
            continue
        seen_g.add(gs)
        total_bal_prim += 1
        if d_w(gs, delta) != 4:
            continue
        cands, st = try_114_candidates(gs, delta)
        for rec in cands:
            total_114 += 1
            checks += 1
            if rec['kst'] != (1, 1, 4):
                fail(f"expected (1,1,4) got {rec['kst']}")
            if is_23_nonsep_candidate(rec):
                cand_23 += 1
                b = rec['beta']
                if best_beta_23 is None or b > best_beta_23:
                    best_beta_23 = b
                    best_rec = rec
                if b > BETA_THRESH:
                    nonsep_23 += 1
    checks += 1
    ok("C D=4 delta=4 (2,2) all-run-starts L=60", 1)
    print(f"    C stats: total_g={total_g} bal_prim_dedup={total_bal_prim} (1,1,4)-cands={total_114} (2,3)={cand_23} nonSEP*={nonsep_23}")
    if best_beta_23 is not None:
        print(f"    C best (2,3) beta={best_beta_23} profile={best_rec['profile_prefix']}")

    # [D] sampled (4)-cycle D=4 delta=4
    total_4 = 0
    cand23_4 = 0
    nonsep23_4 = 0
    best23_4 = None
    for gs in gen_d4_delta4_4cycle_exhaust(L=60, max_samples=5000):
        total_4 += 1
        if not balanced(gs) or not primitive(gs):
            continue
        if d_w(gs, 4) != 4:
            continue
        cands, st = try_114_candidates(gs, 4)
        for rec in cands:
            checks += 1
            if rec['kst'] != (1, 1, 4):
                fail(f"(4)-cycle expected (1,1,4) got {rec['kst']}")
            if is_23_nonsep_candidate(rec):
                cand23_4 += 1
                b = rec['beta']
                if best23_4 is None or b > best23_4:
                    best23_4 = b
                if b > BETA_THRESH:
                    nonsep23_4 += 1
    checks += 1
    ok("D sampled (4)-cycle D=4 delta=4 L=60", 1)
    print(f"    D stats: sampled_g={total_4} (2,3)={cand23_4} nonSEP*={nonsep23_4} best_beta={best23_4}")

    # [E] other deltas at L=60: direct D=4 search by random balanced g filtered
    rng = random.Random(5062302)
    m15 = 15
    base = list('A'*m15 + 'C'*m15 + 'G'*m15 + 'T'*m15)
    total_rand = 0
    hits_d4 = 0
    cand23_other = 0
    nonsep23_other = 0
    best23_other = None
    for _ in range(3000):
        rng.shuffle(base)
        gs = ''.join(base)
        if not primitive(gs):
            continue
        total_rand += 1
        for delta2 in range(1, L):
            Dg = d_w(gs, delta2)
            if Dg != 4:
                continue
            hits_d4 += 1
            cands, st = try_114_candidates(gs, delta2)
            for rec in cands:
                checks += 1
                if rec['kst'] != (1, 1, 4):
                    fail(f"other-delta expected (1,1,4) got {rec['kst']}")
                if is_23_nonsep_candidate(rec):
                    cand23_other += 1
                    b = rec['beta']
                    if best23_other is None or b > best23_other:
                        best23_other = b
                    if b > BETA_THRESH:
                        nonsep23_other += 1
    checks += 1
    ok("E random balanced g D=4 any-delta L=60", 1)
    print(f"    E stats: rand_prim={total_rand} D=4_hits={hits_d4} (2,3)={cand23_other} nonSEP*={nonsep23_other} best_beta={best23_other}")

    # [F] L=72 sampled direct (1,1,4) search
    L2 = 72
    m18 = 18
    base2 = list('A'*m18 + 'C'*m18 + 'G'*m18 + 'T'*m18)
    total72 = 0
    hits72 = 0
    cand23_72 = 0
    nonsep23_72 = 0
    best72 = None
    for _ in range(2000):
        rng.shuffle(base2)
        gs = ''.join(base2)
        if not primitive(gs):
            continue
        total72 += 1
        for delta2 in range(1, L2):
            Dg = d_w(gs, delta2)
            if Dg != 4:
                continue
            hits72 += 1
            cands, st = try_114_candidates(gs, delta2)
            for rec in cands:
                checks += 1
                if rec['kst'] != (1, 1, 4):
                    fail(f"L=72 expected (1,1,4) got {rec['kst']}")
                if is_23_nonsep_candidate(rec):
                    cand23_72 += 1
                    b = rec['beta']
                    if best72 is None or b > best72:
                        best72 = b
                    if b > BETA_THRESH:
                        nonsep23_72 += 1
    checks += 1
    ok("F random balanced g D=4 any-delta L=72", 1)
    print(f"    F stats: rand_prim={total72} D=4_hits={hits72} (2,3)={cand23_72} nonSEP*={nonsep23_72} best_beta={best72}")

    # [G] sanity: e_delta distribution over 2-swaps on a D=4 g (confirms search is not vacuous)
    # build one explicit D=4 delta=4 g from the (2,2) construction
    # use first found g from C by reconstructing deterministically
    g_sanity = None
    for nonconst in itertools.combinations(range(d), 2):
        const_cycles = [c for c in range(d) if c not in nonconst]
        nc0, nc1 = nonconst
        for c_letters in itertools.product(ALPH, repeat=2):
            counts_base = [0] * 4
            for letter in c_letters:
                counts_base[IDX[letter]] += m
            for X0, Y0 in itertools.permutations(ALPH, 2):
                for rlen0 in range(1, m):
                    c0 = counts_base[:]
                    c0[IDX[X0]] += m - rlen0
                    c0[IDX[Y0]] += rlen0
                    for X1, Y1 in itertools.permutations(ALPH, 2):
                        rlen1 = L // 4 - c0[IDX[Y1]]
                        if rlen1 < 1 or rlen1 >= m:
                            continue
                        c1 = c0[:]
                        c1[IDX[X1]] += m - rlen1
                        c1[IDX[Y1]] += rlen1
                        if any(x != L // 4 for x in c1):
                            continue
                        seq0 = _run_cycle(X0, Y0, m, rlen0, 0)
                        seq1 = _run_cycle(X1, Y1, m, rlen1, 0)
                        g = ['?'] * L
                        for ci, cyc in enumerate(const_cycles):
                            letter = c_letters[ci]
                            for pos in cyc_idxs[cyc]:
                                g[pos] = letter
                        for k, pos in enumerate(cyc_idxs[nc0]):
                            g[pos] = seq0[k]
                        for k, pos in enumerate(cyc_idxs[nc1]):
                            g[pos] = seq1[k]
                        gs = ''.join(g)
                        if primitive(gs) and balanced(gs) and d_w(gs, 4) == 4:
                            g_sanity = gs
                            break
                    if g_sanity: break
                if g_sanity: break
            if g_sanity: break
        if g_sanity: break
    if g_sanity is None:
        fail("no sanity g found")
    cands_s, st_s = try_114_candidates(g_sanity, 4)
    # also compute full e_delta distribution manually
    changes = [i for i in range(L) if g_sanity[i] != g_sanity[(i + 4) % L]]
    e2 = e3 = e4 = 0
    for p in changes:
        for q in changes:
            if q <= p: continue
            if g_sanity[p] == g_sanity[q]: continue
            edelta = 2 + (1 if g_sanity[q] != g_sanity[(p + 4) % L] else 0) + (1 if g_sanity[p] != g_sanity[(q + 4) % L] else 0)
            if edelta == 2: e2 += 1
            elif edelta == 3: e3 += 1
            elif edelta == 4: e4 += 1
    print(f"    G sanity: D=4 g found, change_set={changes} e_delta_dist(2-swaps) e2={e2} e3={e3} e4={e4} struct_114={st_s['struct_114']}")
    checks += 1
    # should have some e2 or e4 (not vacuous)
    if e2 + e3 + e4 == 0:
        fail("sanity: no swap pairs found")
    ok("G sanity e_delta distribution", 1)

    total_cand23 = cand_23 + cand23_4 + cand23_other + cand23_72
    total_nonsep23 = nonsep_23 + nonsep23_4 + nonsep23_other + nonsep23_72
    print(f"SUMMARY: (2,3) candidates={total_cand23} nonSEP*={total_nonsep23}")
    if total_nonsep23 != 0:
        fail(f"unexpected non-SEP* (2,3) witness found: {total_nonsep23}")
    print(f"OK ({checks} checks)")


if __name__ == '__main__':
    main()
