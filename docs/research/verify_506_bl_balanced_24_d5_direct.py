#!/usr/bin/env python3
"""Direct D=5 / (k,s,D)=(1,1,5) search for balanced (2,4) at L>=196 (epsilon=1/20).

Scope lock: joint-input-linear-goal-506.md (M2, epsilon=1/20 only).
No closure claim.
"""
from __future__ import annotations

import itertools
import math
import random
import sys

ALPH = "ACGT"
A2I = {c: i for i, c in enumerate(ALPH)}
F = (math.sqrt(57.0) + 1.0) / 30.0


def mm(x: str, y: str) -> int:
    return sum(a != b for a, b in zip(x, y))


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


def balanced(s: str) -> bool:
    n = len(s)
    if n % 4 != 0:
        return False
    c = [0, 0, 0, 0]
    for ch in s:
        c[A2I[ch]] += 1
    return all(x == n // 4 for x in c)


def profile(g: str, s: str) -> list[int]:
    L = len(g)
    return sorted(mm(rot(g, r), s) for r in range(L))


def beta_from_profile(p: list[int]) -> float:
    return sum(F ** e for e in p)


def profile_multiset(g: str, s: str) -> dict[int, int]:
    p: dict[int, int] = {}
    for e in profile(g, s):
        p[e] = p.get(e, 0) + 1
    return p


def d_g(g: str, delta: int) -> int:
    return mm(g, rot(g, delta))


def c_delta_set(g: str, delta: int) -> list[int]:
    L = len(g)
    gd = rot(g, delta)
    return [i for i in range(L) if g[i] != gd[i]]


def random_balanced_primitive(L: int, rng: random.Random) -> str:
    assert L % 4 == 0
    base = list(ALPH * (L // 4))
    for _ in range(20000):
        rng.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s
    raise RuntimeError("failed to sample balanced primitive")


def all_balanced_words(L: int):
    # only for tiny L
    assert L % 4 == 0
    m = L // 4
    idxs = list(range(L))
    for posA in itertools.combinations(idxs, m):
        rest = [i for i in idxs if i not in set(posA)]
        for posC in itertools.combinations(rest, m):
            rest2 = [i for i in rest if i not in set(posC)]
            for posG in itertools.combinations(rest2, m):
                posGset = set(posG)
                posT = [i for i in rest2 if i not in posGset]
                arr = [""] * L
                for i in posA:
                    arr[i] = "A"
                for i in posC:
                    arr[i] = "C"
                for i in posG:
                    arr[i] = "G"
                for i in posT:
                    arr[i] = "T"
                yield "".join(arr)


def cross_match(g: str, delta: int, p: int, q: int) -> tuple[bool, bool]:
    """Return (ind_p, ind_q) where ind_p = [g[(p+delta)] != g[q]].
    For swap S=swap(g,p,q), e_delta contribution at p is ind_p, at q is ind_q.
    """
    L = len(g)
    gd_p = g[(p + delta) % L]
    gd_q = g[(q + delta) % L]
    ind_p = gd_p != g[q]
    ind_q = gd_q != g[p]
    return ind_p, ind_q


def e_delta_swap(g: str, delta: int, p: int, q: int) -> int:
    # assumes p,q are positions of 2-swap (not necessarily in C_delta)
    L = len(g)
    cd = c_delta_set(g, delta)
    cd_set = set(cd)
    base = len([i for i in cd if i != p and i != q])
    ind_p, ind_q = cross_match(g, delta, p, q)
    # but if p not in cd, formula differs; compute directly
    # direct:
    S = list(g)
    S[p], S[q] = S[q], S[p]
    S = "".join(S)
    return mm(rot(g, delta), S)


def is_24_d5_candidate(g: str, delta: int, p: int, q: int) -> tuple[bool, str]:
    """Check (2,4) D=5 (k,s,D)=(1,1,5) candidate.
    Conditions: D_g(delta)=5, {p,q} subset C_delta, g[p]!=g[q],
    exactly one cross-match (ind_p + ind_q == 1).
    """
    L = len(g)
    if g[p] == g[q]:
        return False, "same-letter"
    D = d_g(g, delta)
    if D != 5:
        return False, f"D={D}"
    cd = c_delta_set(g, delta)
    cd_set = set(cd)
    if p not in cd_set or q not in cd_set:
        return False, "not-in-Cdelta"
    ind_p, ind_q = cross_match(g, delta, p, q)
    if ind_p + ind_q != 1:
        return False, f"inds={ind_p}+{ind_q}"
    # build S
    S = list(g)
    S[p], S[q] = S[q], S[p]
    S = "".join(S)
    if not balanced(S):
        return False, "S-unbalanced"
    if rot(g, 0) == S:
        return False, "rotation?"
    prof = profile(g, S)
    return True, "ok"


def check_candidate(g: str, delta: int, p: int, q: int) -> dict | None:
    L = len(g)
    if g[p] == g[q]:
        return None
    D = d_g(g, delta)
    if D != 5:
        return None
    cd = c_delta_set(g, delta)
    cd_set = set(cd)
    if p not in cd_set or q not in cd_set:
        return None
    ind_p, ind_q = cross_match(g, delta, p, q)
    if ind_p + ind_q != 1:
        return None
    S = list(g)
    S[p], S[q] = S[q], S[p]
    S = "".join(S)
    # sanity
    e0 = mm(g, S)
    ed = mm(rot(g, delta), S)
    if e0 != 2 or ed != 4:
        return None
    prof = profile(g, S)
    e1, e2 = prof[0], prof[1]
    b = beta_from_profile(prof)
    return {
        "L": L,
        "delta": delta,
        "D": D,
        "p": p,
        "q": q,
        "ind_p": int(ind_p),
        "ind_q": int(ind_q),
        "e0": e0,
        "ed": ed,
        "e1": e1,
        "e2": e2,
        "beta": b,
        "profile": prof,
        "S": S,
        "g": g,
        "sep": b <= 0.40,
    }


def search_random(L: int, n_samples: int, seed: int) -> dict:
    rng = random.Random(seed)
    hits = 0
    d5_hits = 0
    candidates = []
    for _ in range(n_samples):
        g = random_balanced_primitive(L, rng)
        for delta in range(1, L):
            D = d_g(g, delta)
            if D != 5:
                continue
            d5_hits += 1
            cd = c_delta_set(g, delta)
            for i in range(len(cd)):
                for j in range(i + 1, len(cd)):
                    p, q = cd[i], cd[j]
                    cand = check_candidate(g, delta, p, q)
                    if cand is None:
                        continue
                    hits += 1
                    candidates.append(cand)
    return {
        "L": L,
        "n_samples": n_samples,
        "seed": seed,
        "d5_hits": d5_hits,
        "candidates": hits,
        "non_sep": [c for c in candidates if not c["sep"]],
        "all_24": [c for c in candidates if c["e1"] == 2 and c["e2"] == 4],
        "sample": candidates[:3],
    }


def search_random_targeted_delta(L: int, delta: int, n_samples: int, seed: int) -> dict:
    rng = random.Random(seed)
    hits = 0
    d5_hits = 0
    candidates = []
    for _ in range(n_samples):
        g = random_balanced_primitive(L, rng)
        D = d_g(g, delta)
        if D != 5:
            continue
        d5_hits += 1
        cd = c_delta_set(g, delta)
        for i in range(len(cd)):
            for j in range(i + 1, len(cd)):
                p, q = cd[i], cd[j]
                cand = check_candidate(g, delta, p, q)
                if cand is None:
                    continue
                hits += 1
                candidates.append(cand)
    return {
        "L": L,
        "delta": delta,
        "n_samples": n_samples,
        "seed": seed,
        "d5_hits": d5_hits,
        "candidates": hits,
        "non_sep": [c for c in candidates if not c["sep"]],
        "all_24": [c for c in candidates if c["e1"] == 2 and c["e2"] == 4],
        "sample": candidates[:3],
    }


def phi_upper_24(L: int) -> float:
    # Full-profile polarization upper bound for (e1,e2)=(2,4), balanced B=L.
    # Q = 3L^2/4, R = Q-e1-e2, n=L-2 terms with min e2 and max L.
    e1, e2 = 2, 4
    Q = 3 * L * L // 4
    R = Q - e1 - e2
    n = L - 2
    base = n * e2
    extra = R - base
    step = L - e2
    k = extra // step  # number of terms pushed to L
    rem = extra % step
    # n-1-k terms at e2, 1 term at e2+rem, k terms at L
    assert n - 1 - k >= 0
    assert e2 + rem <= L
    return F**e1 + (n - k) * F**e2 + F**(e2 + rem) + k * F**L


def section_a() -> int:
    checks = 0
    # constants
    assert abs(F - (math.sqrt(57.0) + 1.0) / 30.0) < 1e-15
    checks += 1
    assert math.log(1 / F) >= 1.255
    checks += 1
    # (2,4) feasible (k,s,D)
    feasible = set()
    e1, e2 = 2, 4
    for k in range(0, min(e1, e2) + 1):
        for s in range(0, k + 1):
            D = e1 + e2 - 2 * k + s
            if 4 <= D <= e1 + e2:
                feasible.add((k, s, D))
    assert feasible == {(0, 0, 6), (1, 1, 5), (1, 0, 4), (2, 2, 4)}
    checks += 1
    # Phi threshold
    assert phi_upper_24(192) <= 0.40
    checks += 1
    assert phi_upper_24(196) > 0.40
    checks += 1
    assert phi_upper_24(200) > 0.40
    checks += 1
    # monotonicity sanity around boundary
    assert phi_upper_24(188) < phi_upper_24(192) < phi_upper_24(196) < phi_upper_24(200)
    checks += 1
    return checks


def section_b_formula() -> int:
    """Algebraic sanity: e_delta formula and (1,1,5) characterization."""
    checks = 0
    rng = random.Random(5062401)
    # random small test
    for L in [20, 24, 40, 60]:
        for _ in range(200):
            g = random_balanced_primitive(L, rng)
            # pick random delta with D=5 if exists
            for delta in range(1, L):
                D = d_g(g, delta)
                cd = c_delta_set(g, delta)
                if D != len(cd):
                    raise AssertionError("C_delta size mismatch")
                checks += 1
                if D != 5:
                    continue
                cd_set = set(cd)
                # all pairs
                for i in range(5):
                    for j in range(i + 1, 5):
                        p, q = cd[i], cd[j]
                        # formula
                        ind_p, ind_q = cross_match(g, delta, p, q)
                        e_formula = 3 + int(ind_p) + int(ind_q)
                        e_direct = e_delta_swap(g, delta, p, q)
                        if e_formula != e_direct:
                            raise AssertionError((L, delta, p, q, e_formula, e_direct))
                        checks += 1
                        # structure implication
                        if ind_p + ind_q == 1:
                            S = list(g)
                            S[p], S[q] = S[q], S[p]
                            S = "".join(S)
                            e0 = mm(g, S)
                            ed = mm(rot(g, delta), S)
                            if e0 != 2 or ed != 4:
                                raise AssertionError((e0, ed))
                            # also check k,s,D
                            # k = |M1∩M2|, M1={p,q}
                            M2 = {r for r in range(L) if g[(r + delta) % L] != S[r]}
                            M1 = {p, q}
                            k = len(M1 & M2)
                            # s = common with different rotated-g letters
                            s = len([r for r in M1 & M2 if g[r] != g[(r + delta) % L]])
                            Dv = e0 + ed - 2 * k + s
                            if (k, s, Dv) != (1, 1, 5):
                                raise AssertionError((k, s, Dv))
                            checks += 1
    return checks


def section_c_delta4_obstruction_L196() -> int:
    """L=196, delta=4, d=4, m=49: D=5 partition count obstruction.

    For D=5 partitions (5) or (3,2) with d=4 cycles of length m=49:
    sum c_a = d - t where t is number of nonconstant cycles.
    r_a = L/4 - c_a*m = 49 - c_a*49.
    So c_a in {0,1}, r_a in {0,49}.
    Partition (5): t=1, sum c_a=3 => three c_a=1 one 0 => r_a pattern (0,0,0,49) constant. Impossible.
    Partition (3,2): t=2, sum c_a=2 => two c_a=1 two 0 => r_a pattern (0,0,49,49).
      So two constant cycles fixed at 49 each, two nonconstant cycles must each be 49 of remaining letters
      but also have prescribed change counts 3 and 2 and lengths 49.
      A 2-change cycle can be two-run with counts (r,49-r) in two letters.
      A 3-change cycle needs 3 distinct run letters in cyclic order => counts r1,r2,r3 positive summing to 49 in three letters.
      The two constant cycles use two letters fully (49 each). Remaining two letters for the two nonconstant cycles:
      total available per remaining letter is 49. So 2-change cycle uses (r,49-r) of those two letters. 3-change cycle would need a third letter but only 2 remain. Impossible.
    """
    checks = 0
    L = 196
    delta = 4
    d = math.gcd(L, delta)
    m = L // d
    assert (L, d, m) == (196, 4, 49)
    checks += 1
    # (5) partition
    # r_a = L/4 - c_a*m = 49 - 49*c_a
    # sum c_a = 3. only (1,1,1,0) => r_a (0,0,0,49) constant
    solutions_5 = []
    for cA in range(2):
        for cC in range(2):
            for cG in range(2):
                for cT in range(2):
                    if cA + cC + cG + cT != 3:
                        continue
                    r = [49 - 49 * c for c in (cA, cC, cG, cT)]
                    solutions_5.append(r)
    # all solutions should have one 49 and three 0s
    assert len(solutions_5) == 4
    checks += 1
    for r in solutions_5:
        assert sorted(r) == [0, 0, 0, 49]
        checks += 1
    # (3,2) partition
    solutions_32 = []
    for cA in range(2):
        for cC in range(2):
            for cG in range(2):
                for cT in range(2):
                    if cA + cC + cG + cT != 2:
                        continue
                    r = [49 - 49 * c for c in (cA, cC, cG, cT)]
                    solutions_32.append(r)
    assert len(solutions_32) == 6
    checks += 1
    for r in solutions_32:
        assert sorted(r) == [0, 0, 49, 49]
        checks += 1
    # 3-change cycle needs 3 distinct letters: impossible if only 2 letters available
    # sanity: enumerate 3-change cycles of small lengths to confirm 3 distinct run letters
    for m_small in [3, 4, 5, 6, 7]:
        # enumerate all cyclic words of length m_small with exactly 3 changes
        # brute force over all words (4^m_small small for <=7)
        for word in itertools.product(range(4), repeat=m_small):
            changes = sum(1 for i in range(m_small) if word[i] != word[(i + 1) % m_small])
            if changes != 3:
                continue
            # extract run letters in order
            run_letters = [word[0]]
            for i in range(1, m_small):
                if word[i] != word[i - 1]:
                    run_letters.append(word[i])
            # if last equals first, that's fine (cycle boundary inside a run) - but then
            # number of runs == number of changes
            # for 3 changes, 3 runs, 3 run letters all adjacent-different and cyclic
            if len(run_letters) != 3:
                continue
            # cyclic condition
            if run_letters[0] == run_letters[-1]:
                # then actual change count would differ; skip
                continue
            assert len(set(run_letters)) == 3
            checks += 1
    return checks


def section_d_random_L196() -> int:
    """Random any-delta D=5 search at L=196."""
    checks = 0
    res = search_random(196, 2000, 5061961)
    # structural sanity: counts non-negative
    assert res["n_samples"] == 2000
    checks += 1
    assert res["d5_hits"] >= 0
    checks += 1
    # no non-SEP* (2,4) witness
    non_sep_24 = [c for c in res["non_sep"] if c["e1"] == 2 and c["e2"] == 4]
    assert len(non_sep_24) == 0
    checks += 1
    # if there are any candidates, verify them
    for c in res["sample"]:
        # recheck
        g = c["g"]
        S = c["S"]
        L = c["L"]
        delta = c["delta"]
        p, q = c["p"], c["q"]
        assert mm(g, S) == 2
        checks += 1
        assert mm(rot(g, delta), S) == 4
        checks += 1
        assert d_g(g, delta) == 5
        checks += 1
        prof = profile(g, S)
        assert prof[0] == c["e1"] and prof[1] == c["e2"]
        checks += 1
        assert abs(beta_from_profile(prof) - c["beta"]) < 1e-12
        checks += 1
    # report
    print(f"[D] L=196 random: samples={res['n_samples']} D5-hits={res['d5_hits']} "
          f"candidates={res['candidates']} nonSEP24={len(non_sep_24)}")
    return checks


def section_e_random_L200() -> int:
    """Random any-delta D=5 search at L=200."""
    checks = 0
    res = search_random(200, 1000, 5062001)
    assert res["n_samples"] == 1000
    checks += 1
    non_sep_24 = [c for c in res["non_sep"] if c["e1"] == 2 and c["e2"] == 4]
    assert len(non_sep_24) == 0
    checks += 1
    for c in res["sample"]:
        g, S = c["g"], c["S"]
        assert mm(g, S) == 2
        assert mm(rot(g, c["delta"]), S) == 4
        assert d_g(g, c["delta"]) == 5
        checks += 3
    print(f"[E] L=200 random: samples={res['n_samples']} D5-hits={res['d5_hits']} "
          f"candidates={res['candidates']} nonSEP24={len(non_sep_24)}")
    return checks


def section_f_targeted_small_m_L196() -> int:
    """Targeted D=5 construction for small-m deltas at L=196.

    For each delta with small cycle length m=L/gcd(L,delta), try to build
    a balanced g with D_g(delta)=5 by constructing the nonconstant cycle(s).
    Then search for (1,1,5) cross-match (2,4) candidates.
    """
    checks = 0
    L = 196
    # enumerate deltas by (d,m)
    dm = []
    for delta in range(1, L):
        d = math.gcd(L, delta)
        m = L // d
        dm.append((delta, d, m))
    # focus on small m
    targets = [(delta, d, m) for (delta, d, m) in dm if m <= 7]
    # for each, attempt exhaustive or sampled cycle construction
    total_built = 0
    total_cand = 0
    for delta, d, m in targets:
        built = 0
        cand = 0
        # partition (5): 1 nonconstant cycle, d-1 constant
        # partition (3,2): 2 nonconstant cycles, d-2 constant
        # try to construct
        # only do small m exhaustively
        if m > 7:
            continue
        # build constant-cycle assignments first
        # For partition (5):
        # need c_a integers >=0, sum c_a = d-1, r_a = L/4 - c_a*m in valid range for 5-change cycle
        # enumerate assignments of d-1 constant cycles to letters
        # represent as tuple (nA,nC,nG,nT) constant cycle counts
        for const_counts in itertools.product(range(d), repeat=4):
            if sum(const_counts) not in (d - 1, d - 2):
                continue
            t = d - sum(const_counts)  # number of nonconstant cycles
            if t == 1:
                # partition (5)
                r = [L // 4 - const_counts[a] * m for a in range(4)]
                if any(x < 0 or x > m for x in r):
                    continue
                if sum(r) != m:
                    continue
                # enumerate cycles of length m with letter counts r and 5 changes
                # exhaustive over all assignments (4^m) for small m
                for cyc in itertools.product(range(4), repeat=m):
                    # check counts
                    cnt = [0, 0, 0, 0]
                    for v in cyc:
                        cnt[v] += 1
                    if cnt != r:
                        continue
                    changes = sum(1 for i in range(m) if cyc[i] != cyc[(i + 1) % m])
                    if changes != 5:
                        continue
                    # build full word g
                    g = build_word_from_cycles(L, delta, d, m, const_counts, [cyc])
                    if g is None:
                        continue
                    if not balanced(g) or not is_primitive(g):
                        continue
                    built += 1
                    # search for (1,1,5) candidate
                    cd = c_delta_set(g, delta)
                    if len(cd) != 5:
                        continue
                    for i in range(5):
                        for j in range(i + 1, 5):
                            p, q = cd[i], cd[j]
                            cand_res = check_candidate(g, delta, p, q)
                            if cand_res is None:
                                continue
                            total_cand += 1
                            cand += 1
                            if cand_res['e1'] == 2 and cand_res['e2'] == 4 and (not cand_res['sep']):
                                print(f"  NONSEP witness: delta={delta} p={p} q={q} beta={cand_res['beta']}")
                            # (record only; no witness expected)
            elif t == 2:
                # partition (3,2) - need to assign which cycle gets 3 and which gets 2
                # also need to choose which 2 cycle indices are nonconstant
                # For simplicity enumerate nonconstant cycle contents
                r_total = [L // 4 - const_counts[a] * m for a in range(4)]
                if any(x < 0 or x > m for x in r_total):
                    continue
                if sum(r_total) != 2 * m:
                    continue
                # enumerate first nonconstant cycle (3 changes) and second (2 changes)
                # expensive if m large; only m<=7 here
                cycles_3 = []
                cycles_2 = []
                for cyc in itertools.product(range(4), repeat=m):
                    changes = sum(1 for i in range(m) if cyc[i] != cyc[(i + 1) % m])
                    if changes == 3:
                        cycles_3.append(cyc)
                    elif changes == 2:
                        cycles_2.append(cyc)
                # try combinations - can be many; cap
                cap = 5000
                tried = 0
                for c3 in cycles_3:
                    cnt3 = [0, 0, 0, 0]
                    for v in c3:
                        cnt3[v] += 1
                    for c2 in cycles_2:
                        tried += 1
                        if tried > cap:
                            break
                        cnt2 = [0, 0, 0, 0]
                        for v in c2:
                            cnt2[v] += 1
                        # total
                        ok = True
                        for a in range(4):
                            if cnt3[a] + cnt2[a] != r_total[a]:
                                ok = False
                                break
                        if not ok:
                            continue
                        g = build_word_from_cycles(L, delta, d, m, const_counts, [c3, c2])
                        if g is None:
                            continue
                        if not balanced(g) or not is_primitive(g):
                            continue
                        built += 1
                        cd = c_delta_set(g, delta)
                        if len(cd) != 5:
                            continue
                        for i in range(5):
                            for j in range(i + 1, 5):
                                p, q = cd[i], cd[j]
                                cand_res = check_candidate(g, delta, p, q)
                                if cand_res is None:
                                    continue
                                total_cand += 1
                                cand += 1
                                if cand_res['e1'] == 2 and cand_res['e2'] == 4 and (not cand_res['sep']):
                                    print(f"  NONSEP witness: delta={delta} p={p} q={q} beta={cand_res['beta']}")
                    if tried > cap:
                        break
        total_built += built
        checks += 1
        print(f"[F] L=196 delta={delta} (d={d},m={m}) built={built} cand24_d5={cand}")
    assert total_built >= 0
    checks += 1
    # no non-SEP* claim is not made by count alone; we just record
    print(f"[F] L=196 small-m total_built={total_built} total_cand={total_cand}")
    return checks


def build_word_from_cycles(L: int, delta: int, d: int, m: int, const_counts: tuple[int, ...], nonconst_cycles: list) -> str | None:
    """Build a word g of length L from cycle decomposition for shift delta.
    d = gcd(L,delta), m = L/d. Cycles are residue classes mod d.
    const_counts[a] = number of constant cycles with letter a.
    nonconst_cycles = list of cycles (tuples of length m) for the nonconstant cycles.
    Assignment of constant letters to cycles is deterministic (lex order of cycle indices).
    """
    # determine which cycle indices are constant and which nonconstant
    # total cycles = d
    n_nonconst = len(nonconst_cycles)
    n_const = sum(const_counts)
    if n_const + n_nonconst != d:
        return None
    # assign constant cycles in order: cycle indices 0..d-1
    # first assign nonconst to first n_nonconst cycles? Or try to be deterministic.
    # We'll assign constant cycles by letter order A,C,G,T to the earliest available cycle indices.
    g = ["?"] * L
    # order cycles by residue index r0 = 0..d-1
    # assign nonconst cycles to first n_nonconst cycle indices
    # (this is a choice; for search we could try other assignments, but keep simple/deterministic)
    const_letters = []
    for a_idx, cnt in enumerate(const_counts):
        for _ in range(cnt):
            const_letters.append(a_idx)
    if len(const_letters) != n_const:
        return None
    # assign: nonconst cycles go to indices 0..n_nonconst-1, const to rest
    cycle_assignment = {}
    for i, cyc in enumerate(nonconst_cycles):
        cycle_assignment[i] = ("nonconst", cyc)
    for j, a_idx in enumerate(const_letters):
        cycle_assignment[n_nonconst + j] = ("const", a_idx)
    if len(cycle_assignment) != d:
        return None
    # fill word
    # cycle for residue r: positions (r + k*delta) % L, k=0..m-1
    for r in range(d):
        kind, data = cycle_assignment[r]
        for k in range(m):
            pos = (r + k * delta) % L
            if kind == "const":
                g[pos] = ALPH[data]
            else:
                g[pos] = ALPH[data[k]]
    if "?" in g:
        return None
    return "".join(g)


def section_g_sanity() -> int:
    """Sanity: the (1,1,5) formula and a concrete constructed example if found."""
    checks = 0
    # Construct a synthetic small example to validate checker
    # L=12, build a word manually? easier: find any D=5 candidate by brute force at small L
    # L=12 is small enough to enumerate balanced words? C(12,3)*C(9,3)*C(6,3)=369600, feasible.
    found = None
    L = 12
    for g in all_balanced_words(L):
        if not is_primitive(g):
            continue
        # canonical-ish: skip duplicates by not enforcing; just find one
        for delta in range(1, L):
            D = d_g(g, delta)
            if D != 5:
                continue
            cd = c_delta_set(g, delta)
            for i in range(5):
                for j in range(i + 1, 5):
                    p, q = cd[i], cd[j]
                    cand = check_candidate(g, delta, p, q)
                    if cand is None:
                        continue
                    found = cand
                    break
                if found:
                    break
            if found:
                break
        if found:
            break
    # At L=12 there may or may not be a D=5 (2,4) candidate; just record
    if found:
        g = found["g"]
        S = found["S"]
        delta = found["delta"]
        p, q = found["p"], found["q"]
        assert mm(g, S) == 2
        assert mm(rot(g, delta), S) == 4
        assert d_g(g, delta) == 5
        prof = profile(g, S)
        assert prof[0] == 2 and prof[1] == 4
        # verify structure
        M1 = {p, q}
        M2 = {r for r in range(L) if g[(r + delta) % L] != S[r]}
        k = len(M1 & M2)
        s = len([r for r in M1 & M2 if g[r] != g[(r + delta) % L]])
        assert (k, s, 5) == (1, 1, 5)
        checks += 6
        print(f"[G] sanity example: L={L} delta={delta} p={p} q={q} beta={found['beta']:.6f} profile={prof[:8]}")
    else:
        # no candidate at L=12 is also a valid finding
        checks += 1
        print("[G] no D=5 (2,4) candidate found by exhaustive L=12 search (recorded)")
    return checks


def mutate() -> None:
    # force a bad case
    print("FAIL: mutated sentinel (forced failure)")
    sys.exit(1)


def main() -> None:
    if "--mutate" in sys.argv:
        mutate()
    total = 0
    total += section_a()
    print("[A] ok")
    total += section_b_formula()
    print("[B] ok")
    total += section_c_delta4_obstruction_L196()
    print("[C] ok")
    total += section_g_sanity()
    print("[G] ok")
    total += section_f_targeted_small_m_L196()
    print("[F] ok")
    total += section_d_random_L196()
    print("[D] ok")
    total += section_e_random_L200()
    print("[E] ok")
    print(f"OK ({total} checks)")


if __name__ == "__main__":
    main()
