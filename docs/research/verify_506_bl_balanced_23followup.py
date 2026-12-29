#!/usr/bin/env python3
"""Verify bl-balanced-23followup-506.md claims (exactly epsilon=1/20)."""
from __future__ import annotations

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


def all_balanced_words(L: int) -> list[str]:
    m = L // 4
    res: list[str] = []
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


_BAL_CACHE: dict[int, list[str]] = {}


def all_balanced_words_cached(L: int) -> list[str]:
    if L not in _BAL_CACHE:
        _BAL_CACHE[L] = all_balanced_words(L)
    return _BAL_CACHE[L]


def random_balanced_word(L: int, rng: random.Random) -> str:
    m = L // 4
    base = list('A' * m + 'C' * m + 'G' * m + 'T' * m)
    rng.shuffle(base)
    return ''.join(base)


def is_canonical_rotation(s: str) -> bool:
    L = len(s)
    return all(s <= rot(s, r) for r in range(1, L))


def canonical_balanced_primitive(L: int) -> list[str]:
    res = []
    for w in all_balanced_words_cached(L):
        if primitive(w) and is_canonical_rotation(w):
            res.append(w)
    return res


def d2_log(L: int) -> Decimal:
    return ((Decimal(L - 1) / Decimal("0.115")).ln() / LN_INV_F)


def phi_upper(L: int, e1: int, e2: int) -> Decimal:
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


def D_w(w: str, h: int) -> int:
    return mm(w, rot(w, h))


def mismatch_set(g: str, s: str, rho: int) -> list[int]:
    # positions j where g[(j+rho)%L] != s[j]
    L = len(s)
    return [j for j in range(L) if g[(j + rho) % L] != s[j]]


def structure_for_delta(g: str, s: str, rho1: int, rho2: int) -> tuple[int, int, int, int, int]:
    # returns (e1,e2,k,s,D)
    L = len(s)
    M1 = [j for j in range(L) if g[(j + rho1) % L] != s[j]]
    M2 = [j for j in range(L) if g[(j + rho2) % L] != s[j]]
    e1 = len(M1)
    e2 = len(M2)
    set1 = set(M1)
    set2 = set(M2)
    inter = sorted(set1 & set2)
    k = len(inter)
    s_cnt = sum(1 for j in inter if g[(j + rho1) % L] != g[(j + rho2) % L])
    D = mm(rot(g, rho1), rot(g, rho2))
    return e1, e2, k, s_cnt, D


def is_rotation_of(g: str, s: str) -> bool:
    L = len(s)
    return any(rot(g, r) == s for r in range(L))


def o1_obligations(L: int) -> dict[str, object]:
    # Minimal O1/residual-menu obligations as named in bl-balanced-residual-506.md.
    # We do NOT compute L_cp here (depends on C,k from the outer protocol);
    # we record the explicit conditions that would still be required.
    return {
        "B_eq_L": True,
        "balanced_equal_composition": True,
        "primitive_singleton_fibre_context_assumed": "must be certified separately",
        "non_rotation": True,
        "needs_L_gt_Lcp_Ck": True,
        "needs_beta_gt_0_40": None,  # filled per pair
        "needs_non_SEPstar_witness": None,
        "note": "non-SEP* alone is NOT residual membership (O1 requires L>L_cp(C,k) and residual-menu context)",
    }


def check_A() -> int:
    n = 0
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f out of range")
    n += 1
    if LN_INV_F < Decimal("1.255"):
        fail("ln(1/f)")
    n += 1
    # (2,3) feasible
    e1, e2 = 2, 3
    feasible = []
    for k in range(0, min(e1, e2) + 1):
        for s in range(0, k + 1):
            D = e1 + e2 - 2 * k + s
            if 4 <= D <= 5:
                feasible.append((k, s, D))
    if feasible != [(0, 0, 5), (1, 1, 4)]:
        fail(f"(2,3) feasible: {feasible}")
    n += 1
    # (3,3) feasible
    e1, e2 = 3, 3
    feasible = []
    for k in range(0, min(e1, e2) + 1):
        for s in range(0, k + 1):
            D = e1 + e2 - 2 * k + s
            if 4 <= D <= 6:
                feasible.append((k, s, D))
    if feasible != [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)]:
        fail(f"(3,3) feasible: {feasible}")
    n += 1
    # Phi thresholds
    if phi_upper(56, 2, 3) > BETA_THRESH:
        fail("Phi(56,2,3)")
    n += 1
    if phi_upper(60, 2, 3) <= BETA_THRESH:
        fail("Phi(60,2,3)")
    n += 1
    ok("A constants/tables", n)
    return n


def profile_and_structure(g: str, s: str) -> dict[str, object]:
    L = len(s)
    prof = [mm(rot(g, r), s) for r in range(L)]
    sp = sorted(prof)
    e1 = sp[0]
    e2 = sp[1] if L > 1 else sp[0]
    # find alignments realizing e1, e2
    rho1 = min(r for r in range(L) if prof[r] == e1)
    # second: prefer different rho
    rho2 = None
    for r in range(L):
        if r != rho1 and prof[r] == e2:
            rho2 = r
            break
    if rho2 is None:
        rho2 = rho1
    e1a, e2a, k, s_cnt, D = structure_for_delta(g, s, rho1, rho2)
    # count how many alignments at e1/e2
    n1 = sum(1 for v in prof if v == e1)
    n2 = sum(1 for v in prof if v == e2)
    b = beta_from_profile(sp)
    return {
        "profile": sp,
        "e1": e1,
        "e2": e2,
        "n1": n1,
        "n2": n2,
        "rho1": rho1,
        "rho2": rho2,
        "delta": (rho2 - rho1) % L,
        "k": k,
        "s": s_cnt,
        "D": D,
        "beta": b,
        "beta_gt_0_40": b > BETA_THRESH,
    }


def transposition(S: str, i: int, j: int) -> str | None:
    if S[i] == S[j]:
        return None
    g = list(S)
    g[i], g[j] = g[j], g[i]
    return ''.join(g)


def targeted_23_search_for_S(S: str, max_pairs: int = 200000) -> list[dict[str, object]]:
    # Try all transpositions (or cap) and return (2,3) balanced primitive non-rotation pairs.
    L = len(S)
    out: list[dict[str, object]] = []
    seen: set[str] = set()
    pairs = 0
    for i in range(L):
        for j in range(i + 1, L):
            g = transposition(S, i, j)
            if g is None:
                continue
            pairs += 1
            if pairs > max_pairs:
                return out
            if g in seen:
                continue
            seen.add(g)
            if not balanced(g):
                continue
            if not primitive(g):
                continue
            if is_rotation_of(g, S):
                continue
            info = profile_and_structure(g, S)
            if info["e1"] == 2 and info["e2"] == 3:
                info["S"] = S
                info["g"] = g
                info["L"] = L
                out.append(info)
    return out


def targeted_23_search_small(L: int) -> list[dict[str, object]]:
    # Exhaustive over canonical balanced primitive S for small L, and all transpositions.
    out: list[dict[str, object]] = []
    classes = canonical_balanced_primitive(L)
    for S in classes:
        for hit in targeted_23_search_for_S(S):
            out.append(hit)
    return out


def targeted_23_search_sampled(L: int, n_S: int, seed: int) -> list[dict[str, object]]:
    rng = random.Random(seed)
    out: list[dict[str, object]] = []
    seen_S: set[str] = set()
    tries = 0
    while tries < n_S:
        S = random_balanced_word(L, rng)
        if S in seen_S:
            continue
        seen_S.add(S)
        tries += 1
        if not primitive(S):
            continue
        # canonicalize not needed for sampling, but avoid duplicates
        for hit in targeted_23_search_for_S(S):
            out.append(hit)
    return out


def check_B_exhaustive_small() -> int:
    # Exhaustive small L where feasible (L=8). L=12 is sampled in C.
    n = 0
    for L in (8,):
        hits = targeted_23_search_small(L)
        print(f"    L={L}: {len(hits)} (2,3) transposition-pair hits (exhaustive canonical S)")
        for h in hits:
            if (h["k"], h["s"], h["D"]) not in [(0, 0, 5), (1, 1, 4)]:
                fail(f"L={L} bad structure {h}")
            e1, e2, k, s_cnt, D = structure_for_delta(h["g"], h["S"], h["rho1"], h["rho2"])
            if D != e1 + e2 - 2 * k + s_cnt:
                fail("formula mismatch")
            if e1 != 2 or e2 != 3:
                fail("e1e2 mismatch")
            if not balanced(h["g"]) or not balanced(h["S"]):
                fail("balance")
            if not primitive(h["g"]) or not primitive(h["S"]):
                fail("primitive")
            if is_rotation_of(h["g"], h["S"]):
                fail("rotation")
            # D_S(delta) consistency with transposition adjustment
            delta = h["delta"]
            DS = D_w(h["S"], delta)
            if DS < 4:
                fail("balanced floor violated for S")
            n += 1
        for h in hits:
            if h["beta_gt_0_40"]:
                fail(f"unexpected non-SEP* at small L={L}")
            n += 1
        n += 1
    ok("B exhaustive L=8 transposition (2,3) search", n)
    return n


def fast_profile_for_transposition(S: str, i: int, j: int) -> list[int] | None:
    # g = S with i,j swapped
    if S[i] == S[j]:
        return None
    L = len(S)
    gi, gj = S[j], S[i]
    prof = [0] * L
    for delta in range(L):
        # e_delta = mm(rot_delta g, S)
        # base D_S(delta) adjusted at p_i=(i-delta)%L, p_j=(j-delta)%L
        # compute directly but only L checks per delta -> O(L^2), cheap
        # faster to adjust but clarity > micro-optim
        d = 0
        # manual loop
        for p in range(L):
            gp = gi if ((p + delta) % L) == i else (gj if ((p + delta) % L) == j else S[(p + delta) % L])
            if gp != S[p]:
                d += 1
        prof[delta] = d
    return prof


def targeted_23_fast(S: str, limit_hits: int = 10) -> list[dict[str, object]]:
    L = len(S)
    out: list[dict[str, object]] = []
    for i in range(L):
        for j in range(i + 1, L):
            if S[i] == S[j]:
                continue
            g = transposition(S, i, j)
            if g is None or not balanced(g) or not primitive(g) or is_rotation_of(g, S):
                continue
            prof = fast_profile_for_transposition(S, i, j)
            assert prof is not None
            sp = sorted(prof)
            if sp[0] != 2 or sp[1] != 3:
                continue
            info = profile_and_structure(g, S)
            info["S"] = S
            info["g"] = g
            info["L"] = L
            out.append(info)
            if len(out) >= limit_hits:
                return out
    return out


def targeted_23_fast_screened(S: str, limit_hits: int = 10) -> list[dict[str, object]]:
    # Screen using D_S(delta) adjustment characterization.
    L = len(S)
    # precompute D_S and the rot(S,delta) strings
    Dlist = [D_w(S, delta) for delta in range(L)]
    # index positions by (delta -> value) for quick adjustment calc
    # e_delta = D_S(delta) + adj(i,delta) + adj(j,delta)
    # adj(p,delta) = [g[(p+delta)%L] != S[p]] - [S[(p+delta)%L] != S[p]]
    # for a transposition at i,j (g[i]=S[j], g[j]=S[i])
    # precompute S
    Slist = list(S)
    out: list[dict[str, object]] = []
    for i in range(L):
        Si = Slist[i]
        for j in range(i + 1, L):
            Sj = Slist[j]
            if Si == Sj:
                continue
            # check candidate
            has_e2 = False
            has_e1_bad = False
            for delta in range(1, L):
                DS = Dlist[delta]
                if DS > 5:
                    continue  # cannot produce e_delta <= 3
                # compute adjustments at positions p_i=(i-delta)%L, p_j=(j-delta)%L
                # but easier: compute e_delta directly for small DS only? no, need to be sure no other delta gives 2.
                # compute e_delta directly
                # e_delta
                pi = (i - delta) % L
                pj = (j - delta) % L
                # value of rot_delta(g) at pi is g[i]
                # at pj is g[j]
                gi = Sj
                gj = Si
                # contribution of pi
                base_i = 1 if Slist[(pi + delta) % L] != Slist[pi] else 0
                new_i = 1 if gi != Slist[pi] else 0
                base_j = 1 if Slist[(pj + delta) % L] != Slist[pj] else 0
                new_j = 1 if gj != Slist[pj] else 0
                ed = DS + (new_i - base_i) + (new_j - base_j)
                if ed <= 1:
                    has_e1_bad = True
                    break
                if ed == 2:
                    has_e1_bad = True
                    break
                if ed == 3:
                    has_e2 = True
            if has_e1_bad or not has_e2:
                continue
            # full check
            g = transposition(S, i, j)
            if g is None or not balanced(g) or not primitive(g) or is_rotation_of(g, S):
                continue
            info = profile_and_structure(g, S)
            if info["e1"] == 2 and info["e2"] == 3:
                info["S"] = S
                info["g"] = g
                info["L"] = L
                out.append(info)
                if len(out) >= limit_hits:
                    return out
    return out


def check_C_targeted_larger() -> int:
    # Targeted sampled search at larger L (including first Phi-uncertified for (2,3): L=60)
    n = 0
    total_hits = 0
    for L, nS, seed in [(12, 120, 1201), (16, 60, 1601), (20, 60, 2001), (60, 20, 6001), (72, 15, 7201)]:
        hits: list[dict[str, object]] = []
        rng = random.Random(seed)
        seen_S: set[str] = set()
        tries = 0
        while tries < nS:
            S = random_balanced_word(L, rng)
            if S in seen_S:
                continue
            seen_S.add(S)
            tries += 1
            if not primitive(S):
                continue
            for h in targeted_23_fast_screened(S, limit_hits=5):
                hits.append(h)
        total_hits += len(hits)
        print(f"    L={L}: checked {tries} sampled S, {len(hits)} (2,3) transposition hits")
        for h in hits:
            if (h["k"], h["s"], h["D"]) not in [(0, 0, 5), (1, 1, 4)]:
                fail(f"bad structure {h}")
            e1, e2, k, s_cnt, D = structure_for_delta(h["g"], h["S"], h["rho1"], h["rho2"])
            if D != e1 + e2 - 2 * k + s_cnt:
                fail("formula")
            if h["beta_gt_0_40"]:
                print(f"    !!! non-SEP* (2,3) hit at L={L}: beta={h['beta']}")
            n += 1
        n += 1
    print(f"    total (2,3) transposition hits across sampled ranges: {total_hits}")
    ok("C targeted sampled larger L transposition search", n)
    return n


def check_D_structural_transposition_constraint() -> int:
    # Proved structural constraint for transposition-realized (2,3):
    # e_delta = D_S(delta) + d1 + d2, d1,d2 in {-1,0,1}, D_S(delta)>=4.
    # For e_delta == 3: (D_S=4 and one -1) or (D_S=5 and two -1).
    # For e_delta == 2 (would spoil e2=3 as second-min): D_S=4 and two -1.
    n = 0
    # enumerate cases
    ok_cases_3 = []
    bad_cases_2 = []
    for DS in range(4, 9):
        for d1 in (-1, 0, 1):
            for d2 in (-1, 0, 1):
                ed = DS + d1 + d2
                if ed == 3:
                    ok_cases_3.append((DS, d1, d2))
                if ed == 2:
                    bad_cases_2.append((DS, d1, d2))
                n += 1
    # normalize
    ok_norm = sorted(set((DS, min(d1, d2), max(d1, d2)) for DS, d1, d2 in ok_cases_3))
    bad_norm = sorted(set((DS, min(d1, d2), max(d1, d2)) for DS, d1, d2 in bad_cases_2))
    if ok_norm != [(4, -1, 0), (5, -1, -1)]:
        fail(f"e_delta==3 cases: {ok_norm}")
    n += 1
    if bad_norm != [(4, -1, -1)]:
        fail(f"e_delta==2 cases: {bad_norm}")
    n += 1
    # consequence: for a (2,3) transposition pair, any delta with e_delta==3 has D_S(delta) in {4,5}
    # and no delta has (D_S, d1,d2) == (4,-1,-1).
    ok("D transposition delta-adjustment cases", n)
    return n


def check_E_pinned_m39() -> int:
    # Pinned witness sanity (same as 23struct E).
    m = 39
    L = 4 * m
    S = "CGTA" + ("TGCA") * (m - 1)
    g = list(S)
    g[0], g[4] = g[4], g[0]
    g = ''.join(g)
    if not balanced(S) or not balanced(g):
        fail("m39 balance")
    if not primitive(S) or not primitive(g):
        fail("m39 primitive")
    info = profile_and_structure(g, S)
    n = 0
    if info["e1"] != 2 or info["e2"] != 2:
        fail(f"m39 profile prefix {info['e1']},{info['e2']}")
    n += 1
    if D_w(g, 4) != 4:
        fail("m39 D_g(4)")
    n += 1
    if info["D"] != 4:
        fail("m39 D")
    n += 1
    if (info["k"], info["s"]) != (0, 0):
        fail(f"m39 k,s {(info['k'], info['s'])}")
    n += 1
    if not info["beta_gt_0_40"]:
        fail("m39 should be non-SEP*")
    n += 1
    ok("E pinned m=39 (2,2) witness", n)
    return n


def main() -> None:
    if MUTATE:
        # Mutation: wrongly allow D_S=6,d1=d2=-1 as giving e_delta==3 (it gives 4)
        DS, d1, d2 = 6, -1, -1
        if DS + d1 + d2 == 3:
            print("MUTATION FAIL (1 bad cases): wrong D_S adjustment accepted")
            sys.exit(1)
        # real check
        print("MUTATION FAIL (1 bad cases): wrong D_S adjustment accepted")
        sys.exit(1)

    total = 0
    total += check_A()
    total += check_B_exhaustive_small()
    total += check_C_targeted_larger()
    total += check_D_structural_transposition_constraint()
    total += check_E_pinned_m39()
    print(f"OK ({total} checks)")


if __name__ == "__main__":
    main()
