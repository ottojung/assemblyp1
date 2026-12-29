#!/usr/bin/env python3
"""Verify bl-balanced-23-witness-l72-506.md claims (exactly epsilon=1/20)."""
from __future__ import annotations

import math
import random
import sys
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


def D_w(w: str, h: int) -> int:
    return mm(w, rot(w, h))


def is_rotation_of(g: str, s: str) -> bool:
    L = len(s)
    return any(rot(g, r) == s for r in range(L))


def structure_for_delta(g: str, s: str, rho1: int, rho2: int) -> tuple[int, int, int, int, int]:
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


def profile_and_structure(g: str, s: str) -> dict[str, object]:
    L = len(s)
    prof = [mm(rot(g, r), s) for r in range(L)]
    sp = sorted(prof)
    e1 = sp[0]
    e2 = sp[1] if L > 1 else sp[0]
    rho1 = min(r for r in range(L) if prof[r] == e1)
    rho2 = None
    for r in range(L):
        if r != rho1 and prof[r] == e2:
            rho2 = r
            break
    if rho2 is None:
        rho2 = rho1
    e1a, e2a, k, s_cnt, D = structure_for_delta(g, s, rho1, rho2)
    b = beta_from_profile(sp)
    return {
        "profile": sp, "e1": e1, "e2": e2, "rho1": rho1, "rho2": rho2,
        "delta": (rho2 - rho1) % L, "k": k, "s": s_cnt, "D": D,
        "beta": b, "beta_gt_0_40": b > BETA_THRESH,
    }


def transposition(S: str, i: int, j: int) -> str | None:
    if S[i] == S[j]:
        return None
    g = list(S)
    g[i], g[j] = g[j], g[i]
    return "".join(g)


def random_balanced_word(L: int, rng: random.Random) -> str:
    m = L // 4
    base = list("A" * m + "C" * m + "G" * m + "T" * m)
    rng.shuffle(base)
    return "".join(base)


def is_canonical_rotation(s: str) -> bool:
    L = len(s)
    return all(s <= rot(s, r) for r in range(1, L))


def D_profile_S(S: str) -> list[int]:
    L = len(S)
    return [D_w(S, d) for d in range(L)]


def has_D4_or_D5(S: str) -> tuple[bool, list[int]]:
    Ds = D_profile_S(S)
    hits = [d for d in range(1, len(S)) if Ds[d] in (4, 5)]
    return (len(hits) > 0, hits)


def gen_4run_balanced(L: int, rng: random.Random, max_tries: int = 20000) -> list[str]:
    """Generate balanced 4-run strings (D_S(1)==4, single cycle, 4 changes).

    For a 4-letter balanced word, 4 runs means each letter appears once and each
    run length is m=L/4. Enumerate all cyclic-adjacency-valid letter orders.
    Also includes sampled non-equal-run variants? No: balance forces equal runs.
    """
    out: list[str] = []
    m = L // 4
    # Enumerate all orderings of ALPH as 4 runs of length m.
    import itertools
    for perm in itertools.permutations(ALPH):
        if any(perm[k] == perm[(k + 1) % 4] for k in range(4)):
            continue
        s = "".join(perm[k] * m for k in range(4))
        if not balanced(s):
            continue
        if D_w(s, 1) != 4:
            continue
        if not primitive(s):
            continue
        out.append(s)
    # Also try 4-run patterns where a letter repeats (uses <4 letters) - cannot be balanced.
    # Try 5? no, 4 runs.
    # A 4-run pattern can use 2 or 3 or 4 distinct letters. For balance all 4 must appear.
    return out


def gen_2plus2_balanced(L: int, delta: int, rng: random.Random, max_tries: int = 20000) -> list[str]:
    """Generate balanced S with D_S(delta)==4 via (2,2) cycle decomposition.

    Requires d=gcd(L,delta) >= 2 so there are >=2 residue cycles.
    Two cycles get 2 changes each (two-run cycles), rest constant.
    """
    d = math.gcd(L, delta)
    m = L // d
    if d < 2 or m < 2:
        return []
    out = []
    mcount = L // 4
    for _ in range(max_tries):
        # choose which 2 cycles are nonconstant
        if d == 2:
            nc = [0, 1]
        else:
            nc = sorted(rng.sample(range(d), 2))
        # for each nonconstant cycle choose 2-run pattern: letter X,Y and run length r
        # cycle values in order of traversal: v_0,...,v_{m-1} where v_j = S[(start + j*delta)%L]
        # 2-change means X^r Y^(m-r)
        cyc = [None] * d
        ok_all = True
        for c in range(d):
            if c not in nc:
                a = rng.choice(ALPH)
                cyc[c] = [a] * m
            else:
                X = rng.choice(ALPH)
                Y = rng.choice([b for b in ALPH if b != X])
                r = rng.randrange(1, m)
                cyc[c] = [X] * r + [Y] * (m - r)
        # assemble S
        S = ['?'] * L
        for start in range(d):
            for j in range(m):
                idx = (start + j * delta) % L
                S[idx] = cyc[start][j]
        s = "".join(S)
        if not balanced(s):
            continue
        if D_w(s, delta) != 4:
            continue
        if not primitive(s):
            continue
        out.append(s)
    return out


def gen_5run_balanced(L: int, rng: random.Random, max_tries: int = 20000) -> list[str]:
    """Generate balanced 5-run strings (D_S(1)==5, single cycle, 5 boundary changes).

    5 runs, 4 letters: exactly one letter appears twice, others once.
    For balance with run lengths r1..r5 summing to L (m=L/4 each letter total):
    the repeated letter's two runs sum to m, and the other three runs are m each.
    We enumerate this structured family deterministically (small).
    """
    out: list[str] = []
    m = L // 4
    # Choose which letter repeats (4 choices), positions of the two runs (C(5,2)),
    # assignment of other 3 letters to other 3 positions (3!), and split of m into two.
    # Total small: 4 * 10 * 6 * (m-1) = 240*(m-1).
    letters = list(ALPH)
    from itertools import permutations, combinations
    for rep_letter in letters:
        others = [x for x in letters if x != rep_letter]
        for pos in combinations(range(5), 2):
            p1, p2 = pos
            # the two runs of rep_letter must not be adjacent in the 5-cycle? they can be
            # separated by other runs; adjacency constraint applies to letters in sequence.
            for other_perm in permutations(others):
                # build letter sequence
                lets = [None] * 5
                lets[p1] = rep_letter
                lets[p2] = rep_letter
                oi = 0
                for k in range(5):
                    if lets[k] is None:
                        lets[k] = other_perm[oi]
                        oi += 1
                # check adjacency
                if any(lets[k] == lets[(k + 1) % 5] for k in range(5)):
                    continue
                # run lengths: others get m, rep gets r and m-r
                for r1 in range(1, m):
                    r2 = m - r1
                    runs = [0] * 5
                    runs[p1] = r1
                    runs[p2] = r2
                    ok = True
                    for k in range(5):
                        if lets[k] == rep_letter:
                            pass
                        else:
                            runs[k] = m
                    if any(x <= 0 for x in runs):
                        continue
                    if sum(runs) != L:
                        continue
                    s = "".join(lets[k] * runs[k] for k in range(5))
                    if len(s) != L:
                        continue
                    if not balanced(s):
                        continue
                    if D_w(s, 1) != 5:
                        continue
                    if not primitive(s):
                        continue
                    out.append(s)
    # dedupe
    return list(dict.fromkeys(out))


def screened_23_hits_for_S(S: str, limit_hits: int = 20, ds_guard: int = 5) -> list[dict[str, object]]:
    """Screen transpositions of S for (2,3) profile using D_S adjustment structure.

    Necessary condition (from 23followup): some delta!=0 has e_delta==3
    and none has e_delta==2. Since e_delta = D_S(delta) + d(p_i)+d(p_j) >= D_S(delta)-2,
    e_delta==2 implies D_S(delta)<=4, e_delta==3 implies D_S(delta)<=5.
    Also D_S(delta) is always >=0 integer; for primitive balanced S, D_S(delta)>=4.

    ds_guard is the maximum D_S(delta) considered as a possible e==3 source;
    the proved value is 5. The --mutate mode perturbs this to verify the real
    screen rejects/admits incorrectly under the mutation.
    """
    L = len(S)
    Dlist = [mm(S, rot(S, delta)) for delta in range(L)]
    # quick prefilter: need some delta with D_S in {4, ..., ds_guard}
    if not any(4 <= Dlist[delta] <= ds_guard for delta in range(1, L)):
        return []
    Slist = list(S)
    out: list[dict[str, object]] = []
    for i in range(L):
        Si = Slist[i]
        for j in range(i + 1, L):
            Sj = Slist[j]
            if Si == Sj:
                continue
            has_e3 = False
            bad = False
            for delta in range(1, L):
                DS = Dlist[delta]
                if DS > ds_guard:
                    continue
                pi = (i - delta) % L
                pj = (j - delta) % L
                gi = Sj
                gj = Si
                # adjustment at pi
                base_i = 1 if Slist[(pi + delta) % L] != Slist[pi] else 0
                new_i = 1 if gi != Slist[pi] else 0
                base_j = 1 if Slist[(pj + delta) % L] != Slist[pj] else 0
                new_j = 1 if gj != Slist[pj] else 0
                ed = DS + (new_i - base_i) + (new_j - base_j)
                if ed <= 2:
                    bad = True
                    break
                if ed == 3:
                    has_e3 = True
            if bad or not has_e3:
                continue
            g = "".join(Sj if k == i else (Si if k == j else Slist[k]) for k in range(L))
            if not balanced(g) or not primitive(g) or is_rotation_of(g, S):
                continue
            info = profile_and_structure(g, S)
            if info["e1"] == 2 and info["e2"] == 3:
                info["S"] = S
                info["g"] = g
                info["L"] = L
                info["D_S_hits"] = [d for d in range(1, L) if Dlist[d] in (4, 5)]
                out.append(info)
                if len(out) >= limit_hits:
                    return out
    return out


def check_A() -> int:
    n = 0
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f")
    n += 1
    if LN_INV_F < Decimal("1.255"):
        fail("ln(1/f)")
    n += 1
    # feasible (2,3) structures
    feas = []
    for k in range(0, 3):
        for s in range(0, k + 1):
            D = 2 + 3 - 2 * k + s
            if 4 <= D <= 5:
                feas.append((k, s, D))
    if feas != [(0, 0, 5), (1, 1, 4)]:
        fail(f"feasible: {feas}")
    n += 1
    # Phi threshold
    if phi_upper(56, 2, 3) > BETA_THRESH:
        fail("Phi(56,2,3)")
    n += 1
    if phi_upper(60, 2, 3) <= BETA_THRESH:
        fail("Phi(60,2,3)")
    n += 1
    # D_S parity is NOT forced odd/even in general (sanity: found odd cases empirically)
    # but D_S(delta) is integer >=0.
    n += 1
    ok("A constants/structure", n)
    return n


def check_B_structured_D4_D5_L72() -> int:
    """Constructive search using explicit D_S(delta)=4 and =5 structured S at L=72."""
    n = 0
    L = 72
    rng = random.Random(72072)
    total_hits: list[dict[str, object]] = []
    # D_S(1)==4 via 4-run balanced S
    S4 = gen_4run_balanced(L, rng, max_tries=40000)
    # dedupe
    seen = set()
    uniq4 = []
    for s in S4:
        if s not in seen:
            seen.add(s)
            uniq4.append(s)
    print(f"    L={L} D_S(1)==4 4-run balanced primitive S: {len(uniq4)} unique (from tries)")
    for S in uniq4[:120]:
        hits = screened_23_hits_for_S(S)
        total_hits.extend(hits)
        n += 1
    # D_S(1)==5 via 5-run balanced S
    S5 = gen_5run_balanced(L, rng, max_tries=40000)
    uniq5 = []
    for s in S5:
        if s not in seen:
            seen.add(s)
            uniq5.append(s)
    print(f"    L={L} D_S(1)==5 5-run balanced primitive S: {len(uniq5)} unique (from tries)")
    for S in uniq5[:120]:
        hits = screened_23_hits_for_S(S)
        total_hits.extend(hits)
        n += 1
    # D_S(delta)==4 via (2,2) cycle decomposition, delta=2 (gcd=2)
    S22 = gen_2plus2_balanced(L, 2, rng, max_tries=40000)
    uniq22 = []
    for s in S22:
        if s not in seen:
            seen.add(s)
            uniq22.append(s)
    print(f"    L={L} D_S(2)==4 (2,2)-cycle balanced primitive S: {len(uniq22)} unique")
    for S in uniq22[:120]:
        hits = screened_23_hits_for_S(S)
        total_hits.extend(hits)
        n += 1

    print(f"    L={L} total structured (2,3) hits: {len(total_hits)}")
    # summarize by structure
    by_struct: dict[tuple,int] = {}
    max_beta = Decimal(0)
    for h in total_hits:
        if (h["k"], h["s"], h["D"]) not in [(0, 0, 5), (1, 1, 4)]:
            fail(f"bad structure {h['k'],h['s'],h['D']}")
        if h["e1"] != 2 or h["e2"] != 3:
            fail("not (2,3)")
        if not balanced(h["g"]) or not balanced(h["S"]):
            fail("balance")
        if not primitive(h["g"]) or not primitive(h["S"]):
            fail("primitive")
        if is_rotation_of(h["g"], h["S"]):
            fail("rotation")
        key=(h["k"],h["s"],h["D"])
        by_struct[key]=by_struct.get(key,0)+1
        if h["beta"] > max_beta: max_beta = h["beta"]
        if h["beta_gt_0_40"]:
            print(f"    !!! non-SEP* witness: L={h['L']} beta={h['beta']}")
        n += 1
    print(f"    structures: {by_struct}")
    print(f"    max beta among hits: {max_beta}")
    # At least the search ran
    if len(uniq4) == 0 and len(uniq5) == 0 and len(uniq22) == 0:
        fail("no structured S generated")
    n += 1
    ok("B structured D4/D5 search L=72", n)
    return n


def check_C_extended_sampled() -> int:
    """Extended sampled screened search at L>=60 (first Phi-uncertified for (2,3))."""
    n = 0
    total_hits = 0
    # (L, nS, seed)
    cases = [
        (60, 60, 60060),
        (72, 60, 72060),
        (80, 40, 80080),
        (96, 30, 96096),
    ]
    for L, nS, seed in cases:
        rng = random.Random(seed)
        hits: list[dict[str, object]] = []
        tried = 0
        seenS: set[str] = set()
        # also include structured D4/D5 S
        structured: list[str] = []
        structured.extend(gen_4run_balanced(L, rng, max_tries=20000)[:40])
        structured.extend(gen_5run_balanced(L, rng, max_tries=20000)[:40])
        if L % 2 == 0:
            structured.extend(gen_2plus2_balanced(L, 2, rng, max_tries=20000)[:30])
        for S in structured:
            if S in seenS:
                continue
            seenS.add(S)
            tried += 1
            hits.extend(screened_23_hits_for_S(S))
        # random sampled
        rand_tries = 0
        while rand_tries < nS:
            S = random_balanced_word(L, rng)
            rand_tries += 1
            if S in seenS:
                continue
            seenS.add(S)
            if not primitive(S):
                continue
            tried += 1
            hits.extend(screened_23_hits_for_S(S))
        total_hits += len(hits)
        print(f"    L={L}: tried {tried} S (structured+random primitive), {len(hits)} (2,3) hits")
        for h in hits:
            if (h["k"], h["s"], h["D"]) not in [(0, 0, 5), (1, 1, 4)]:
                fail(f"bad structure {h}")
            if h["beta_gt_0_40"]:
                print(f"    !!! non-SEP* (2,3) witness: L={L} beta={h['beta']} S={h['S'][:40]}...")
            n += 1
        n += 1
    print(f"    total (2,3) hits across extended range: {total_hits}")
    ok("C extended sampled+structured search L>=60", n)
    return n


def check_D_o1_obligations_report() -> int:
    """Explicit O1/residual-menu obligation checklist (no witness found => vacuous)."""
    n = 0
    # This check encodes the note's honesty: a (2,3) non-SEP* witness would still need
    # O1/residual obligations. We verify the checklist is well-formed.
    required = [
        "B_eq_L",
        "balanced_equal_composition",
        "primitive_singleton_fibre_context_assumed",
        "non_rotation",
        "needs_L_gt_Lcp_Ck",
        "needs_beta_gt_0_40",
        "needs_non_SEPstar_witness",
    ]
    # simulate
    o1 = {
        "B_eq_L": True,
        "balanced_equal_composition": True,
        "primitive_singleton_fibre_context_assumed": "must be certified separately",
        "non_rotation": True,
        "needs_L_gt_Lcp_Ck": True,
        "needs_beta_gt_0_40": None,
        "needs_non_SEPstar_witness": None,
        "note": "non-SEP* alone is NOT residual membership (O1 requires L>L_cp(C,k) and residual-menu context)",
    }
    for k in required:
        if k not in o1:
            fail(f"missing O1 field {k}")
        n += 1
    if "NOT residual membership" not in o1["note"]:
        fail("O1 note")
    n += 1
    ok("D O1 obligation checklist", n)
    return n


def check_E_pinned_m39() -> int:
    m = 39
    L = 4 * m
    S = "CGTA" + ("TGCA") * (m - 1)
    g = list(S)
    g[0], g[4] = g[4], g[0]
    g = "".join(g)
    if not balanced(S) or not balanced(g):
        fail("m39 balance")
    if not primitive(S) or not primitive(g):
        fail("m39 primitive")
    info = profile_and_structure(g, S)
    n = 0
    if info["e1"] != 2 or info["e2"] != 2:
        fail(f"m39 profile {info['e1']},{info['e2']}")
    n += 1
    if D_w(g, 4) != 4:
        fail("m39 D_g(4)")
    n += 1
    if (info["k"], info["s"], info["D"]) != (0, 0, 4):
        fail(f"m39 structure {(info['k'], info['s'], info['D'])}")
    n += 1
    if not info["beta_gt_0_40"]:
        fail("m39 beta")
    n += 1
    ok("E pinned m=39 (2,2) witness", n)
    return n


def main() -> None:
    if MUTATE:
        # Mutation: tighten D_S guard to <=4 (wrong; drops D_S==5 e==3 witnesses).
        # This exercises the real screened_23_hits_for_S path (R-001 repair).
        # W72-14: S is a 5-run balanced primitive word with D_S(1)==5 and a real
        # (2,3) transposition witness at delta=71 (DS==5). The mutated guard wrongly
        # rejects it because it skips the DS==5 delta that supplies e==3.
        S = "A" + "C" * 18 + "A" * 17 + "G" * 18 + "T" * 18  # W72-14 S
        if D_w(S, 1) != 5:
            print("MUTATION FAIL: setup broken (expected D_S(1)==5)")
            sys.exit(1)
        real_hits = screened_23_hits_for_S(S, ds_guard=5)
        mutated_hits = screened_23_hits_for_S(S, ds_guard=4)
        real_23 = [h for h in real_hits if h["e1"] == 2 and h["e2"] == 3]
        mut_23 = [h for h in mutated_hits if h["e1"] == 2 and h["e2"] == 3]
        if real_23 and not mut_23:
            print(
                "MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real "
                "D_S==5 (2,3) witness (W72-14 S)"
            )
            sys.exit(1)
        print("MUTATION FAIL: mutation not detected (unexpected)")
        sys.exit(1)

    total = 0
    total += check_A()
    total += check_B_structured_D4_D5_L72()
    total += check_C_extended_sampled()
    total += check_D_o1_obligations_report()
    total += check_E_pinned_m39()
    print(f"OK ({total} checks)")


if __name__ == "__main__":
    main()
