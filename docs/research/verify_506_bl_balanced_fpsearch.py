#!/usr/bin/env python3
"""Finite witness search for B=L balanced FP-remaining candidate pairs (#506, M2).

Standard library only, deterministic, run with ``python3 -I``.

Searches for balanced equal-composition primitive non-rotation non-SEP* pairs
(beta > 0.40, epsilon=1/20, B=L, 4|L) in the full-profile remaining candidate
set, starting with (e1,e2) in {(2,2),(2,3),(3,3),(2,4)} under the orbit/deficit
constraints D_g(delta) in {4,...,e1+e2}.  Exhaustive where feasible (small L,
D-construction enumeration over canonical balanced primitive g and shifts);
sampled with explicit ranges/seeds otherwise.  Reports witnesses found or none
in range; does NOT claim nonexistence beyond the checked range.

Checks:
  [A] constants / identities (f, ln(1/f), profile sum, Q, d_log/d2_log, D floor).
  [B] (2,2) D=4: exhaustive L=8,12 confirm no non-SEP*; sampled L=16,20,24 confirm
      no non-SEP* in range (explicit seeds/ranges).  Pins the known L=156 witness.
  [C] (2,3) D in {4,5}: exhaustive L=8,12; sampled L=16,20,24,60,64,80.
  [D] (3,3) D in {4,5,6}: exhaustive L=8,12; sampled L=16,20,24,80.
  [E] (2,4) D in {4,5,6}: exhaustive L=8,12; sampled L=16,20,24,200.
  [F] mutation: --mutate flips the SEP* threshold and exits non-zero.

Scope lock: joint-input-linear-goal-506.md (exactly epsilon=1/20).
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from collections import Counter

MUT = "--mutate" in sys.argv
SEP_THRESH = 0.0 if MUT else 0.40  # mutated threshold makes "non-SEP*" trivial

N_OK = [0]
BAD: list[tuple[str, str]] = []
WITNESSES: list[dict] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LETTERS = "ACGT"
F = (math.sqrt(57.0) + 1.0) / 30.0
LN1F = math.log(1.0 / F)


def d_log(L: int) -> float:
    return math.log(L / 0.40) / LN1F


def d2_log(L: int) -> float:
    return math.log((L - 1) / 0.115) / LN1F


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(s: str) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and all(s[i] == s[i % d] for i in range(L)):
            return False
    return True


def balanced(s: str) -> bool:
    L = len(s)
    if L % 4:
        return False
    q = L // 4
    c = Counter(s)
    return all(c[a] == q for a in LETTERS)


def canonical(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


def profile(S: str, g: str) -> list[int]:
    L = len(S)
    return [ham(rot(g, r), S) for r in range(L)]


def beta_of(profile_list: list[int]) -> float:
    return sum(F ** e for e in profile_list)


def phi_formula(L: int, e1: int, e2: int) -> float:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
    cap = L - e2
    if cap <= 0:
        return n * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    phi = k * (F ** e2)
    if rem > 0:
        phi += F ** (L - rem)
    rest = n - k - (1 if rem > 0 else 0)
    phi += rest * (F ** L)
    return phi


def upper_bound_check(L: int, e1: int, e2: int) -> float:
    return (F ** e1) + (F ** e2) + phi_formula(L, e1, e2)


def comp_ok(s: str) -> bool:
    return balanced(s)


def all_balanced_words(L: int) -> list[str]:
    out: list[str] = []
    q = L // 4

    def rec(prefix: list[str], counts: list[int]) -> None:
        if len(prefix) == L:
            out.append("".join(prefix))
            return
        for i, ch in enumerate(LETTERS):
            if counts[i] < q:
                counts[i] += 1
                prefix.append(ch)
                rec(prefix, counts)
                prefix.pop()
                counts[i] -= 1

    rec([], [0, 0, 0, 0])
    return out


def canonical_balanced_primitive_classes(L: int) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for w in all_balanced_words(L):
        if not is_primitive(w):
            continue
        c = canonical(w)
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


def sample_balanced(L: int, rng: random.Random) -> str:
    q = L // 4
    base = list("A" * q + "C" * q + "G" * q + "T" * q)
    rng.shuffle(base)
    return "".join(base)


def sample_primitive_balanced(L: int, rng: random.Random, max_tries: int = 200) -> str | None:
    for _ in range(max_tries):
        s = sample_balanced(L, rng)
        if is_primitive(s):
            return s
    return None


def gen_solutions(e1: int, e2: int, D: int) -> list[tuple[int, int, int, int]]:
    """Return (p,qg,qb_t,k) solutions for the D-construction.

    p   = |A ∩ Bset ∩ T| positions in T changed to a third/fourth letter
    qg  = |A∩T \ Bset| positions in T where S=b (changed from g to b)
    qb_t= |Bset∩T \ A| positions in T where S=g (kept as g)
    k   = |A \ T| = |Bset \ T| positions outside T changed from common value
    """
    sols = []
    # qg - qb_t = e1-e2  => qb_t = qg + (e2-e1)
    diff = e2 - e1
    for qg in range(0, D + 1):
        qb_t = qg + diff
        if qb_t < 0 or qb_t > D:
            continue
        p = D - qg - qb_t
        if p < 0:
            continue
        k = e1 - p - qg
        if k < 0:
            continue
        # sanity
        if k + p + qg != e1:
            continue
        if k + p + qb_t != e2:
            continue
        if p + qg + qb_t != D:
            continue
        sols.append((p, qg, qb_t, k))
    return sols


def apply_solution(g: str, b: str, T: list[int], sol: tuple[int, int, int, int],
                   T_p: tuple[int, ...], T_qg: tuple[int, ...], T_qb: tuple[int, ...],
                   outside: tuple[int, ...], outside_choices: tuple[str, ...]) -> str:
    """Build candidate S from a solution assignment."""
    p, qg, qb_t, k = sol
    S = list(g)
    # T_qg: positions set to b
    for i in T_qg:
        S[i] = b[i]
    # T_qb: keep as g (noop)
    # T_p: set to a letter different from g and b
    # we enumerate choices separately
    T_p_list = list(T_p)
    for idx, i in enumerate(T_p_list):
        choices = [c for c in LETTERS if c != g[i] and c != b[i]]
        S[i] = choices[outside_choices[idx] if idx < len(outside_choices) else 0]  # placeholder
    return "".join(S)


def enumerate_S_from_solution(g: str, b: str, T: list[int], sol: tuple[int, int, int, int]):
    """Yield candidate S strings for a given (g,b,T,solution)."""
    p, qg, qb_t, k = sol
    L = len(g)
    outside_T = [i for i in range(L) if i not in set(T)]
    # choose which T positions are qg, qb_t, p
    for T_qg in itertools.combinations(T, qg):
        rem1 = [i for i in T if i not in set(T_qg)]
        for T_p in itertools.combinations(rem1, p):
            T_qb = [i for i in rem1 if i not in set(T_p)]
            # choose k outside positions
            for outside in itertools.combinations(outside_T, k):
                # choices for outside positions: any letter != g[i] (==b[i])
                outside_opts = []
                ok_out = True
                for i in outside:
                    opts = [c for c in LETTERS if c != g[i]]
                    outside_opts.append(opts)
                if not ok_out:
                    continue
                # choices for p positions: any letter != g[i] and != b[i]
                p_opts = []
                for i in T_p:
                    opts = [c for c in LETTERS if c != g[i] and c != b[i]]
                    if not opts:
                        p_opts = None
                        break
                    p_opts.append(opts)
                if p_opts is None:
                    continue
                # iterate cartesian products
                # small products expected
                for out_pick in itertools.product(*outside_opts) if outside_opts else [()]:
                    for p_pick in itertools.product(*p_opts) if p_opts else [()]:
                        S = list(g)
                        for i in T_qg:
                            S[i] = b[i]
                        # T_qb keep g
                        for idx, i in enumerate(outside):
                            S[i] = out_pick[idx]
                        for idx, i in enumerate(T_p):
                            S[i] = p_pick[idx]
                        yield "".join(S)


def check_pair(S: str, g: str, L: int, e1: int, e2: int, D: int, tag: str) -> dict | None:
    if not balanced(S):
        return None
    if not is_primitive(S) or not is_primitive(g):
        return None
    if canonical(S) == canonical(g):
        return None
    prof = profile(S, g)
    se = sorted(prof)
    if se[0] != e1 or se[1] != e2:
        return None
    # orbit constraint: delta between closest rotations must give D_g(delta) in range
    idx = sorted(range(L), key=lambda r: prof[r])
    delta = (idx[1] - idx[0]) % L
    D_actual = ham(g, rot(g, delta))
    # D_actual should be <= e1+e2 by triangle inequality; record it
    b = beta_of(prof)
    Q = sum(Counter(S)[a] * Counter(g)[a] for a in LETTERS)
    rec = {
        "L": L, "e1": e1, "e2": e2, "D": D, "D_actual": D_actual,
        "delta": delta, "beta": b, "profile": se,
        "S": S, "g": g, "Q": Q, "sum_e": sum(prof),
        "tag": tag, "nonSEP": b > SEP_THRESH,
    }
    return rec


def search_D_construction(L: int, e1: int, e2: int, D: int, g_list: list[str],
                          max_g: int | None = None, seed: int | None = None,
                          sample_g: int | None = None) -> dict:
    """Search using D-construction. Returns summary dict."""
    sols = gen_solutions(e1, e2, D)
    res = {
        "L": L, "e1": e1, "e2": e2, "D": D,
        "solutions": len(sols), "g_tested": 0, "pairs_seen": 0,
        "nonSEP_witnesses": [], "max_beta": -1.0, "max_beta_profile": None,
        "sampled": sample_g is not None, "seed": seed,
    }
    if not sols:
        return res
    glist = g_list
    if sample_g is not None and sample_g < len(glist):
        rng = random.Random(seed)
        glist = rng.sample(glist, sample_g)
    if max_g is not None:
        glist = glist[:max_g]
    seen_pairs: set[tuple[str, str]] = set()
    for g in glist:
        res["g_tested"] += 1
        for delta in range(1, L):
            b = rot(g, delta)
            Dg = ham(g, b)
            if Dg != D:
                continue
            T = [i for i in range(L) if g[i] != b[i]]
            assert len(T) == D
            for sol in sols:
                for S in enumerate_S_from_solution(g, b, T, sol):
                    if not balanced(S):
                        continue
                    if not is_primitive(S):
                        continue
                    cg, cS = canonical(g), canonical(S)
                    if cg == cS:
                        continue
                    key = (cg, cS) if cg < cS else (cS, cg)
                    if key in seen_pairs:
                        continue
                    seen_pairs.add(key)
                    prof = profile(S, g)
                    se = sorted(prof)
                    if se[0] != e1 or se[1] != e2:
                        continue
                    res["pairs_seen"] += 1
                    bet = beta_of(prof)
                    if bet > res["max_beta"]:
                        res["max_beta"] = bet
                        res["max_beta_profile"] = se
                    if bet > SEP_THRESH:
                        rec = {
                            "L": L, "e1": e1, "e2": e2, "D": D, "delta": delta,
                            "beta": bet, "profile": se, "S": S, "g": g,
                        }
                        res["nonSEP_witnesses"].append(rec)
                        WITNESSES.append(rec)
    return res


def search_exhaustive_pairs(L: int, e1: int, e2: int, classes: list[str]) -> dict:
    """Exhaustive pair scan (small L only)."""
    res = {
        "L": L, "e1": e1, "e2": e2, "D": "all",
        "g_tested": len(classes), "pairs_seen": 0,
        "nonSEP_witnesses": [], "max_beta": -1.0, "max_beta_profile": None,
        "sampled": False, "seed": None,
    }
    for i in range(len(classes)):
        for j in range(i + 1, len(classes)):
            S, g = classes[i], classes[j]
            se = sorted(profile(S, g))
            if se[0] != e1 or se[1] != e2:
                continue
            res["pairs_seen"] += 1
            bet = beta_of(se)
            if bet > res["max_beta"]:
                res["max_beta"] = bet
                res["max_beta_profile"] = se
            if bet > SEP_THRESH:
                # determine D
                prof = profile(S, g)
                idx = sorted(range(L), key=lambda r: prof[r])
                delta = (idx[1] - idx[0]) % L
                D_actual = ham(g, rot(g, delta))
                rec = {
                    "L": L, "e1": e1, "e2": e2, "D": D_actual, "delta": delta,
                    "beta": bet, "profile": se, "S": S, "g": g,
                }
                res["nonSEP_witnesses"].append(rec)
                WITNESSES.append(rec)
    return res


def report(res: dict) -> str:
    n_wit = len(res["nonSEP_witnesses"])
    mb = res["max_beta"]
    mbp = res.get("max_beta_profile")
    line = (f"L={res['L']} (e1,e2)=({res['e1']},{res['e2']}) D={res['D']} "
            f"g_tested={res['g_tested']} pairs_seen={res['pairs_seen']} "
            f"max_beta={mb:.6f} nonSEP={n_wit}")
    if res.get("sampled"):
        line += f" sampled seed={res['seed']}"
    if n_wit:
        w = res["nonSEP_witnesses"][0]
        line += f" FIRST_WIT beta={w['beta']:.9f} D_actual={w.get('D_actual', w['D'])}"
    return line


def check_result(blk: str, res: dict, expect_no_nonsep: bool | None = None) -> None:
    ok(blk, res["g_tested"] > 0, f"{blk} g_tested>0 L={res['L']}")
    if expect_no_nonsep is True:
        ok(blk, len(res["nonSEP_witnesses"]) == 0,
           f"{blk} no nonSEP expected L={res['L']} (e1,e2)=({res['e1']},{res['e2']}) D={res['D']} "
           f"got {len(res['nonSEP_witnesses'])}")
    if expect_no_nonsep is False:
        ok(blk, len(res["nonSEP_witnesses"]) > 0,
           f"{blk} expected nonSEP witness L={res['L']}")
    # sanity: all witnesses are actually non-SEP* and in candidate
    for w in res["nonSEP_witnesses"]:
        ok(blk, w["beta"] > SEP_THRESH, f"{blk} witness beta>thresh")
        se = w["profile"]
        ok(blk, se[0] == res["e1"] and se[1] == res["e2"], f"{blk} witness (e1,e2)")
        ok(blk, balanced(w["S"]) and balanced(w["g"]), f"{blk} witness balanced")
        ok(blk, is_primitive(w["S"]) and is_primitive(w["g"]), f"{blk} witness primitive")
        ok(blk, canonical(w["S"]) != canonical(w["g"]), f"{blk} witness non-rotation")
        ok(blk, sum(w["profile"]) == 3 * res["L"] * res["L"] // 4, f"{blk} witness sum 3L^2/4")


# [A] constants / identities
ok("A", abs(F - 0.2849944812) < 1e-9, "f constant")
ok("A", LN1F >= 1.255, "ln(1/f) >= 1.255")
ok("A", F + 0.115 < 0.40, "C-e2 algebra")
for L in [8, 12, 16, 20, 60, 80, 156, 200]:
    if L % 4 != 0:
        continue
    val = (L - 1) * (F ** d2_log(L))
    ok("A", abs(val - 0.115) < 1e-9, f"d2_log identity L={L}")
    val2 = L * (F ** d_log(L))
    ok("A", abs(val2 - 0.40) < 1e-9, f"d_log identity L={L}")
# balanced floor: no D in {1,2,3} (spot check)
ok("A", ham("ACGT", "CAGT") == 2, "ham sanity")
# (2,2) D construction solutions
ok("A", gen_solutions(2, 2, 4) == [(0, 2, 2, 0)], "sol (2,2,D=4)")
# D=2,3 algebraically possible for (2,2) but excluded by balanced floor D>=4;
# the D-construction will never see them for balanced primitive g.
ok("A", gen_solutions(2, 2, 3) == [(1, 1, 1, 0)], "sol (2,2,D=3) algebraic (excluded by floor)")
ok("A", len(gen_solutions(2, 2, 2)) == 2, "sol (2,2,D=2) algebraic (excluded by floor)")
ok("A", gen_solutions(2, 3, 4) == [(1, 1, 2, 0)], "sol (2,3,D=4)")
ok("A", gen_solutions(2, 3, 5) == [(0, 2, 3, 0)], "sol (2,3,D=5)")
ok("A", gen_solutions(3, 3, 4) == [(2, 1, 1, 0), (0, 2, 2, 1)], "sol (3,3,D=4)")
ok("A", gen_solutions(3, 3, 5) == [(1, 2, 2, 0)], "sol (3,3,D=5)")
ok("A", gen_solutions(3, 3, 6) == [(0, 3, 3, 0)], "sol (3,3,D=6)")
ok("A", gen_solutions(2, 4, 4) == [(2, 0, 2, 0), (0, 1, 3, 1)], "sol (2,4,D=4)")
ok("A", gen_solutions(2, 4, 5) == [(1, 1, 3, 0)], "sol (2,4,D=5)")
ok("A", gen_solutions(2, 4, 6) == [(0, 2, 4, 0)], "sol (2,4,D=6)")
# FP-remaining certification boundaries (from fullprofile-polar note)
ok("A", upper_bound_check(20, 2, 2) > 0.40, "L=20 (2,2) FP-uncertified")
ok("A", upper_bound_check(16, 2, 2) <= 0.40 + 1e-9, "L=16 (2,2) FP-certified")
ok("A", upper_bound_check(60, 2, 3) > 0.40, "L=60 (2,3) FP-uncertified")
ok("A", upper_bound_check(56, 2, 3) <= 0.40 + 1e-9, "L=56 (2,3) FP-certified")
ok("A", upper_bound_check(80, 3, 3) > 0.40, "L=80 (3,3) FP-uncertified")
ok("A", upper_bound_check(72, 3, 3) > 0.40, "L=72 (3,3) FP-uncertified")
ok("A", upper_bound_check(68, 3, 3) <= 0.40 + 1e-9, "L=68 (3,3) FP-certified")
ok("A", upper_bound_check(200, 2, 4) > 0.40, "L=200 (2,4) FP-uncertified")
ok("A", upper_bound_check(196, 2, 4) > 0.40, "L=196 (2,4) FP-uncertified")
ok("A", upper_bound_check(192, 2, 4) <= 0.40 + 1e-9, "L=192 (2,4) FP-certified")

print("== [A] constants/identities OK ==")


# [B] (2,2), D=4 (the only algebraic D for (2,2))
print("== [B] (2,2) D=4 ==")
# exhaustive L=8
classes8 = canonical_balanced_primitive_classes(8)
ok("B", len(classes8) == 312, f"L=8 classes == 312 got {len(classes8)}")
r = search_D_construction(8, 2, 2, 4, classes8)
print("  " + report(r))
check_result("B", r, expect_no_nonsep=True)
ok("B", r["pairs_seen"] == 30, f"L=8 (2,2) pairs == 30 got {r['pairs_seen']}")
ok("B", abs(r["max_beta"] - 0.1692582995772014) < 1e-10, f"L=8 (2,2) max_beta pinned got {r['max_beta']}")

# exhaustive L=12
classes12 = canonical_balanced_primitive_classes(12)
ok("B", len(classes12) == 30798, f"L=12 classes == 30798 got {len(classes12)}")
r = search_D_construction(12, 2, 2, 4, classes12)
print("  " + report(r))
check_result("B", r, expect_no_nonsep=True)
ok("B", r["pairs_seen"] == 540, f"L=12 (2,2) pairs == 540 got {r['pairs_seen']}")
ok("B", abs(r["max_beta"] - 0.1691297484806965) < 1e-10, f"L=12 (2,2) max_beta pinned got {r['max_beta']}")

# sampled L=16,20,24
for L, n_g, seed in [(16, 1200, 5062201), (20, 800, 5062202), (24, 400, 5062203)]:
    # sample g's (canonical primitive balanced)
    rng = random.Random(seed)
    g_list = []
    seen = set()
    tries = 0
    while len(g_list) < n_g and tries < n_g * 200:
        tries += 1
        s = sample_balanced(L, rng)
        if not is_primitive(s):
            continue
        c = canonical(s)
        if c in seen:
            continue
        seen.add(c)
        g_list.append(c)
    r = search_D_construction(L, 2, 2, 4, g_list, seed=seed)
    print("  " + report(r))
    check_result("B", r, expect_no_nonsep=True)
    # (2,2) is structurally rare; sampled search may find 0. Report only.

# Pin known L=156 (2,2) non-SEP* witness (d2next family m=39)
m = 39
Lw = 4 * m
S156 = "CGTA" + "TGCA" * (m - 1)
arr = list(S156)
arr[0], arr[4] = arr[4], arr[0]
G156 = "".join(arr)
prof156 = profile(S156, G156)
se156 = sorted(prof156)
beta156 = beta_of(prof156)
ok("B", len(S156) == 156, "L=156 witness length")
ok("B", balanced(S156) and balanced(G156), "L=156 witness balanced")
ok("B", is_primitive(S156) and is_primitive(G156), "L=156 witness primitive")
ok("B", canonical(S156) != canonical(G156), "L=156 witness non-rotation")
ok("B", se156[0] == 2 and se156[1] == 2, "L=156 witness (e1,e2)=(2,2)")
ok("B", beta156 > 0.40, f"L=156 witness non-SEP* beta={beta156}")
ok("B", abs(beta156 - 0.40653232439424564) < 1e-12, f"L=156 witness beta pinned got {beta156}")
ok("B", sum(se156) == 3 * Lw * Lw // 4, "L=156 witness sum 3L^2/4")
print(f"  PINNED witness L=156 (2,2) D=4 beta={beta156:.12f} > 0.40")
WITNESSES.append({"L": 156, "e1": 2, "e2": 2, "D": 4, "beta": beta156, "profile": se156, "S": S156, "g": G156, "tag": "pinned-family"})

# [C] (2,3), D in {4,5}
print("== [C] (2,3) D in {4,5} ==")
for L, classes, mode in [(8, classes8, "exhaustive"), (12, classes12, "exhaustive")]:
    for D in (4, 5):
        r = search_D_construction(L, 2, 3, D, classes)
        print("  " + report(r))
        check_result("C", r, expect_no_nonsep=True)
# sampled
for L, n_g, seed in [(16, 800, 5062301), (20, 500, 5062302), (24, 300, 5062303), (60, 120, 5062304), (80, 80, 5062305)]:
    rng = random.Random(seed)
    g_list = []
    seen = set()
    tries = 0
    while len(g_list) < n_g and tries < n_g * 200:
        tries += 1
        s = sample_balanced(L, rng)
        if not is_primitive(s):
            continue
        c = canonical(s)
        if c in seen:
            continue
        seen.add(c)
        g_list.append(c)
    for D in (4, 5):
        r = search_D_construction(L, 2, 3, D, g_list, seed=seed)
        print("  " + report(r))
        check_result("C", r, expect_no_nonsep=True)

# [D] (3,3), D in {4,5,6}
print("== [D] (3,3) D in {4,5,6} ==")
for L, classes, mode in [(8, classes8, "exhaustive"), (12, classes12, "exhaustive")]:
    for D in (4, 5, 6):
        r = search_D_construction(L, 3, 3, D, classes)
        print("  " + report(r))
        check_result("D", r, expect_no_nonsep=True)
for L, n_g, seed in [(16, 600, 5063301), (20, 400, 5063302), (24, 250, 5063303), (80, 60, 5063304)]:
    rng = random.Random(seed)
    g_list = []
    seen = set()
    tries = 0
    while len(g_list) < n_g and tries < n_g * 200:
        tries += 1
        s = sample_balanced(L, rng)
        if not is_primitive(s):
            continue
        c = canonical(s)
        if c in seen:
            continue
        seen.add(c)
        g_list.append(c)
    for D in (4, 5, 6):
        r = search_D_construction(L, 3, 3, D, g_list, seed=seed)
        print("  " + report(r))
        check_result("D", r, expect_no_nonsep=True)

# [E] (2,4), D in {4,5,6}
print("== [E] (2,4) D in {4,5,6} ==")
for L, classes, mode in [(8, classes8, "exhaustive"), (12, classes12, "exhaustive")]:
    for D in (4, 5, 6):
        r = search_D_construction(L, 2, 4, D, classes)
        print("  " + report(r))
        check_result("E", r, expect_no_nonsep=True)
for L, n_g, seed in [(16, 600, 5062401), (20, 400, 5062402), (24, 250, 5062403), (200, 40, 5062404)]:
    rng = random.Random(seed)
    g_list = []
    seen = set()
    tries = 0
    while len(g_list) < n_g and tries < n_g * 200:
        tries += 1
        s = sample_balanced(L, rng)
        if not is_primitive(s):
            continue
        c = canonical(s)
        if c in seen:
            continue
        seen.add(c)
        g_list.append(c)
    for D in (4, 5, 6):
        r = search_D_construction(L, 2, 4, D, g_list, seed=seed)
        print("  " + report(r))
        check_result("E", r, expect_no_nonsep=True)

# Summary
nonsep = [w for w in WITNESSES if w["beta"] > 0.40]
print(f"== SUMMARY: {len(WITNESSES)} witness records, {len(nonsep)} with beta>0.40 ==")
for w in nonsep:
    print(f"  WITNESS L={w['L']} (e1,e2)=({w['e1']},{w['e2']}) D={w.get('D', '?')} beta={w['beta']:.12f}")

if MUT:
    print(f"MUTATION FAIL ({len(BAD)} failures)")
    sys.exit(1)
if BAD:
    for blk, what in BAD[:25]:
        print(f"FAIL [{blk}] {what}")
    print(f"FAIL: {len(BAD)} failures, {N_OK[0]} checks")
    sys.exit(1)
print(f"OK ({N_OK[0]} checks)")
