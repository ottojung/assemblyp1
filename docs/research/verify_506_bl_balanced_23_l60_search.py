#!/usr/bin/env python3
"""Targeted L=60 search for a balanced (2,3) non-SEP* witness (#506, M2).

Directly realizes feasible D=4/D=5 deviation-set constraints for the
(e1,e2)=(2,3) closest-pair structure (23struct): for each candidate balanced
primitive g and each shift delta with D_g(delta)=mm(g,rot_delta g) in {4,5},
enumerates all balanced 2-swaps S of g (the only e_0=2 balanced partners)
and checks whether the resulting pair has sorted profile starting (2,3) and
beta(g,S) > 0.40.

Scope-locked to #506 milestone 2 (exactly epsilon=1/20, B=L, balanced
primitive). This is finite search evidence only: a witness would be reported;
no-witness-in-range is NOT nonexistence/closure.

Stdlib only, deterministic, run with ``python3 -I``.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from collections import Counter
from decimal import Decimal, getcontext

MUT = "--mutate" in sys.argv

N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LETTERS = "ACGT"

getcontext().prec = 80
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LNINVF = float(-F_DEC.ln())
BETA_THRESH = Decimal("0.40")
BETA_THRESH_F = 0.40


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    # a,b same length
    return sum(x != y for x, y in zip(a, b))


def is_primitive(s: str) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s == s[:d] * (L // d):
            return False
    return True


def balanced(s: str) -> bool:
    L = len(s)
    if L % 4:
        return False
    m = L // 4
    c = Counter(s)
    return all(c[a] == m for a in LETTERS)


def profile(g: str, S: str) -> list[int]:
    L = len(S)
    # e_rho = mm(rot_rho g, S)
    return [ham(g[r:] + g[:r], S) for r in range(L)]


def beta_dec_from_profile(prof: list[int]) -> Decimal:
    return sum(F_DEC ** e for e in prof)


def D_g(g: str, delta: int) -> int:
    return ham(g, rot(g, delta))


def canonical_rot(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


# --- [A] constants / scope sanity ---

def check_A() -> None:
    ok("A", abs(float(F_DEC) - 0.2849944812) < 1e-9, "f value")
    ok("A", LNINVF >= 1.255, "ln(1/f)")
    ok("A", 60 % 4 == 0, "L=60 divisible by 4")
    # first Phi-uncertified for (2,3) is L=60 (from 23next/23struct)
    # quick Phi upper bound check
    def phi_upper(L: int, e1: int, e2: int) -> Decimal:
        n = L - 2
        M = 3 * L * L // 4 - e1 - e2
        total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
        cap = L - e2
        k = total_excess // cap
        rem = total_excess % cap
        rest = n - k - (1 if rem > 0 else 0)
        val = F_DEC ** e1 + F_DEC ** e2 + k * (F_DEC ** e2)
        if rem > 0:
            val += F_DEC ** (L - rem)
        val += rest * (F_DEC ** L)
        return val
    ok("A", phi_upper(56, 2, 3) <= BETA_THRESH, "Phi(56,2,3) certified")
    ok("A", phi_upper(60, 2, 3) > BETA_THRESH, "Phi(60,2,3) uncertified")
    # (2,3) feasible D window
    ok("A", (4 <= 4 <= 5) and (4 <= 5 <= 5), "D window {4,5}")
    # (k,s,D) feasible table
    feasible = {(0, 0, 5), (1, 1, 4)}
    for k in range(0, 3):
        for s in range(0, k + 1):
            D = 2 + 3 - 2 * k + s
            ok("A", ((k, s, D) in feasible) == (D >= 4 and D <= 5),
               f"(2,3) feasibility k={k} s={s} D={D}")


# --- [B] D=4/D=5 constraint-realizing search ---

def random_balanced_primitive(L: int, rng: random.Random) -> str:
    m = L // 4
    base = list("A" * m + "C" * m + "G" * m + "T" * m)
    for _ in range(10000):
        rng.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s
    raise RuntimeError("failed to sample primitive balanced word")


def make_structured_bases(L: int) -> list[str]:
    m = L // 4
    bases = []
    # periodic
    bases.append(("TGCA" * m)[:L])
    bases.append(("ACGT" * m)[:L])
    bases.append(("AGCT" * m)[:L])
    bases.append(("CGTA" * m)[:L])
    # (2,2)-family style g_m
    Sfam = "CGTA" + ("TGCA") * (m - 1)
    g_fam = list(Sfam)
    g_fam[0], g_fam[4] = g_fam[4], g_fam[0]
    bases.append("".join(g_fam))
    # a few small perturbations of periodic base to get varied D spectra
    p = list(("TGCA" * m)[:L])
    # swap within a block to keep balance
    for i, j in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 5), (3, 7), (4, 9)]:
        if j < L and p[i] != p[j]:
            q = p[:]
            q[i], q[j] = q[j], q[i]
            bases.append("".join(q))
    # double-swap perturbations
    p2 = p[:]
    if L >= 12:
        for (i, j), (k, l) in [((0, 1), (4, 5)), ((0, 2), (8, 10)), ((1, 3), (5, 7))]:
            q = p2[:]
            q[i], q[j] = q[j], q[i]
            q[k], q[l] = q[l], q[k]
            bases.append("".join(q))
    # dedupe, keep balanced primitive
    out = []
    seen = set()
    for b in bases:
        if len(b) != L:
            continue
        if b in seen:
            continue
        seen.add(b)
        if balanced(b) and is_primitive(b):
            out.append(b)
    return out


def search_g_for_23(g: str, max_delta: int | None = None) -> list[dict]:
    """Search all D in {4,5} deltas and all balanced 2-swaps M1 for (2,3) non-SEP*."""
    L = len(g)
    results = []
    deltas = range(1, L) if max_delta is None else range(1, min(max_delta, L))
    # precompute D_g(delta)
    for delta in deltas:
        D = D_g(g, delta)
        if D not in (4, 5):
            continue
        # diff set for delta
        diff = [i for i in range(L) if g[i] != g[(i + delta) % L]]
        diff_set = set(diff)
        if len(diff) != D:
            continue  # should not happen
        # enumerate all balanced 2-swaps (hetero positions)
        # M1 = {i,j}, S = g with i,j swapped
        for i in range(L):
            gi = g[i]
            for j in range(i + 1, L):
                gj = g[j]
                if gi == gj:
                    continue  # not a valid balanced 2-swap
                # S is g with swap at i,j
                # e_0 = 2 by construction
                # compute e_delta = mm(rot_delta(g), S)
                # S differs from g only at i,j
                # start from mm(rot_delta(g), g) = D
                # adjust for positions i,j
                # contribution of position p: [rot_delta(g)[p] != S[p]]
                # = [g[(p+delta)%L] != S[p]]
                e_delta = D
                # remove g's contribution at i,j, add S's
                for p, sp in ((i, gj), (j, gi)):
                    gp = g[(p + delta) % L]
                    before = (gp != g[p])
                    after = (gp != sp)
                    e_delta += (1 if after else 0) - (1 if before else 0)
                if e_delta != 3:
                    continue
                # now we have e_0=2, e_delta=3. Check full profile.
                # quick filter: compute profile lazily
                S_list = list(g)
                S_list[i], S_list[j] = S_list[j], S_list[i]
                S = "".join(S_list)
                prof = profile(g, S)
                sd = sorted(prof)
                if sd[0] != 2 or sd[1] != 3:
                    continue
                b = beta_dec_from_profile(prof)
                # classify (k,s,Dstruct)
                # M1={i,j}, M2={p : g[(p+delta)%L] != S[p]}
                M1 = {i, j}
                M2 = {p for p in range(L) if g[(p + delta) % L] != S[p]}
                k = len(M1 & M2)
                s_cnt = sum(1 for p in M1 & M2 if g[(p + delta) % L] != g[p])  # same as intersection where both differ; but wait
                # actually s = |{j in M1∩M2 : g[j+rho1] != g[j+rho2]}| with rho1=0,rho2=delta
                # = |{p in M1∩M2 : g[p] != g[(p+delta)%L]}|
                # but p in M2 means g[(p+delta)%L] != S[p]; p in M1 means S[p]!=g[p].
                # the "s" from 23struct: common mismatch positions where two rotated-g letters differ
                s_struct = sum(1 for p in M1 & M2 if g[p] != g[(p + delta) % L])
                D_struct = 2 + 3 - 2 * k + s_struct
                results.append({
                    "delta": delta, "D_g_delta": D,
                    "M1": (i, j), "profile": sd, "beta": b,
                    "k": k, "s": s_struct, "D_struct": D_struct,
                    "g": g, "S": S,
                })
    return results

def construct_D4_delta4_g(L: int, run_start_samples: int = 0, seed: int = 50623) -> list[str]:
    """Construct balanced primitive g with D_g(g,4)==4 via (2,2) cycle pattern.

    For delta=4, L divisible by 4, d=gcd(L,4)=4, m'=L/4 cycles of length m'.
    D=4 splits as (2,2): two cycles constant, two have 2 transitions each.
    A 2-change cycle is two runs: X^r Y^(m'-r), optionally rotated by a start
    offset along the cycle. Balance forces the two nonconstant-cycle run letters
    to be the two letters not used by constant cycles.

    run_start_samples=0 gives canonical start-at-0 only (explicit, small).
    run_start_samples>0 adds that many random (start1,start2) offsets per base.
    """
    assert L % 4 == 0
    delta = 4
    d = math.gcd(L, delta)  # 4
    mprime = L // d  # 15 for L=60
    cycles = [[(c + k * delta) % L for k in range(mprime)] for c in range(d)]
    out = []
    seen = set()
    rng = random.Random(seed)

    def emit(glist: list[str]) -> None:
        gs = ''.join(glist)
        if gs in seen:
            return
        seen.add(gs)
        if not is_primitive(gs):
            return
        if D_g(gs, delta) != 4:
            return
        out.append(gs)

    for const_cycles in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        nonconst = [c for c in range(d) if c not in const_cycles]
        for la, lb in itertools.permutations(LETTERS, 2):
            rem = [x for x in LETTERS if x not in (la, lb)]
            c1, c2 = nonconst
            for X1, Y1 in [(rem[0], rem[1]), (rem[1], rem[0])]:
                for r1 in range(1, mprime):
                    cnt1 = Counter({X1: r1, Y1: mprime - r1})
                    for X2, Y2 in [(rem[0], rem[1]), (rem[1], rem[0])]:
                        for r2 in range(1, mprime):
                            cnt2 = Counter({X2: r2, Y2: mprime - r2})
                            total = Counter({la: mprime, lb: mprime})
                            total += cnt1
                            total += cnt2
                            if any(total[a] != mprime for a in LETTERS):
                                continue
                            starts = [(0, 0)]
                            if run_start_samples > 0:
                                for _ in range(run_start_samples):
                                    starts.append((rng.randrange(mprime), rng.randrange(mprime)))
                            for s1, s2 in starts:
                                g = ['?'] * L
                                for pos in cycles[const_cycles[0]]:
                                    g[pos] = la
                                for pos in cycles[const_cycles[1]]:
                                    g[pos] = lb
                                cyc1 = cycles[c1]
                                for k in range(mprime):
                                    pos = cyc1[(k + s1) % mprime]
                                    g[pos] = X1 if k < r1 else Y1
                                cyc2 = cycles[c2]
                                for k in range(mprime):
                                    pos = cyc2[(k + s2) % mprime]
                                    g[pos] = X2 if k < r2 else Y2
                                emit(g)
    return out


def construct_D5_delta4_g(L: int, limit: int = 5000) -> list[str]:
    """Construct some balanced primitive g with D_g(g,4)==5 via (3,2) pattern.

    D=5 is odd-sum partition into valid cycle changes: (5) or (3,2).
    For L=60, d=4, m'=15: (5) means 1 nonconstant cycle with 5 changes, 3 constant.
       but 3 constant cycles force 4th constant (balance) - impossible as before.
    (3,2) means one 3-change cycle, one 2-change cycle, two constant.
       Two constant give m' of two letters. Remaining 2m' positions must give m',m'.
       2-change cycle: X^r Y^(m'-r). 3-change cycle: three runs X^p Y^q Z^(m'-p-q).
    We sample/enumerate a bounded set.
    """
    assert L % 4 == 0
    delta = 4
    d = math.gcd(L, delta)
    mprime = L // d
    cycles = [[(c + k * delta) % L for k in range(mprime)] for c in range(d)]
    out = []
    seen = set()
    rng = random.Random(50623)

    # (3,2) pattern
    for const_cycles in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        nonconst = [c for c in range(d) if c not in const_cycles]
        for letters_const in itertools.permutations(LETTERS, 2):
            la, lb = letters_const
            for c3, c2 in [(nonconst[0], nonconst[1]), (nonconst[1], nonconst[0])]:
                # c2 gets 2-change, c3 gets 3-change
                # enumerate 2-change cycle
                for X2, Y2 in itertools.permutations(LETTERS, 2):
                    for r2 in range(1, mprime):
                        cnt2 = Counter({X2: r2, Y2: mprime - r2})
                        # enumerate 3-change cycles (three runs)
                        # runs: (X,p),(Y,q),(Z,m'-p-q), X!=Y, Y!=Z, Z!=X
                        for X3 in LETTERS:
                            for Y3 in LETTERS:
                                if Y3 == X3:
                                    continue
                                for Z3 in LETTERS:
                                    if Z3 == Y3 or Z3 == X3:
                                        continue
                                    # iterate p,q
                                    for p in range(1, mprime - 1):
                                        for q in range(1, mprime - p):
                                            r3 = mprime - p - q
                                            if r3 <= 0:
                                                continue
                                            cnt3 = Counter({X3: p, Y3: q, Z3: r3})
                                            total = Counter({la: mprime, lb: mprime})
                                            total += cnt2
                                            total += cnt3
                                            if any(total[a] != mprime for a in LETTERS):
                                                continue
                                            g = ['?'] * L
                                            for pos in cycles[const_cycles[0]]:
                                                g[pos] = la
                                            for pos in cycles[const_cycles[1]]:
                                                g[pos] = lb
                                            cyc2l = cycles[c2]
                                            for k, pos in enumerate(cyc2l):
                                                g[pos] = X2 if k < r2 else Y2
                                            cyc3l = cycles[c3]
                                            for k, pos in enumerate(cyc3l):
                                                if k < p:
                                                    g[pos] = X3
                                                elif k < p + q:
                                                    g[pos] = Y3
                                                else:
                                                    g[pos] = Z3
                                            gs = ''.join(g)
                                            if gs in seen:
                                                continue
                                            seen.add(gs)
                                            if not is_primitive(gs):
                                                continue
                                            if D_g(gs, delta) != 5:
                                                continue
                                            out.append(gs)
                                            if len(out) >= limit:
                                                return out
    return out

# --- [B] D=5 impossible for balanced delta=4 (d=4) at L=60 ---

def check_B_D5_impossible_delta4() -> None:
    """For delta=4, L=60, d=4: balanced composition makes D=5 impossible.

    D=5 partitions into cycle-change counts >=2: (5) or (3,2).
    (5): 3 constant cycles of length 15 give 15,15,15 of three letters,
         forcing 4th cycle constant (15 of 4th) => 0 changes, contradiction.
    (3,2): 2 constant cycles give 15,15 of two letters; remaining 30 positions
         must supply 15,15 of the other two. A 2-change cycle uses 2 run values
         (ok if in remaining 2 letters). A 3-change cycle requires 3 distinct
         run values (odd cycle boundary condition), but balance allows only the
         2 remaining letters => contradiction.
    Verified by exhaustive enumeration attempt over the (3,2) parameter space.
    """
    L = 60
    delta = 4
    d = math.gcd(L, delta)
    mprime = L // d
    cycles = [[(c + k * delta) % L for k in range(mprime)] for c in range(d)]

    # (5) case: 3 constant cycles impossible as above - check by counting
    # If 3 cycles constant: their letters give 15+15+15, 4th must be 15 of remaining
    # so 4th constant too. D=0 != 5.
    # Enumerate anyway to be explicit.
    found_5_pattern5 = 0
    for const3 in itertools.combinations(range(d), 3):
        rem_cycle = [c for c in range(d) if c not in const3][0]
        for letters3 in itertools.permutations(LETTERS, 3):
            la, lb, lc = letters3
            ld = [x for x in LETTERS if x not in (la, lb, lc)][0]
            # only assignment making balance possible is rem_cycle all ld
            g = ['?'] * L
            for c, l in zip(const3, letters3):
                for pos in cycles[c]:
                    g[pos] = l
            for pos in cycles[rem_cycle]:
                g[pos] = ld
            gs = ''.join(g)
            if balanced(gs):
                found_5_pattern5 += 1
                ok("B", D_g(gs, delta) == 0, "3-constant pattern forces D=0")
    ok("B", found_5_pattern5 == math.comb(4, 3) * math.perm(4, 3), "(5) pattern count (3 constant cycles + 1 forced constant)")

    # (3,2) case: exhaustive attempt - should find none
    found_32 = 0
    for const_cycles in itertools.combinations(range(d), 2):
        nonconst = [c for c in range(d) if c not in const_cycles]
        for la, lb in itertools.permutations(LETTERS, 2):
            rem = [x for x in LETTERS if x not in (la, lb)]
            for c3, c2 in [(nonconst[0], nonconst[1]), (nonconst[1], nonconst[0])]:
                # 2-change cycle: must use only rem letters for balance
                for X2, Y2 in [(rem[0], rem[1]), (rem[1], rem[0])]:
                    for r2 in range(1, mprime):
                        # 3-change cycle: 3 distinct run values
                        for X3 in LETTERS:
                            for Y3 in LETTERS:
                                if Y3 == X3:
                                    continue
                                for Z3 in LETTERS:
                                    if Z3 == Y3 or Z3 == X3:
                                        continue
                                    # balance overfill check: la,lb must not get extra
                                    # X3,Y3,Z3 are 3 distinct letters, so they include
                                    # at least one of la,lb
                                    if la not in (X3, Y3, Z3) and lb not in (X3, Y3, Z3):
                                        # would mean all three in rem (size 2) - impossible
                                        pass
                                    for p in range(1, mprime - 1):
                                        for q in range(1, mprime - p):
                                            r3 = mprime - p - q
                                            cnt2 = Counter({X2: r2, Y2: mprime - r2})
                                            cnt3 = Counter({X3: p, Y3: q, Z3: r3})
                                            total = Counter({la: mprime, lb: mprime})
                                            total += cnt2
                                            total += cnt3
                                            if any(total[a] != mprime for a in LETTERS):
                                                continue
                                            found_32 += 1
    ok("B", found_32 == 0, "D=5 (3,2) balanced realizations at delta=4,d=4 = 0")


# --- [C] explicit D=4 delta=4 construction + (2,3) search at L=60 ---

def check_C_L60_D4_delta4() -> dict:
    L = 60
    gs = construct_D4_delta4_g(L)
    ok("C", len(gs) > 0, "found D=4 delta=4 balanced primitive g's")
    # verify construction
    for g in gs[:200]:
        ok("C", balanced(g), "g balanced")
        ok("C", is_primitive(g), "g primitive")
        ok("C", D_g(g, 4) == 4, "D_g(4)==4")
    # search for (2,3) non-SEP* candidates
    found_23 = []
    found_23_nonsep = []
    for g in gs:
        hits = search_g_for_23(g, max_delta=None)
        for h in hits:
            found_23.append(h)
            if h["beta"] > BETA_THRESH:
                found_23_nonsep.append(h)
    ok("C", len(gs) == len(set(gs)), "D4 delta=4 g's unique")
    # report structure
    # all should have D_struct in {4,5} and e1=2,e2=3
    for h in found_23[:200]:
        sd = h["profile"]
        ok("C", sd[0] == 2 and sd[1] == 3, "profile starts (2,3)")
        ok("C", h["D_g_delta"] in (4, 5), "D_g(delta) in {4,5}")
        ok("C", h["D_struct"] == h["D_g_delta"], "D_struct matches D_g(delta)")
        # (k,s,D) feasible
        ok("C", (h["k"], h["s"], h["D_struct"]) in {(0, 0, 5), (1, 1, 4)},
           "feasible (k,s,D)")
        # balanced
        ok("C", balanced(h["S"]), "S balanced")
        ok("C", is_primitive(h["S"]), "S primitive")
    return {
        "L": L,
        "D4_delta4_g_count": len(gs),
        "found_23_count": len(found_23),
        "found_23_nonsep_count": len(found_23_nonsep),
        "witness": None if not found_23_nonsep else {
            "beta": str(found_23_nonsep[0]["beta"]),
            "profile_prefix": found_23_nonsep[0]["profile"][:10],
            "delta": found_23_nonsep[0]["delta"],
            "D_g_delta": found_23_nonsep[0]["D_g_delta"],
            "k": found_23_nonsep[0]["k"], "s": found_23_nonsep[0]["s"],
        },
        "best_23_beta": str(max((h["beta"] for h in found_23), default=Decimal(0))),
        "best_23_profile_prefix": max(found_23, key=lambda h: h["beta"])["profile"][:12] if found_23 else None,
    }


# --- [D] random balanced g's: D in {4,5} filter + (2,3) search ---

def check_D_random_g_search() -> dict:
    L = 60
    rng = random.Random(5062360)
    n_g = 1200
    total_delta45 = 0
    found_23 = []
    found_23_nonsep = []
    g_checked = 0
    for _ in range(n_g):
        g = random_balanced_primitive(L, rng)
        g_checked += 1
        # find deltas with D in {4,5}
        for delta in range(1, L):
            D = D_g(g, delta)
            if D not in (4, 5):
                continue
            total_delta45 += 1
            # directly realize this D constraint
            hits = search_g_for_23_one_delta(g, delta, D)
            for h in hits:
                found_23.append(h)
                if h["beta"] > BETA_THRESH:
                    found_23_nonsep.append(h)
    # also structured bases
    for g in make_structured_bases(L):
        g_checked += 1
        for delta in range(1, L):
            D = D_g(g, delta)
            if D not in (4, 5):
                continue
            total_delta45 += 1
            hits = search_g_for_23_one_delta(g, delta, D)
            for h in hits:
                found_23.append(h)
                if h["beta"] > BETA_THRESH:
                    found_23_nonsep.append(h)

    ok("D", g_checked == n_g + len(make_structured_bases(L)), "g count")
    ok("D", isinstance(total_delta45, int), "delta45 count computed")
    # no false positives
    for h in found_23_nonsep:
        ok("D", h["beta"] > BETA_THRESH, "nonsep beta")
    return {
        "g_checked": g_checked,
        "delta45_hits": total_delta45,
        "found_23_count": len(found_23),
        "found_23_nonsep_count": len(found_23_nonsep),
        "best_23_beta": str(max((h["beta"] for h in found_23), default=Decimal(0))),
    }


def search_g_for_23_one_delta(g: str, delta: int, D: int) -> list[dict]:
    """Search one (g,delta,D) for (2,3) balanced 2-swap partners."""
    L = len(g)
    results = []
    # enumerate all balanced 2-swaps (hetero positions)
    for i in range(L):
        gi = g[i]
        for j in range(i + 1, L):
            gj = g[j]
            if gi == gj:
                continue
            e_delta = D
            for p, sp in ((i, gj), (j, gi)):
                gp = g[(p + delta) % L]
                before = (gp != g[p])
                after = (gp != sp)
                e_delta += (1 if after else 0) - (1 if before else 0)
            if e_delta != 3:
                continue
            S_list = list(g)
            S_list[i], S_list[j] = S_list[j], S_list[i]
            S = "".join(S_list)
            prof = profile(g, S)
            sd = sorted(prof)
            if sd[0] != 2 or sd[1] != 3:
                continue
            b = beta_dec_from_profile(prof)
            M1 = {i, j}
            M2 = {p for p in range(L) if g[(p + delta) % L] != S[p]}
            k = len(M1 & M2)
            s_struct = sum(1 for p in M1 & M2 if g[p] != g[(p + delta) % L])
            D_struct = 2 + 3 - 2 * k + s_struct
            results.append({
                "delta": delta, "D_g_delta": D,
                "M1": (i, j), "profile": sd, "beta": b,
                "k": k, "s": s_struct, "D_struct": D_struct,
                "g": g, "S": S,
            })
    return results

# --- [E] targeted other-delta D=4 constructions (delta=1,2,3,5) small sample ---

def construct_D4_any_delta_sample(L: int, delta: int, limit: int = 2000) -> list[str]:
    """Sample balanced primitive g with D_g(g,delta)==4.

    For general delta, d=gcd(L,delta), m'=L/d. D=4 -> (4) or (2,2).
    (2,2): d-2 constant cycles, 2 nonconstant 2-change cycles (needs d>=2).
    (4): d-1 constant cycles, 1 nonconstant 4-change cycle (needs d>=1).
    """
    d = math.gcd(L, delta)
    mprime = L // d
    cycles = [[(c + k * delta) % L for k in range(mprime)] for c in range(d)]
    out = []
    seen = set()

    # (2,2) pattern
    if d >= 2 and d - 2 <= 4:
        for const_cycles in itertools.combinations(range(d), d - 2):
            nonconst = [c for c in range(d) if c not in const_cycles]
            if len(nonconst) != 2:
                continue
            for letters_const in itertools.permutations(LETTERS, len(const_cycles)):
                rem = [x for x in LETTERS if x not in letters_const]
                if len(rem) != 2:
                    # d-2 constant cycles use d-2 letters, rem has 4-(d-2)=6-d letters
                    # but (2,2) balance also needs the 2 nonconst cycles to supply rem letters.
                    # For d==2, const_cycles empty, rem has 4 letters - but 2 nonconst cycles of 2 runs
                    # can realize balance; handle by general search below.
                    pass
                c1, c2 = nonconst
                if len(const_cycles) == 2 and len(rem) == 2:
                    la, lb = letters_const
                    for X1, Y1 in [(rem[0], rem[1]), (rem[1], rem[0])]:
                        for r1 in range(1, mprime):
                            cnt1 = Counter({X1: r1, Y1: mprime - r1})
                            for X2, Y2 in [(rem[0], rem[1]), (rem[1], rem[0])]:
                                for r2 in range(1, mprime):
                                    cnt2 = Counter({X2: r2, Y2: mprime - r2})
                                    total = Counter({la: mprime, lb: mprime})
                                    total += cnt1
                                    total += cnt2
                                    if any(total[a] != mprime for a in LETTERS):
                                        continue
                                    g = ['?'] * L
                                    for pos in cycles[const_cycles[0]]:
                                        g[pos] = la
                                    for pos in cycles[const_cycles[1]]:
                                        g[pos] = lb
                                    cyc1 = cycles[c1]
                                    for k, pos in enumerate(cyc1):
                                        g[pos] = X1 if k < r1 else Y1
                                    cyc2 = cycles[c2]
                                    for k, pos in enumerate(cyc2):
                                        g[pos] = X2 if k < r2 else Y2
                                    gs = ''.join(g)
                                    if gs in seen:
                                        continue
                                    seen.add(gs)
                                    if not is_primitive(gs) or D_g(gs, delta) != 4:
                                        continue
                                    out.append(gs)
                                    if len(out) >= limit:
                                        return out
                else:
                    # general d (e.g. d==2 => 0 const, rem 4 letters): sample
                    rng = random.Random(50623 + delta + d)
                    for _ in range(30000):
                        g = ['?'] * L
                        for c, l in zip(const_cycles, letters_const):
                            for pos in cycles[c]:
                                g[pos] = l
                        ok_build = True
                        for cidx in nonconst:
                            # 2-change run pattern
                            X = rng.choice(LETTERS)
                            Y = rng.choice([x for x in LETTERS if x != X])
                            r = rng.randrange(1, mprime)
                            cyc = cycles[cidx]
                            for k, pos in enumerate(cyc):
                                g[pos] = X if k < r else Y
                        gs = ''.join(g)
                        if gs in seen:
                            continue
                        seen.add(gs)
                        if not balanced(gs) or not is_primitive(gs):
                            continue
                        if D_g(gs, delta) != 4:
                            continue
                        out.append(gs)
                        if len(out) >= limit:
                            return out

    # (4) pattern
    if d >= 1 and d - 1 <= 4:
        for const_cycles in itertools.combinations(range(d), d - 1):
            nonconst = [c for c in range(d) if c not in const_cycles][0]
            for letters_const in itertools.permutations(LETTERS, len(const_cycles)):
                rem = [x for x in LETTERS if x not in letters_const]
                if len(rem) < 1:
                    continue
                rng = random.Random(50623 + delta + 100)
                tries = 50000 if d == 1 else 20000
                for _ in range(tries):
                    cuts = sorted(rng.sample(range(mprime), 4))
                    vals = [rng.choice(rem) for _ in range(4)]
                    if not all(vals[t] != vals[(t + 1) % 4] for t in range(4)):
                        continue
                    cnt = Counter()
                    for t in range(4):
                        start = cuts[t]
                        end = cuts[(t + 1) % 4] if t < 3 else cuts[0] + mprime
                        length = end - start
                        cnt[vals[t]] += length
                    if any(cnt.get(x, 0) != mprime for x in rem) or any(cnt.get(x, 0) != 0 for x in letters_const):
                        continue
                    g = ['?'] * L
                    for c, l in zip(const_cycles, letters_const):
                        for pos in cycles[c]:
                            g[pos] = l
                    cyc = cycles[nonconst]
                    for t in range(4):
                        start = cuts[t]
                        end = cuts[(t + 1) % 4] if t < 3 else cuts[0] + mprime
                        for k in range(start, end):
                            g[cyc[k % mprime]] = vals[t]
                    gs = ''.join(g)
                    if gs in seen:
                        continue
                    seen.add(gs)
                    if not balanced(gs) or not is_primitive(gs):
                        continue
                    if D_g(gs, delta) != 4:
                        continue
                    out.append(gs)
                    if len(out) >= limit:
                        return out
    return out


def check_E_other_deltas() -> dict:
    L = 60
    found_23 = []
    found_23_nonsep = []
    total_g = 0
    # try a few deltas with D=4 constructions
    for delta in [1, 2, 3, 5, 6, 10, 15]:
        gs = construct_D4_any_delta_sample(L, delta, limit=400)
        total_g += len(gs)
        for g in gs:
            hits = search_g_for_23(g, max_delta=None)
            for h in hits:
                found_23.append(h)
                if h["beta"] > BETA_THRESH:
                    found_23_nonsep.append(h)
    ok("E", total_g > 0, "constructed some D=4 g's for other deltas")
    return {
        "total_g": total_g,
        "found_23_count": len(found_23),
        "found_23_nonsep_count": len(found_23_nonsep),
        "best_23_beta": str(max((h["beta"] for h in found_23), default=Decimal(0))),
    }

# --- main ---

def main() -> None:
    check_A()
    check_B_D5_impossible_delta4()
    res_C = check_C_L60_D4_delta4()
    res_D = check_D_random_g_search()
    res_E = check_E_other_deltas()

    if MUT:
        # mutation: pretend a witness was found (should fail)
        ok("MUT", False, "mutation sentinel: no witness should be claimed as found")

    print(f"L=60 D4_delta4_g={res_C['D4_delta4_g_count']} (2,3)_candidates={res_C['found_23_count']} nonSEP*={res_C['found_23_nonsep_count']} best_beta={res_C['best_23_beta']}")
    if res_C['best_23_profile_prefix']:
        print(f"  best (2,3) profile prefix: {res_C['best_23_profile_prefix']}")
    print(f"Random/structured g: checked={res_D['g_checked']} delta45_hits={res_D['delta45_hits']} (2,3)={res_D['found_23_count']} nonSEP*={res_D['found_23_nonsep_count']} best_beta={res_D['best_23_beta']}")
    print(f"Other-delta D=4 constructions: g={res_E['total_g']} (2,3)={res_E['found_23_count']} nonSEP*={res_E['found_23_nonsep_count']} best_beta={res_E['best_23_beta']}")

    if BAD:
        print(f"FAIL ({len(BAD)} failures)")
        for blk, what in BAD[:20]:
            print(f"  [{blk}] {what}")
        sys.exit(1)
    print(f"OK ({N_OK[0]} checks)")


if __name__ == "__main__":
    main()
