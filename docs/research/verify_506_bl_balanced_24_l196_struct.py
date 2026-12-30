#!/usr/bin/env python3
"""Verify bl-balanced-24-l196-struct-506.md (exactly epsilon=1/20)."""
from __future__ import annotations

import math
import random
import sys
from collections import Counter
from decimal import Decimal, getcontext
from itertools import combinations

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


def make_S(m: int) -> str:
    return "CGTA" + ("TGCA") * (m - 1)


def random_balanced_word(L: int, rng: random.Random) -> str:
    m = L // 4
    base = list("A" * m + "C" * m + "G" * m + "T" * m)
    rng.shuffle(base)
    return "".join(base)


def is_canonical_rotation(s: str) -> bool:
    L = len(s)
    return all(s <= rot(s, r) for r in range(1, L))


def all_balanced_words(L: int) -> list[str]:
    m = L // 4
    res: list[str] = []
    counts = [m, m, m, m]
    s = [""] * L

    def rec(i: int) -> None:
        if i == L:
            res.append("".join(s))
            return
        for j, c in enumerate(ALPH):
            if counts[j] > 0:
                s[i] = c
                counts[j] -= 1
                rec(i + 1)
                counts[j] += 1

    rec(0)
    return res


def canonical_balanced_primitive(L: int) -> list[str]:
    res = []
    for w in all_balanced_words(L):
        if primitive(w) and is_canonical_rotation(w):
            res.append(w)
    return res


def cycle_decomposition_D(w: str, h: int) -> list[int]:
    """Return per-cycle change counts for shift h."""
    L = len(w)
    seen = [False] * L
    out = []
    for i in range(L):
        if seen[i]:
            continue
        cyc = []
        j = i
        while not seen[j]:
            seen[j] = True
            cyc.append(j)
            j = (j + h) % L
        changes = sum(w[cyc[t]] != w[cyc[(t + 1) % len(cyc)]] for t in range(len(cyc)))
        out.append(changes)
    return sorted(out)


def partitions_into_parts_ge2(D: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []

    def rec(rem: int, max_part: int, cur: list[int]) -> None:
        if rem == 0:
            res.append(tuple(sorted(cur, reverse=True)))
            return
        for p in range(min(max_part, rem), 1, -1):
            rec(rem - p, p, cur + [p])

    rec(D, D, [])
    # unique
    return sorted(set(res))


# --- [A] constants / Phi threshold ---
def check_A() -> int:
    n = 0
    if not (Decimal("0.284") < F < Decimal("0.285")):
        fail("f out of range")
    n += 1
    if not (LN_INV_F >= Decimal("1.255")):
        fail("ln(1/f) too small")
    n += 1
    if phi_upper(192, 2, 4) > BETA_THRESH:
        fail("Phi(192,2,4) should certify")
    n += 1
    if phi_upper(196, 2, 4) <= BETA_THRESH:
        fail("Phi(196,2,4) should be uncertified")
    n += 1
    if phi_upper(200, 2, 4) <= BETA_THRESH:
        fail("Phi(200,2,4) should be uncertified")
    n += 1
    # monotone enough sanity: 188 certifies
    if phi_upper(188, 2, 4) > BETA_THRESH:
        fail("Phi(188,2,4) should certify")
    n += 1
    ok("A", n)
    return n


# --- [B] (2,4) (k,s,D) table and formula ---
FEASIBLE_24 = {(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)}


def ksD_for_alignments(g: str, s: str, rho1: int, rho2: int) -> tuple[int, int, int, int, int, int]:
    L = len(s)
    r1 = rot(g, rho1)
    r2 = rot(g, rho2)
    e1 = mm(r1, s)
    e2 = mm(r2, s)
    M1 = {j for j in range(L) if r1[j] != s[j]}
    M2 = {j for j in range(L) if r2[j] != s[j]}
    inter = M1 & M2
    k = len(inter)
    s_cnt = sum(1 for j in inter if r1[j] != r2[j])
    D = mm(r1, r2)
    return e1, e2, k, s_cnt, D, len(M1 ^ M2)


def check_B() -> int:
    n = 0
    # algebraic table
    # enumerate all k,s with 0<=s<=k<=2
    expected = set()
    for k in range(0, 3):
        for s_cnt in range(0, k + 1):
            D = 6 - 2 * k + s_cnt
            if D >= 4 and D <= 6:
                expected.add((k, s_cnt, D))
    if expected != FEASIBLE_24:
        fail(f"feasible table mismatch: {expected}")
    n += 1
    # excluded cases
    for k, s_cnt, D in [(1, 0, 4), (2, 0, 2), (2, 1, 3), (2, 2, 4)]:
        if 6 - 2 * k + s_cnt != D:
            fail("formula arithmetic")
        n += 1

    def check_pair(g: str, s: str) -> int:
        m = 0
        L = len(s)
        prof = [mm(rot(g, r), s) for r in range(L)]
        for rho1 in range(L):
            for rho2 in range(rho1 + 1, L):
                e1, e2, k, s_cnt, D, symdiff = ksD_for_alignments(g, s, rho1, rho2)
                # formula
                if D != e1 + e2 - 2 * k + s_cnt:
                    fail(f"formula fail L={L} e1={e1} e2={e2} k={k} s={s_cnt} D={D}")
                if D != symdiff + s_cnt:
                    fail("symmetric-difference formula fail")
                m += 2
                # check (2,4) cases
                pair = tuple(sorted((e1, e2)))
                if pair == (2, 4):
                    if (k, s_cnt, D) not in FEASIBLE_24:
                        fail(f"unexpected (2,4) structure {(k,s_cnt,D)}")
                    if D < 4 or D > 6:
                        fail("D out of range for (2,4)")
                    # e1==2 means transposition (equal composition context)
                    m += 2
        return m

    # exhaustive L=8 canonical balanced primitive pairs
    L = 8
    can = canonical_balanced_primitive(L)
    # pair with all rotations of others
    for i, g in enumerate(can):
        for s in can:
            if g == s:
                continue
            for r in range(L):
                s2 = rot(s, r)
                if s2 == g:
                    continue
                n += check_pair(g, s2)
    # sampled L=12
    rng = random.Random(5062401)
    for _ in range(120):
        g = random_balanced_word(12, rng)
        s = random_balanced_word(12, rng)
        if not primitive(g) or not primitive(s):
            continue
        if any(rot(g, r) == s for r in range(12)):
            continue
        n += check_pair(g, s)
    # sampled L=16
    for _ in range(80):
        g = random_balanced_word(16, rng)
        s = random_balanced_word(16, rng)
        if not primitive(g) or not primitive(s):
            continue
        if any(rot(g, r) == s for r in range(16)):
            continue
        n += check_pair(g, s)
    ok("B", n)
    return n


# --- [C] cycle-partition extension + alphabet note ---
def check_C() -> int:
    n = 0
    # partition tables
    if partitions_into_parts_ge2(4) != [(2, 2), (4,)]:
        fail("D=4 partitions wrong")
    n += 1
    if partitions_into_parts_ge2(5) != [(3, 2), (5,)]:
        fail("D=5 partitions wrong")
    n += 1
    if partitions_into_parts_ge2(6) != [(2, 2, 2), (3, 3), (4, 2), (6,)]:
        fail("D=6 partitions wrong")
    n += 1

    # cycle-sum identity and partitions observed
    rng = random.Random(5062402)
    for L in [8, 12, 16, 20, 24]:
        for _ in range(120):
            w = random_balanced_word(L, rng)
            for h in range(1, L):
                parts = cycle_decomposition_D(w, h)
                D = sum(parts)
                if D != mm(w, rot(w, h)):
                    fail(f"cycle sum mismatch L={L} h={h}")
                n += 1
                pos = tuple(sorted((p for p in parts if p > 0), reverse=True))
                if D in (4, 5, 6):
                    allowed = set(partitions_into_parts_ge2(D))
                    if pos not in allowed:
                        fail(f"bad partition D={D} pos={pos}")
                    n += 1
                # each positive part >=2
                for p in parts:
                    if p == 1:
                        fail("cycle change count 1 impossible")
                n += 1

    # odd change count is realizable over DNA alphabet
    w = "TTAGTTGT"  # known example: D=5 at h=1
    if mm(w, rot(w, 1)) != 5:
        fail("odd D witness broken")
    parts = tuple(sorted((p for p in cycle_decomposition_D(w, 1) if p > 0), reverse=True))
    if parts != (5,):
        fail(f"odd D witness partition {parts}")
    n += 1

    # another odd example: D=5 with partition (3,2) on L=8, h=2 (two cycles of length 4)
    # construct: cycle 0,2,4,6 gives 3 changes, cycle 1,3,5,7 gives 2 changes
    w2 = list("A" * 8)
    # cycle 0,2,4,6 indices: set values to A,C,G,A -> changes at (A,C),(C,G),(G,A)=3
    w2[0], w2[2], w2[4], w2[6] = 'A', 'C', 'G', 'A'
    # cycle 1,3,5,7: A,A,C,C -> changes 2
    w2[1], w2[3], w2[5], w2[7] = 'A', 'A', 'C', 'C'
    w2s = ''.join(w2)
    if mm(w2s, rot(w2s, 2)) != 5:
        fail(f"constructed (3,2) witness gave D={mm(w2s, rot(w2s,2))}")
    parts2 = tuple(sorted((p for p in cycle_decomposition_D(w2s, 2) if p > 0), reverse=True))
    if parts2 != (3, 2):
        fail(f"constructed (3,2) partition wrong: {parts2}")
    n += 1

    # binary alphabet: odd change count impossible per cycle
    rng2 = random.Random(5062403)
    for m in [5, 7, 8, 9, 13]:
        for _ in range(200):
            # one cycle: random binary word
            wb = ''.join(rng2.choice("AC") for _ in range(m))
            # changes in a single cycle shift by 1
            c = sum(wb[i] != wb[(i + 1) % m] for i in range(m))
            if c % 2 != 0:
                fail(f"binary cycle odd change count {c}")
            n += 1

    ok("C", n)
    return n


# --- [D] balance+composition constraints on cycle partitions ---
def two_change_run_lengths(w: str, h: int, cycle: list[int]) -> tuple[str, str, int, int] | None:
    """If cycle has exactly 2 changes, return (X,Y,r,m-r) for runs X^r Y^(m-r)."""
    m = len(cycle)
    vals = [w[cycle[t]] for t in range(m)]
    changes = [t for t in range(m) if vals[t] != vals[(t + 1) % m]]
    if len(changes) != 2:
        return None
    t0, t1 = changes
    # run starting at t0+1 is constant = vals[t0+1] until t1
    X = vals[(t0 + 1) % m]
    Y = vals[(t1 + 1) % m]
    r = (t1 - t0) % m
    r2 = m - r
    # verify
    for i in range(m):
        idx = (t0 + 1 + i) % m
        expected = X if i < r else Y
        if vals[idx] != expected:
            return None
    if X == Y:
        return None
    return X, Y, r, r2


def check_D() -> int:
    n = 0
    rng = random.Random(5062404)

    def check_word(w: str) -> int:
        mcount = 0
        L = len(w)
        for h in range(1, L):
            D = mm(w, rot(w, h))
            decomp = []
            seen = [False] * L
            for i in range(L):
                if seen[i]:
                    continue
                cyc = []
                j = i
                while not seen[j]:
                    seen[j] = True
                    cyc.append(j)
                    j = (j + h) % L
                c = sum(w[cyc[t]] != w[cyc[(t + 1) % len(cyc)]] for t in range(len(cyc)))
                decomp.append((cyc, c))
            if sum(c for _, c in decomp) != D:
                fail("D decomposition sum")
            mcount += 1
            pos = [(cyc, c) for cyc, c in decomp if c > 0]
            # 2-change cycles have two-run structure
            for cyc, c in pos:
                if c == 2:
                    tr = two_change_run_lengths(w, h, cyc)
                    if tr is None:
                        fail("2-change cycle not two-run")
                    X, Y, r, r2 = tr
                    if r + r2 != len(cyc):
                        fail("run lengths bad")
                    if r <= 0 or r2 <= 0:
                        fail("run length zero")
                    mcount += 1
            # D=4 (2,2) balance condition (mod m)
            if D == 4 and len(pos) == 2 and all(c == 2 for _, c in pos):
                (cyc1, _), (cyc2, _) = pos
                t1 = two_change_run_lengths(w, h, cyc1)
                t2 = two_change_run_lengths(w, h, cyc2)
                if t1 is None or t2 is None:
                    fail("2-change decomposition missing")
                X1, Y1, r1, s1 = t1
                X2, Y2, r2, s2 = t2
                mcyc = len(cyc1)
                if len(cyc2) != mcyc:
                    # different cycle lengths only possible if different gcd? no, same h
                    pass
                # constant cycles contribution
                const_counts = {a: 0 for a in ALPH}
                for cyc, c in decomp:
                    if c == 0:
                        a = w[cyc[0]]
                        const_counts[a] += len(cyc)
                # total per letter
                total = {a: const_counts[a] for a in ALPH}
                for a in ALPH:
                    # contribution of a 2-run cycle: r if a==X, m-r if a==Y, else 0
                    for (X, Y, r, srun) in [(X1, Y1, r1, s1), (X2, Y2, r2, s2)]:
                        if a == X:
                            total[a] += r
                        elif a == Y:
                            total[a] += srun
                for a in ALPH:
                    if total[a] != w.count(a):
                        fail(f"balance decomposition mismatch a={a} total={total[a]} count={w.count(a)}")
                mcount += 1
                # mod m / balance condition (23struct Lemma 3 consequence)
                if balanced(w):
                    for a in ALPH:
                        if const_counts[a] % mcyc != 0:
                            fail("constant cycle contribution not multiple of m")
                        if total[a] != L // 4:
                            fail("balanced but total != L/4")
                    mcount += 1
        return mcount

    # exhaustive L=8
    for w in all_balanced_words(8):
        n += check_word(w)
    # sampled L=12,16,20
    for L in [12, 16, 20]:
        for _ in range(60):
            w = random_balanced_word(L, rng)
            n += check_word(w)
    ok("D", n)
    return n


# --- [E] (2,4) realizations: D/(k,s) structure in searched families ---
def scan_swaps_Sm(m: int, limit: int | None = None, mode: str = "all") -> dict:
    S = make_S(m)
    L = len(S)
    seen = 0
    out = Counter()
    examples: dict[tuple[int, int, int], tuple] = {}

    def pairs():
        if mode == "0t":
            for t in range(1, L):
                if S[0] != S[t]:
                    yield 0, t
        elif mode == "sample":
            rng = random.Random(5062400 + m)
            all_pairs = [(i, j) for i in range(L) for j in range(i + 1, L) if S[i] != S[j]]
            rng.shuffle(all_pairs)
            for p in all_pairs:
                yield p
        else:
            for i in range(L):
                for j in range(i + 1, L):
                    if S[i] != S[j]:
                        yield i, j

    for i, j in pairs():
        g = list(S)
        g[i], g[j] = g[j], g[i]
        g = "".join(g)
        seen += 1
        if limit is not None and seen > limit:
            return {"seen": seen - 1, "counts": out, "examples": examples}
        e_rhos = [mm(rot(g, r), S) for r in range(L)]
        prof = sorted(e_rhos)
        e1, e2 = prof[0], prof[1]
        if (e1, e2) != (2, 4):
            continue
        rho1 = next(r for r in range(L) if e_rhos[r] == e1)
        rho2 = next(r for r in range(L) if e_rhos[r] == e2 and r != rho1)
        e1c, e2c, k, s_cnt, D, _ = ksD_for_alignments(g, S, rho1, rho2)
        pair = tuple(sorted((e1c, e2c)))
        if pair != (2, 4):
            continue
        key = (k, s_cnt, D)
        out[key] += 1
        if key not in examples:
            examples[key] = (i, j, prof[:10], float(beta_from_profile(prof)))
    return {"seen": seen, "counts": out, "examples": examples}


def check_E() -> int:
    n = 0
    # small exhaustive
    for m in [5, 10, 20]:
        r = scan_swaps_Sm(m)
        for key, cnt in r["counts"].items():
            if key not in FEASIBLE_24:
                fail(f"unexpected (2,4) structure {key} at m={m}")
            n += 1
        if m >= 10 and sum(r["counts"].values()) == 0:
            fail(f"expected some (2,4) swaps at m={m}")
        n += 1

    # L=196,200: deterministic sample of general swaps (fast enough)
    for m in [49, 50]:
        r = scan_swaps_Sm(m, limit=200, mode="sample")
        for key, cnt in r["counts"].items():
            if key not in FEASIBLE_24:
                fail(f"unexpected (2,4) structure {key} at m={m}")
            n += 1
        if sum(r["counts"].values()) == 0:
            fail(f"expected some (2,4) swaps at m={m}")
        n += 1

    # block-base boundary family: D=4 realization (from family2 note)
    # B_m = A^m C^m G^m T^m, S^B_m = swap(B_m, m-1, m)
    for m in [5, 10, 20, 49, 50]:
        B = ("A" * m) + ("C" * m) + ("G" * m) + ("T" * m)
        L = 4 * m
        S = list(B)
        S[m - 1], S[m] = S[m], S[m - 1]
        S = "".join(S)
        if not balanced(B) or not balanced(S):
            fail("block base not balanced")
        if not primitive(B) or not primitive(S):
            fail("block base/family not primitive")
        prof = profile(B, S)
        if prof[0] != 2 or prof[1] != 4:
            fail(f"block-base family not (2,4) at m={m}: {prof[:5]}")
        e_rhos = [mm(rot(B, r), S) for r in range(L)]
        rho1 = 0
        if e_rhos[rho1] != 2:
            fail("rho1 not 0")
        rho2 = 1 if e_rhos[1] == 4 else (L - 1)
        if e_rhos[rho2] != 4:
            fail("rho2 not 1/L-1")
        e1c, e2c, k, s_cnt, D, _ = ksD_for_alignments(B, S, rho1, rho2)
        if (e1c, e2c, D) != (2, 4, 4):
            fail(f"block-base family bad (e1,e2,D)=({e1c},{e2c},{D})")
        if (k, s_cnt, D) not in FEASIBLE_24:
            fail("block-base family structure not feasible")
        if mm(B, rot(B, 1)) != 4:
            fail("D(B_m,1) != 4")
        n += 2

    ok("E", n)
    return n


# --- [F] 4k lower-bound threshold / search-space implication sanity ---
def check_F() -> int:
    n = 0
    # 4k-shift-only lower bound for (2,4): f^2 + (m-1)*f^4
    b49 = F**2 + Decimal(48) * F**4
    b50 = F**2 + Decimal(49) * F**4
    if not (b49 < BETA_THRESH < b50):
        fail(f"4k threshold wrong: b49={b49} b50={b50}")
    n += 1
    # equals Phi upper at these points? (algebraic identity for extremal profile)
    # Phi(196,2,4) should be >= b49 (extremal includes 49*4 etc)
    if phi_upper(196, 2, 4) < b49:
        fail("Phi below 4k lower bound")
    n += 1
    # at L=196 the extremal is (2, 4*49, 194, 196*145)
    prof196 = [2] + [4] * 49 + [194] + [196] * 145
    if len(prof196) != 196:
        fail("extremal profile length")
    n += 1
    if sum(prof196) != 3 * 196 * 196 // 4:
        fail("extremal profile sum")
    n += 1
    b196 = beta_from_profile(prof196)
    if abs(b196 - phi_upper(196, 2, 4)) > Decimal("1e-40"):
        fail("extremal profile beta != Phi upper")
    n += 1
    # L=200 extremal
    prof200 = [2] + [4] * 50 + [198] + [200] * 148
    if len(prof200) != 200 or sum(prof200) != 3 * 200 * 200 // 4:
        fail("L=200 extremal profile")
    n += 1
    b200 = beta_from_profile(prof200)
    if abs(b200 - phi_upper(200, 2, 4)) > Decimal("1e-40"):
        fail("L=200 extremal != Phi")
    n += 1
    ok("F", n)
    return n


def main() -> None:
    if MUTATE:
        # Mutation: wrongly treat D=5 as parity-forbidden over DNA alphabet.
        w = "TTAGTTGT"
        D = mm(w, rot(w, 1))
        if D == 5:
            print("MUTATION FAIL (1 bad case): D=5 was treated as parity-forbidden over DNA alphabet")
            sys.exit(1)
        print("mutation not triggered")
        sys.exit(0)

    total = 0
    total += check_A()
    total += check_B()
    total += check_C()
    total += check_D()
    total += check_E()
    total += check_F()
    print(f"OK ({total} checks)")


if __name__ == "__main__":
    main()
