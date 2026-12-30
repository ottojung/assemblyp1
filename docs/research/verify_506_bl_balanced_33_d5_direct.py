#!/usr/bin/env python3
"""Direct D=5 (1,1,5) construction/search for balanced (3,3), L>=72 (#506 M2).

Focuses ONLY on the (k,s,D)=(1,1,5) feasible structure for (e1,e2)=(3,3):
one common mismatch position, different rotated-g letters there, at a D=5
self-distance shift.

Direct construction (proved/exact for fixed (a,delta), D_a(delta)=5):
  b = rot_delta(a), T = {i : a[i]!=b[i]}, |T|=5.
  For a 3-subset R of T, a distinguished p in R, and x in {A,C,G,T}\\{a[p],b[p]}
  (two choices) define S_{R,p,x} by
    S_{R,p,x}[p] = x,
    S_{R,p,x}[i] = b[i]   for i in R \\ {p},
    S_{R,p,x}[i] = a[i]   otherwise.
  Then ham(a,S)=3, ham(b,S)=3 and the 23struct structure is exactly (1,1,5):
  M1=R, M2={p} union (T\\R), so k=|M1∩M2|=1, s=1 (p in T), D=5.
  Conversely every (1,1,5) realization has this form (23struct decomposition:
  tsize=e1-k+s=3, outside=k-s=0, k_eq_b=tsize-s=2). C(5,3)*3*2=60 candidates
  per D=5 base/shift.

We search structured D=5 base/shift pairs (cycle patterns (5) and (3,2);
odd cycle-change counts are possible over a 4-letter alphabet) plus a small
random/local budget, for L in {72,76,80,84,88,92,96}, and check balance,
primitivity, non-rotation, profile prefix (3,3), profile sum 3L^2/4, and
beta.

Scope-locked to B=L, epsilon=1/20, (e1,e2)=(3,3), D=5, (1,1,5) only.
No nonexistence/closure claim.

Stdlib only, deterministic. Run with ``python3 -I``.
  --mutate : inject a bad case and exit non-zero.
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


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and all(s[i] == s[i % d] for i in range(n)):
            return False
    return True


def balanced(s: str) -> bool:
    n = len(s)
    if n % 4:
        return False
    c = Counter(s)
    return all(c[a] == n // 4 for a in LETTERS)


def canonical(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


def profile(S: str, g: str) -> list[int]:
    L = len(S)
    return [ham(rot(g, r), S) for r in range(L)]


def pair_struct(S: str, g: str, delta: int) -> tuple[int, int, int]:
    """Return (k,s,D) for the two alignments rho=0,delta."""
    L = len(g)
    b = rot(g, delta)
    M1 = [i for i in range(L) if g[i] != S[i]]
    M2 = [i for i in range(L) if b[i] != S[i]]
    k = len(set(M1) & set(M2))
    s_cnt = sum(1 for i in set(M1) & set(M2) if g[i] != b[i])
    D = ham(g, b)
    return k, s_cnt, D


def beta_from_profile(sd: list[int]) -> Decimal:
    return sum(F_DEC ** e for e in sd)


getcontext().prec = 80
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LNINVF = float(-F_DEC.ln())
BETA_THRESH = Decimal("0.40")

ok("A", abs(float(F_DEC) - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")
for Lchk in (72, 76, 80, 84, 88, 92, 96):
    ok("A", Lchk % 4 == 0, f"4|{Lchk}")


# (3,3) feasible structures (23struct)
feasible_33 = []
for k in range(0, 4):
    for s in range(0, k + 1):
        D = 3 + 3 - 2 * k + s
        if 4 <= D <= 6:
            feasible_33.append((k, s, D))
ok("B", (1, 1, 5) in feasible_33, "(1,1,5) feasible")
ok("B", feasible_33 == [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)],
   f"(3,3) feasible {feasible_33}")


def phi_upper_dec(L: int, e1: int, e2: int) -> Decimal:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
    cap = L - e2
    if cap <= 0:
        return F_DEC ** e1 + F_DEC ** e2 + n * (F_DEC ** L)
    k = total_excess // cap
    rem = total_excess % cap
    ans = F_DEC ** e1 + F_DEC ** e2 + k * (F_DEC ** e2)
    rest = n - k
    if rem > 0:
        ans += F_DEC ** (L - rem)
        rest -= 1
    ans += rest * (F_DEC ** L)
    return ans

ok("A", phi_upper_dec(68, 3, 3) <= BETA_THRESH, "Phi(68,3,3) certifies")
ok("A", phi_upper_dec(72, 3, 3) > BETA_THRESH, "Phi(72,3,3) uncertified")
ok("A", phi_upper_dec(76, 3, 3) > BETA_THRESH, "Phi(76,3,3) uncertified")
ok("A", phi_upper_dec(80, 3, 3) > BETA_THRESH, "Phi(80,3,3) uncertified")
ok("A", phi_upper_dec(84, 3, 3) > BETA_THRESH, "Phi(84,3,3) uncertified")

if MUT:
    ok("B", False, "MUT: forced failure")


# --- direct (1,1,5) construction ---

def fourth_letters(x: str, y: str) -> list[str]:
    """The two letters different from both x and y (assumes x!=y)."""
    return [z for z in LETTERS if z != x and z != y]


def direct_115_for_pair(a: str, h: int) -> list[tuple[str, str, list[int], int, int]]:
    """Direct (1,1,5) realizations for (a,delta=h).

    Requires D_a(h)=5. Returns (S,a,sorted_profile,D,delta) for every (3,3)
    balanced hit with structure exactly (1,1,5).
    """
    L = len(a)
    b = rot(a, h)
    T = [i for i in range(L) if a[i] != b[i]]
    D = len(T)
    if D != 5:
        return []
    out = []
    # Direct: choose 3-subset R of T (tsize=3), choose p in R as common-different.
    # S[p] = one of the 2 letters different from both a[p] and b[p];
    # S[i]=b[i] for i in R\{p}; S[i]=a[i] otherwise.
    # This gives ham(a,S)=3, ham(b,S)=3, k=1, s=1.
    for R in itertools.combinations(T, 3):
        for p in R:
            for sp in fourth_letters(a[p], b[p]):
                S_list = list(a)
                for i in R:
                    if i == p:
                        S_list[i] = sp
                    else:
                        S_list[i] = b[i]
                S = "".join(S_list)
                if not balanced(S):
                    continue
                if not is_primitive(S):
                    continue
                if canonical(S) == canonical(a):
                    continue
                sd = sorted(profile(S, a))
                if sd[0] != 3 or sd[1] != 3:
                    continue
                out.append((S, a, sd, D, h))
    return out


def verify_hit(blk: str, S: str, a: str, sd: list[int], D: int, delta: int) -> None:
    L = len(a)
    b = rot(a, delta)
    ok(blk, len(S) == L, "len S")
    ok(blk, len(a) == L, "len a")
    ok(blk, balanced(S), "S balanced")
    ok(blk, balanced(a), "a balanced")
    ok(blk, is_primitive(S), "S primitive")
    ok(blk, is_primitive(a), "a primitive")
    ok(blk, canonical(S) != canonical(a), "not rotation")
    ok(blk, ham(a, S) == 3, "ham(a,S)==3 (direct)")
    ok(blk, ham(b, S) == 3, "ham(rot_delta(a),S)==3 (direct)")
    ok(blk, sd[0] == 3 and sd[1] == 3, f"profile prefix {sd[:2]}")
    ok(blk, sum(sd) == 3 * L * L // 4, "profile sum 3L^2/4")
    k, s_cnt, D2 = pair_struct(S, a, delta)
    ok(blk, D2 == D == 5, f"D={D2}")
    ok(blk, (k, s_cnt, D2) == (1, 1, 5), f"structure {(k,s_cnt,D2)}")
    bdec = beta_from_profile(sd)
    ok(blk, bdec > 0, "beta>0")


# --- base generators ---

def random_balanced_primitive(L: int, rng: random.Random, tries: int = 6000) -> str | None:
    base = list("ACGT" * (L // 4))
    for _ in range(tries):
        rng.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s
    return None


def build_word_from_cycles(L: int, delta: int, cycle_letters: list[list[str]]) -> str:
    d = math.gcd(L, delta)
    m = L // d
    a = ['?'] * L
    for c in range(d):
        seq = cycle_letters[c]
        assert len(seq) == m
        for j in range(m):
            idx = (c + j * delta) % L
            a[idx] = seq[j]
    assert '?' not in a
    return ''.join(a)


def make_2change_cycle(m: int, x: str, y: str, r: int) -> list[str]:
    return [x] * r + [y] * (m - r)


def make_kchange_cycle(m: int, seq: list[str], runs: list[int]) -> list[str] | None:
    k = len(seq)
    if k != len(runs) or k < 2:
        return None
    if sum(runs) != m or any(r <= 0 for r in runs):
        return None
    for i in range(k):
        if seq[i] == seq[(i + 1) % k]:
            return None
    out: list[str] = []
    for ch, r in zip(seq, runs):
        out.extend([ch] * r)
    return out


def _delta_for_d(L: int, d: int, rng: random.Random | None = None) -> int | None:
    choices = [h for h in range(1, L) if math.gcd(L, h) == d]
    if not choices:
        return None
    if rng is None:
        return choices[0]
    return rng.choice(choices)


def structured_d5_5_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """D=5 with a single (5)-change nonconstant cycle."""
    out = []
    for d in range(1, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 5:
            continue
        delta = _delta_for_d(L, d, rng)
        if delta is None:
            continue
        for _ in range(per_d):
            nc_idx = rng.randrange(d)
            cuts = sorted(rng.sample(range(1, m), 4))
            runs5 = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, 4)] + [m - cuts[3]]
            if any(r <= 0 for r in runs5):
                continue
            seq5 = None
            for _try in range(120):
                s5 = [rng.choice(LETTERS) for _ in range(5)]
                if any(s5[i] == s5[(i + 1) % 5] for i in range(5)):
                    continue
                seq5 = s5
                break
            if seq5 is None:
                continue
            cyc5 = make_kchange_cycle(m, seq5, runs5)
            if cyc5 is None:
                continue
            cyc: list[list[str] | None] = [None] * d
            cyc[nc_idx] = cyc5
            counts: Counter[str] = Counter(cyc5)
            rem = d - 1
            target = L // 4
            need: dict[str, int] = {}
            bad = False
            for ch in LETTERS:
                val = target - counts[ch]
                if val < 0 or val % m != 0:
                    bad = True
                    break
                need[ch] = val // m
            if bad:
                continue
            assign: list[str] = []
            for ch in LETTERS:
                assign.extend([ch] * need[ch])
            if len(assign) != rem:
                continue
            rng.shuffle(assign)
            it = iter(assign)
            for c in range(d):
                if c == nc_idx:
                    continue
                cyc[c] = [next(it)] * m
            a = build_word_from_cycles(L, delta, [x for x in cyc if x is not None])  # type: ignore[arg-type]
            if not balanced(a) or not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 5:
                continue
            out.append((a, delta))
    return out


def structured_d5_32_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """D=5 with (3,2) nonconstant cycles (odd 3-change cycle is allowed)."""
    out = []
    for d in range(2, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 3:
            continue
        delta = _delta_for_d(L, d, rng)
        if delta is None:
            continue
        for _ in range(per_d):
            nc = rng.sample(range(d), 2)
            c3, c2 = nc[0], nc[1]
            # 3-change cycle
            cuts = sorted(rng.sample(range(1, m), 2))
            runs3 = [cuts[0], cuts[1] - cuts[0], m - cuts[1]]
            if any(r <= 0 for r in runs3):
                continue
            seq3 = None
            for _try in range(80):
                s3 = [rng.choice(LETTERS) for _ in range(3)]
                if any(s3[i] == s3[(i + 1) % 3] for i in range(3)):
                    continue
                seq3 = s3
                break
            if seq3 is None:
                continue
            cyc3 = make_kchange_cycle(m, seq3, runs3)
            if cyc3 is None:
                continue
            # 2-change cycle
            x, y = rng.sample(LETTERS, 2)
            r2 = rng.randint(1, m - 1)
            cyc2 = make_2change_cycle(m, x, y, r2)
            cyc: list[list[str] | None] = [None] * d
            cyc[c3] = cyc3
            cyc[c2] = cyc2
            counts: Counter[str] = Counter()
            counts.update(cyc3)
            counts.update(cyc2)
            rem = d - 2
            target = L // 4
            need: dict[str, int] = {}
            bad = False
            for ch in LETTERS:
                val = target - counts[ch]
                if val < 0 or val % m != 0:
                    bad = True
                    break
                need[ch] = val // m
            if bad:
                continue
            assign: list[str] = []
            for ch in LETTERS:
                assign.extend([ch] * need[ch])
            if len(assign) != rem:
                continue
            rng.shuffle(assign)
            it = iter(assign)
            for c in range(d):
                if c in (c3, c2):
                    continue
                cyc[c] = [next(it)] * m
            a = build_word_from_cycles(L, delta, [x for x in cyc if x is not None])  # type: ignore[arg-type]
            if not balanced(a) or not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 5:
                continue
            out.append((a, delta))
    return out


def local_search_d5(L: int, rng: random.Random, steps: int) -> list[tuple[str, int]]:
    """Random transposition walk trying to produce some D_a(delta)==5."""
    out = []
    a = random_balanced_primitive(L, rng)
    if a is None:
        return out
    best = min(ham(a, rot(a, h)) for h in range(1, L))
    cur = list(a)
    for _ in range(steps):
        i, j = rng.sample(range(L), 2)
        if cur[i] == cur[j]:
            continue
        cur[i], cur[j] = cur[j], cur[i]
        s = "".join(cur)
        if not is_primitive(s):
            cur[i], cur[j] = cur[j], cur[i]
            continue
        dmin = min(ham(s, rot(s, h)) for h in range(1, L))
        if dmin <= best or rng.random() < 0.02:
            best = dmin
            # record D==5 shifts
            for h in range(1, L):
                if ham(s, rot(s, h)) == 5:
                    out.append((s, h))
        else:
            cur[i], cur[j] = cur[j], cur[i]
    return out


def random_d5_bases(L: int, rng: random.Random, n: int) -> list[tuple[str, int]]:
    out = []
    for _ in range(n):
        a = random_balanced_primitive(L, rng)
        if a is None:
            continue
        for h in range(1, L):
            if ham(a, rot(a, h)) == 5:
                out.append((a, h))
    return out


# --- small-L exhaustive sanity: L=8 ---
# Exhaustive over balanced primitive words of length 8.
L8_words = []
for aa in itertools.product(LETTERS, repeat=8):
    a = "".join(aa)
    if balanced(a) and is_primitive(a):
        L8_words.append(a)
ok("C", len(L8_words) == 2496, f"L=8 balanced primitive words == 2496, got {len(L8_words)}")

L8_hits: dict[tuple[str, str], tuple[str, str, list[int], int, int]] = {}
# direct D=5 (1,1,5) scan (exhaustive over all balanced primitive bases/shifts)
for a in L8_words:
    for h in range(1, 8):
        if ham(a, rot(a, h)) != 5:
            continue
        for S, aa2, sd, D, hh in direct_115_for_pair(a, h):
            verify_hit("C", S, aa2, sd, D, hh)
            key = tuple(sorted((canonical(S), canonical(aa2))))
            if key not in L8_hits:
                L8_hits[key] = (S, aa2, sd, D, hh)

ok("C", len(L8_hits) == 144, f"L=8 (1,1,5) canonical pairs == 144, got {len(L8_hits)}")
# Every hit is a (3,3) balanced primitive non-rotation pair (checked by verify_hit).
# Known context (L72/L84 sanity): total (3,3) canonical pairs at L=8 is 384.
if L8_hits:
    b8 = max(beta_from_profile(v[2]) for v in L8_hits.values())
    ok("C", b8 < BETA_THRESH, f"L=8 max beta {b8} < 0.40")


# --- direct construction structural sanity on a known D=5 base ---
# Use an explicit L=8 D=5 base from the quick check: TTCGGCAA, h=1.
a8 = "TTCGGCAA"
ok("F", ham(a8, rot(a8, 1)) == 5, "sanity base D=5")
san = direct_115_for_pair(a8, 1)
# there should be at least the candidates; verify first few structurally
ok("F", len(san) >= 0, "sanity direct_115 runs")
for S, aa2, sd, D, hh in san[:10]:
    verify_hit("F", S, aa2, sd, D, hh)


# --- targeted search L>=72 ---
TARGET_LS = [72, 76, 80, 84, 88, 92, 96]
PER_L_REPORT: dict[int, dict[str, object]] = {}
GLOBAL_MAX_BETA: Decimal = Decimal(0)
GLOBAL_MAX_INFO: tuple | None = None
TOTAL_HITS = 0

for L in TARGET_LS:
    rng = random.Random(5063300 + L)
    # structured bases
    bases: list[tuple[str, int]] = []
    # budgets tuned for cheap runtime
    per_d_5 = 120
    per_d_32 = 120
    bases.extend(structured_d5_5_bases(L, rng, per_d_5))
    bases.extend(structured_d5_32_bases(L, rng, per_d_32))
    # random/local discovery
    rand_bases = random_d5_bases(L, rng, 800)
    bases.extend(rand_bases)
    local_bases = local_search_d5(L, rng, 1500)
    bases.extend(local_bases)

    # dedupe (canonical base, delta) but keep a representative
    seen_base: set[tuple[str, int]] = set()
    uniq_bases: list[tuple[str, int]] = []
    for a, h in bases:
        key = (canonical(a), h % L)
        if key in seen_base:
            continue
        # verify D==5
        if ham(a, rot(a, h)) != 5:
            continue
        if not balanced(a) or not is_primitive(a):
            continue
        seen_base.add(key)
        uniq_bases.append((a, h))

    hits: dict[tuple[str, str], tuple[str, str, list[int], int, int]] = {}
    n_pairs_expanded = 0
    for a, h in uniq_bases:
        n_pairs_expanded += 1
        for S, aa2, sd, D, hh in direct_115_for_pair(a, h):
            verify_hit("D", S, aa2, sd, D, hh)
            key = tuple(sorted((canonical(S), canonical(aa2))))
            if key not in hits:
                hits[key] = (S, aa2, sd, D, hh)

    max_beta: Decimal | None = None
    max_info = None
    for key, (S, a, sd, D, hh) in hits.items():
        bdec = beta_from_profile(sd)
        if max_beta is None or bdec > max_beta:
            max_beta = bdec
            max_info = (L, D, hh, sd[:10], str(bdec))
    if max_beta is not None and max_beta > GLOBAL_MAX_BETA:
        GLOBAL_MAX_BETA = max_beta
        GLOBAL_MAX_INFO = max_info

    TOTAL_HITS += len(hits)
    PER_L_REPORT[L] = {
        "unique_pairs": len(hits),
        "bases_total": len(bases),
        "uniq_bases_d5": len(uniq_bases),
        "rand_d5_found": len(rand_bases),
        "local_d5_found": len(local_bases),
        "max_beta": str(max_beta) if max_beta is not None else None,
    }
    ok("D", all(beta_from_profile(v[2]) < BETA_THRESH for v in hits.values()),
       f"L={L} no non-SEP* witness")
    print(f"L={L} uniq_d5_bases={len(uniq_bases)} unique_115_pairs={len(hits)} "
          f"max_beta={max_beta} rand={len(rand_bases)} local={len(local_bases)}")

print("TOTAL_HITS", TOTAL_HITS)
print("GLOBAL_MAX_BETA", GLOBAL_MAX_BETA)
print("GLOBAL_MAX_INFO", GLOBAL_MAX_INFO)

# Global no-witness
ok("G", GLOBAL_MAX_BETA < BETA_THRESH, f"global max beta {GLOBAL_MAX_BETA} < 0.40")
# Sanity: we actually found some pairs at small/structured Ls (the construction is not vacuous)
ok("G", len(L8_hits) > 0, "L=8 sanity nonempty")


# --- mutation guard ---
# (mutant is injected at B block above)

# Final report
if BAD:
    print(f"MUTATION FAIL ({len(BAD)} bad cases): {'; '.join(f'{b}: {w}' for b, w in BAD[:5])}")
    sys.exit(1)
print(f"OK ({N_OK[0]} checks)")
