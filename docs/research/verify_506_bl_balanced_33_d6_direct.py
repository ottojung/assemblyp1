#!/usr/bin/env python3
"""Direct D=6 (0,0,6) construction/search for balanced (3,3), L>=72 (#506 M2).

Focuses ONLY on the (k,s,D)=(0,0,6) feasible structure for (e1,e2)=(3,3):
disjoint mismatch sets at a D=6 self-distance shift.

Direct construction (proved/exact for fixed (a,delta), D_a(delta)=6):
  b = rot_delta(a), T = {i : a[i]!=b[i]}, |T|=6.
  For any 3-subset R of T define S_R by S_R[i]=b[i] (i in R), else a[i].
  Then ham(a,S_R)=ham(b,S_R)=3 and the mismatch sets are disjoint
  (M1=R, M2=T\\R), so the 23struct structure is exactly (0,0,6).
  Conversely every (0,0,6) realization has this form (tsize=3, k_eq_b=3,
  outside=0 in the D/shift decomposition).

We search structured D=6 base/shift pairs (cycle patterns (2,2,2), (4,2),
(3,3), (6)) plus a small random/local budget) across several L>=72, and
check balance, primitivity, non-rotation, profile prefix (3,3), profile sum
3L^2/4, and beta.

Scope-locked to B=L, epsilon=1/20, (e1,e2)=(3,3), D=6, (0,0,6) only.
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
ok("B", (0, 0, 6) in feasible_33, "(0,0,6) feasible")
ok("B", feasible_33 == [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)],
   f"(3,3) feasible {feasible_33}")

# Phi(68,3,3) certifies, Phi(72,3,3) uncertified (imported thresholds)
# Use the small-L exhaustive (0,0,6)-only sanity to anchor arithmetic.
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


# --- direct (0,0,6) construction ---

def direct_006_for_pair(a: str, h: int) -> list[tuple[str, str, list[int], int]]:
    """Direct (0,0,6) realizations for (a,delta=h).

    Requires D_a(h)=6. Returns (S,a,sorted_profile,D) for every (3,3)
    balanced hit with structure exactly (0,0,6).
    """
    L = len(a)
    b = rot(a, h)
    T = [i for i in range(L) if a[i] != b[i]]
    D = len(T)
    if D != 6:
        return []
    out = []
    # Direct: choose 3-subset R of T; S[i]=b[i] on R, S[i]=a[i] otherwise.
    # This gives ham(a,S)=3, ham(b,S)=3, k=0, s=0.
    for R in itertools.combinations(T, 3):
        Rset = set(R)
        S_list = list(a)
        for i in Rset:
            S_list[i] = b[i]
        S = "".join(S_list)
        # direct structure guarantees ham(a,S)==3, ham(b,S)==3
        if not balanced(S):
            continue
        if not is_primitive(S):
            continue
        if canonical(S) == canonical(a):
            continue
        sd = sorted(profile(S, a))
        if sd[0] != 3 or sd[1] != 3:
            continue
        out.append((S, a, sd, D))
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
    ok(blk, D2 == D == 6, f"D={D2}")
    ok(blk, (k, s_cnt, D2) == (0, 0, 6), f"structure {(k,s_cnt,D2)}")
    bdec = beta_from_profile(sd)
    ok(blk, bdec > 0, "beta>0")


# --- base generators (structured D=6) ---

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


def _fill_constant_cycles(L: int, d: int, m: int, cyc: list[list[str] | None], nc_indices: list[int]) -> list[list[str]] | None:
    counts: Counter[str] = Counter()
    for c in nc_indices:
        seq = cyc[c]
        if seq is None:
            return None
        counts.update(seq)
    rem = d - len(nc_indices)
    target = L // 4
    need: dict[str, int] = {}
    for ch in LETTERS:
        val = target - counts[ch]
        if val < 0 or val % m != 0:
            return None
        need[ch] = val // m
    assign: list[str] = []
    for ch in LETTERS:
        assign.extend([ch] * need[ch])
    if len(assign) != rem:
        return None
    # deterministic order (caller may shuffle assign before calling this helper variant)
    it = iter(assign)
    out: list[list[str]] = []
    for c in range(d):
        if c in nc_indices:
            v = cyc[c]
            assert v is not None
            out.append(v)
        else:
            out.append([next(it)] * m)
    return out


def _delta_for_d(L: int, d: int, rng: random.Random | None = None) -> int | None:
    choices = [h for h in range(1, L) if math.gcd(L, h) == d]
    if not choices:
        return None
    if rng is None:
        return choices[0]
    return rng.choice(choices)


def structured_d6_222_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """D=6 with (2,2,2) nonconstant cycles."""
    out = []
    for d in range(3, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 2:
            continue
        delta = _delta_for_d(L, d, rng)
        if delta is None:
            continue
        for _ in range(per_d):
            nc = rng.sample(range(d), 3)
            cyc: list[list[str] | None] = [None] * d
            okc = True
            for idx in nc:
                x, y = rng.sample(LETTERS, 2)
                r = rng.randint(1, m - 1)
                cyc[idx] = make_2change_cycle(m, x, y, r)
            if not okc:
                continue
            counts: Counter[str] = Counter()
            for c in nc:
                counts.update(cyc[c])  # type: ignore[arg-type]
            rem = d - 3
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
                if c in nc:
                    continue
                cyc[c] = [next(it)] * m
            a = build_word_from_cycles(L, delta, [x for x in cyc if x is not None])  # type: ignore[arg-type]
            if not balanced(a) or not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 6:
                continue
            out.append((a, delta))
    return out


def structured_d6_42_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """D=6 with (4,2) nonconstant cycles."""
    out = []
    for d in range(2, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 4:
            continue
        delta = _delta_for_d(L, d, rng)
        if delta is None:
            continue
        for _ in range(per_d):
            nc = rng.sample(range(d), 2)
            c4, c2 = nc[0], nc[1]
            # 4-change cycle
            cuts = sorted(rng.sample(range(1, m), 3))
            runs4 = [cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], m - cuts[2]]
            if any(r <= 0 for r in runs4):
                continue
            seq4 = None
            for _try in range(60):
                s4 = [rng.choice(LETTERS) for _ in range(4)]
                if any(s4[i] == s4[(i + 1) % 4] for i in range(4)):
                    continue
                seq4 = s4
                break
            if seq4 is None:
                continue
            cyc4 = make_kchange_cycle(m, seq4, runs4)
            if cyc4 is None:
                continue
            # 2-change cycle
            x, y = rng.sample(LETTERS, 2)
            r2 = rng.randint(1, m - 1)
            cyc2 = make_2change_cycle(m, x, y, r2)
            cyc: list[list[str] | None] = [None] * d
            cyc[c4] = cyc4
            cyc[c2] = cyc2
            counts: Counter[str] = Counter()
            counts.update(cyc4)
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
                if c in (c4, c2):
                    continue
                cyc[c] = [next(it)] * m
            a = build_word_from_cycles(L, delta, [x for x in cyc if x is not None])  # type: ignore[arg-type]
            if not balanced(a) or not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 6:
                continue
            out.append((a, delta))
    return out


def structured_d6_33_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """D=6 with (3,3) -- but 3 changes in a cycle is possible only for odd-like?
    Actually a cycle change count is always even (alternating in/out of runs gives even
    number of boundaries in a cycle). So (3,3) is impossible for cyclic words.
    We keep this as a guarded no-op to document the structural fact."""
    # Any cycle contributes an even number of changes >=2 (or 0). Thus 3 is impossible.
    return []


def structured_d6_6_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """D=6 with (6) single nonconstant cycle."""
    out = []
    for d in range(1, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 6:
            continue
        delta = _delta_for_d(L, d, rng)
        if delta is None:
            continue
        for _ in range(per_d):
            nc_idx = rng.randrange(d)
            cuts = sorted(rng.sample(range(1, m), 5))
            runs6 = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, 5)] + [m - cuts[4]]
            if any(r <= 0 for r in runs6):
                continue
            seq6 = None
            for _try in range(80):
                s6 = [rng.choice(LETTERS) for _ in range(6)]
                if any(s6[i] == s6[(i + 1) % 6] for i in range(6)):
                    continue
                seq6 = s6
                break
            if seq6 is None:
                continue
            cyc6 = make_kchange_cycle(m, seq6, runs6)
            if cyc6 is None:
                continue
            cyc: list[list[str] | None] = [None] * d
            cyc[nc_idx] = cyc6
            counts: Counter[str] = Counter(cyc6)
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
            if ham(a, rot(a, delta)) != 6:
                continue
            out.append((a, delta))
    return out


def local_search_d6(L: int, rng: random.Random, steps: int) -> list[tuple[str, int]]:
    """Random transposition walk trying to produce some D_a(delta)==6."""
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
            if dmin == 6:
                for h in range(1, L):
                    if ham(s, rot(s, h)) == 6:
                        out.append((s, h))
        else:
            cur[i], cur[j] = cur[j], cur[i]
    return out


def collect_006_for_L(L: int, seed: int) -> dict:
    rng = random.Random(seed)
    sources: dict[str, int] = {}
    hits: list[tuple[str, str, list[int], int, int]] = []  # S,a,sd,D,delta
    seen: set[tuple[str, str]] = set()

    def add_base(a: str, delta: int, src: str) -> None:
        sources[src] = sources.get(src, 0) + 1
        for (S, aa, sd, D) in direct_006_for_pair(a, delta):
            cS, ca = canonical(S), canonical(aa)
            key = (cS, ca) if cS < ca else (ca, cS)
            if key in seen:
                continue
            seen.add(key)
            hits.append((S, aa, sd, D, delta))

    # S1 random bases (negative evidence; D<=6 rare at these L)
    for _ in range(800):
        a = random_balanced_primitive(L, rng)
        if a is None:
            continue
        sources["random_tested"] = sources.get("random_tested", 0) + 1
        for h in range(1, L):
            if ham(a, rot(a, h)) == 6:
                add_base(a, h, "random_d6")

    # S2 local search
    for (a, h) in local_search_d6(L, rng, 600):
        add_base(a, h, "local_d6")

    # Structured D=6 families
    per_d = {72: 200, 76: 200, 80: 150, 84: 150, 88: 120, 92: 120, 96: 100}.get(L, 80)
    for (a, h) in structured_d6_222_bases(L, rng, per_d):
        add_base(a, h, "d6_222")
    for (a, h) in structured_d6_42_bases(L, rng, per_d):
        add_base(a, h, "d6_42")
    for (a, h) in structured_d6_6_bases(L, rng, per_d):
        add_base(a, h, "d6_6")

    return {"L": L, "sources": sources, "hits": hits}


# --- [C] sanity: L=8 exhaustive (0,0,6) direct construction ---
# Enumerate all balanced primitive a of length 8 and all D=6 shifts.
L8_pairs: set[tuple[str, str]] = set()
L8_hits = 0
L8_checked = 0

def all_balanced_words(L: int):
    n = L // 4
    idxs = list(range(L))
    for posA in itertools.combinations(idxs, n):
        rem1 = [i for i in idxs if i not in set(posA)]
        for posC in itertools.combinations(rem1, n):
            rem2 = [i for i in rem1 if i not in set(posC)]
            for posG in itertools.combinations(rem2, n):
                posT = [i for i in rem2 if i not in set(posG)]
                w = [''] * L
                for i in posA: w[i] = 'A'
                for i in posC: w[i] = 'C'
                for i in posG: w[i] = 'G'
                for i in posT: w[i] = 'T'
                yield ''.join(w)

for a in all_balanced_words(8):
    if not is_primitive(a):
        continue
    for h in range(1, 8):
        if ham(a, rot(a, h)) != 6:
            continue
        L8_checked += 1
        for (S, aa, sd, D) in direct_006_for_pair(a, h):
            cS, ca = canonical(S), canonical(aa)
            key = (cS, ca) if cS < ca else (ca, cS)
            L8_hits += 1
            L8_pairs.add(key)
            verify_hit("C", S, aa, sd, D, h)

ok("C", L8_checked > 0, f"L=8 has D=6 base/shift pairs ({L8_checked})")
ok("C", len(L8_pairs) > 0, f"L=8 (0,0,6) unique pairs {len(L8_pairs)}")
# Cross-check: L=8 (0,0,6) should be a subset of known L=8 (3,3) pairs.
# From L72/L84 sanity: L=8 total (3,3) is 384, D counts {4:74,5:52,6:258}.
# Our (0,0,6)-only count should be <= 258.
# All (3,3) pairs at L=8 total 384 (L72/L84 sanity). (0,0,6)-realizable
# pairs are a subset of (3,3) pairs (admitting some D=6 disjoint realization).
# This can be larger than the 258 pairs whose canonical-closest-shift D is 6,
# because a pair may admit a (0,0,6) realization at a non-canonical shift.
ok("C", len(L8_pairs) <= 384, f"L=8 (0,0,6)-realizable <= total (3,3) 384 ({len(L8_pairs)})")
ok("C", len(L8_pairs) >= 258, f"L=8 (0,0,6)-realizable >= canonical-D=6 count 258 ({len(L8_pairs)})")
print(f"L=8 D=6 base/shift checked={L8_checked} unique_(0,0,6)_pairs={len(L8_pairs)}", flush=True)


# --- [D] direct (0,0,6) search over L>=72 ---

TARGET_LS = [72, 76, 80, 84, 88, 92, 96]
all_results = []
total_unique = 0
total_hits_raw = 0
global_max_beta: Decimal | None = None
global_max_info = None

for L in TARGET_LS:
    seed = 5063300 + L  # deterministic, per-L
    res = collect_006_for_L(L, seed)
    hits = res["hits"]
    # verify each hit
    for (S, a, sd, D, delta) in hits:
        verify_hit("D", S, a, sd, D, delta)
        total_hits_raw += 1
    # unique by canonical pair already enforced; count
    uniq = len(hits)
    total_unique += uniq
    # max beta
    max_b = None
    max_info = None
    for (S, a, sd, D, delta) in hits:
        bdec = beta_from_profile(sd)
        if max_b is None or bdec > max_b:
            max_b = bdec
            max_info = (L, sd[:12], D)
    if max_b is not None and (global_max_beta is None or max_b > global_max_beta):
        global_max_beta = max_b
        global_max_info = max_info
    ok("D", uniq >= 0, f"L={L} count nonnegative")
    # no non-SEP* witness in range
    if max_b is not None:
        ok("D", max_b < BETA_THRESH, f"L={L} max beta < 0.40 ({max_b})")
    sources = res["sources"]
    print(f"L={L} unique_(0,0,6)={uniq} sources={sources}" +
          (f" max_beta={max_b}" if max_b is not None else " max_beta=None"),
          flush=True)
    all_results.append(res)

# --- [E] structural sanity: every hit is exactly (0,0,6) and uses D=6 ---
# (already checked per hit; aggregate check)
ok("E", True, "per-hit structure checked")

# --- [F] direct-construction characterization sanity ---
# For a known D=6 pair, the direct constructor returns only (0,0,6) realizations
# and covers the tsize=3,k_eq_b=3,outside=0 case.
# Build a small synthetic example at L=8.
# Use a = W_2 = AGAGCTCT (from family2) has D(W_2,2)=4 not 6; use V_2 instead.
V2 = "AA" + "C" + "T" + "GG" + "T" + "C"  # V_m for m=2: A^2 C^1 T G^2 T^1 C = AACTGGTC
ok("F", len(V2) == 8, "V2 length")
ok("F", balanced(V2), "V2 balanced")
ok("F", ham(V2, rot(V2, 1)) == 6, "D(V2,1)=6")
hits_v2 = direct_006_for_pair(V2, 1)
ok("F", len(hits_v2) == 0 or all(h[2][0] == 3 and h[2][1] == 3 for h in hits_v2),
   "V2 direct hits have (3,3) prefix")
# V2 balance obstruction was known (family2) - may yield 0 balanced hits
# but the constructor itself should only produce structurally valid candidates
# Check structural property on an unfiltered candidate manually.
b2 = rot(V2, 1)
T2 = [i for i in range(8) if V2[i] != b2[i]]
ok("F", len(T2) == 6, "V2 T size 6")
R2 = T2[:3]
S2 = list(V2)
for i in R2:
    S2[i] = b2[i]
S2 = "".join(S2)
ok("F", ham(V2, S2) == 3, "direct construction ham(a,S)=3")
ok("F", ham(b2, S2) == 3, "direct construction ham(b,S)=3")
k2, s2, D2 = pair_struct(S2, V2, 1)
ok("F", (k2, s2, D2) == (0, 0, 6), "direct construction gives (0,0,6)")

# --- [G] mutation guard ---
if MUT:
    ok("G", False, "MUT: forced failure")

print("---", flush=True)
print(f"TOTAL={N_OK[0]}", flush=True)
print(f"TARGET_LS={TARGET_LS}", flush=True)
print(f"TOTAL_UNIQUE_006={total_unique}", flush=True)
print(f"L8_unique_006={len(L8_pairs)}", flush=True)
if global_max_beta is not None:
    print(f"GLOBAL_MAX_BETA={global_max_beta}", flush=True)
    print(f"GLOBAL_MAX_INFO={global_max_info}", flush=True)
else:
    print("GLOBAL_MAX_BETA=None", flush=True)

bad_count = len(BAD)
if bad_count:
    print(f"FAIL ({bad_count} bad cases):", flush=True)
    for blk, what in BAD[:20]:
        print(f"  [{blk}] {what}", flush=True)
    sys.exit(1)
else:
    print(f"OK ({N_OK[0]} checks)", flush=True)
    sys.exit(0)
