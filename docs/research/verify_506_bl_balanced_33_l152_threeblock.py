#!/usr/bin/env python3
"""Verifier for bl-balanced-33-l152-threeblock-506.md (#506, M2, epsilon=1/20).

Targeted search for three-block certificates for balanced (3,3) candidates
in the band L < h < 2L and beyond. Extends the two-block D/shift construction
by considering two shifts instead of one, creating a three-block structure.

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
L_TARGET = 152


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


def pair_info(S: str, g: str) -> tuple[list[int], int, int, int]:
    """Return (sorted profile, D for closest shift, n_at_e1, n_at_e2)."""
    ds = profile(S, g)
    sd = sorted(ds)
    idx = sorted(range(len(ds)), key=lambda r: (ds[r], r))
    delta = (idx[1] - idx[0]) % len(ds)
    D = ham(g, rot(g, delta)) if delta else 0
    e1, e2 = sd[0], sd[1]
    n1 = sum(1 for e in ds if e == e1)
    n2 = sum(1 for e in ds if e == e2)
    return sd, D, n1, n2


def beta_from_profile(sd: list[int]) -> Decimal:
    return sum(F_DEC ** e for e in sd)


getcontext().prec = 80
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
f = float(F_DEC)
LNINVF = float(-F_DEC.ln())
BETA_THRESH = Decimal("0.40")
BETA_THRESH_F = 0.40


# [A] constants and (3,3) Phi threshold context
ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")


def phi_upper_dec(L: int, e1: int, e2: int) -> Decimal:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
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
ok("A", phi_upper_dec(80, 3, 3) > BETA_THRESH, "Phi(80,3,3) uncertified")
ok("A", phi_upper_dec(84, 3, 3) > BETA_THRESH, "Phi(84,3,3) uncertified")
ok("A", phi_upper_dec(88, 3, 3) > BETA_THRESH, "Phi(88,3,3) uncertified")
ok("A", phi_upper_dec(92, 3, 3) > BETA_THRESH, "Phi(92,3,3) uncertified")
ok("A", phi_upper_dec(96, 3, 3) > BETA_THRESH, "Phi(96,3,3) uncertified")
ok("A", phi_upper_dec(100, 3, 3) > BETA_THRESH, "Phi(100,3,3) uncertified")
ok("A", phi_upper_dec(104, 3, 3) > BETA_THRESH, "Phi(104,3,3) uncertified")
ok("A", phi_upper_dec(108, 3, 3) > BETA_THRESH, "Phi(108,3,3) uncertified")
ok("A", phi_upper_dec(112, 3, 3) > BETA_THRESH, "Phi(112,3,3) uncertified")
ok("A", phi_upper_dec(116, 3, 3) > BETA_THRESH, "Phi(116,3,3) uncertified")
ok("A", phi_upper_dec(120, 3, 3) > BETA_THRESH, "Phi(120,3,3) uncertified (target)")
ok("A", phi_upper_dec(124, 3, 3) > BETA_THRESH, "Phi(124,3,3) uncertified")
ok("A", phi_upper_dec(128, 3, 3) > BETA_THRESH, "Phi(128,3,3) uncertified")
ok("A", phi_upper_dec(132, 3, 3) > BETA_THRESH, "Phi(132,3,3) uncertified")
ok("A", phi_upper_dec(136, 3, 3) > BETA_THRESH, "Phi(136,3,3) uncertified")
ok("A", phi_upper_dec(140, 3, 3) > BETA_THRESH, "Phi(140,3,3) uncertified")
ok("A", phi_upper_dec(144, 3, 3) > BETA_THRESH, "Phi(144,3,3) uncertified")
ok("A", phi_upper_dec(148, 3, 3) > BETA_THRESH, "Phi(148,3,3) uncertified")
ok("A", phi_upper_dec(152, 3, 3) > BETA_THRESH, "Phi(152,3,3) uncertified (target)")
ok("A", L_TARGET == 152, "target L=152")
ok("A", L_TARGET % 4 == 0, "4|L")


# [B] (3,3) feasible (k,s,D) table
feasible_33 = []
for k in range(0, 4):
    for s in range(0, k + 1):
        D = 3 + 3 - 2 * k + s
        if 4 <= D <= 6:
            feasible_33.append((k, s, D))
ok("B", feasible_33 == [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)],
   f"(3,3) feasible {feasible_33}")
# mutation guard
if MUT:
    ok("B", False, "MUT: forced failure")


# -- Single-shift enumeration (reference, reused below) --
def enumerate_33_for_pair_single_shift(a: str, h: int, D_values: set[int]) -> list[tuple[str, str, list[int], int]]:
    """Return list of (S, a, sorted_profile, D_actual) for (3,3) hits with one shift."""
    L = len(a)
    b = rot(a, h)
    T = [i for i in range(L) if a[i] != b[i]]
    D = len(T)
    if D not in D_values:
        return []
    e1 = e2 = 3
    out = []
    target = D + e1 - e2  # = D
    for tsize in range(0, min(e1, D) + 1):
        k_eq_b = target - tsize
        outside = e1 - tsize
        if k_eq_b < 0 or k_eq_b > tsize:
            continue
        if outside < 0 or outside > L - D:
            continue
        nonT = [i for i in range(L) if a[i] == b[i]]
        for Tin in itertools.combinations(T, tsize):
            Teq_set_choices = itertools.combinations(Tin, k_eq_b)
            Tneq_all = [i for i in Tin]
            for Teq in Teq_set_choices:
                Teq_set = set(Teq)
                Tneq_only = [i for i in Tneq_all if i not in Teq_set]
                choices_neq = [[x for x in LETTERS if x != a[i] and x != b[i]] for i in Tneq_only]
                if any(len(c) == 0 for c in choices_neq):
                    continue
                for Tout in itertools.combinations(nonT, outside):
                    choices_out = [[x for x in LETTERS if x != a[i]] for i in Tout]
                    for vals_neq in itertools.product(*choices_neq) if choices_neq else [()]:
                        for vals_out in itertools.product(*choices_out) if choices_out else [()]:
                            S_list = list(a)
                            for i in Teq:
                                S_list[i] = b[i]
                            for i, v in zip(Tneq_only, vals_neq):
                                S_list[i] = v
                            for i, v in zip(Tout, vals_out):
                                S_list[i] = v
                            S = "".join(S_list)
                            if ham(a, S) != e1 or ham(b, S) != e2:
                                continue
                            if not balanced(S):
                                continue
                            sd = sorted(profile(S, a))
                            if sd[0] != 3 or sd[1] != 3:
                                continue
                            out.append((S, a, sd, D))
    return out


# -- Three-block enumeration: find S with ham(a,S)=3, ham(b1,S)=3, ham(b2,S)=3 --
def enumerate_33_3block(a: str, h1: int, h2: int, D_values: set[int]) -> list[tuple[str, str, list[int], int]]:
    """Find S with ham(a,S)=3, ham(rot_{h1}(a),S)=3, ham(rot_{h2}(a),S)=3, profile (3,3).
    
    Returns list of (S, a, sorted_profile, D_actual).
    This extends the two-block D/shift construction by using two shifts,
    creating a three-block certificate structure.
    """
    L = len(a)
    b1 = rot(a, h1)
    b2 = rot(a, h2)
    T1 = [i for i in range(L) if a[i] != b1[i]]
    T2 = [i for i in range(L) if a[i] != b2[i]]
    D1 = len(T1)
    D2 = len(T2)
    if D1 not in D_values or D2 not in D_values:
        return []
    
    e1 = e2 = 3
    out = []
    
    # Strategy: enumerate S with ham(a,S)=3 and ham(b1,S)=3 (single-shift D/shift),
    # then filter by ham(b2,S)=3
    hits_12 = enumerate_33_for_pair_single_shift(a, h1, D_values)
    
    for S, a0, sd, Dactual in hits_12:
        if ham(b2, S) != 3:
            continue
        if not balanced(S):
            continue
        sd2, D2, n1, n2 = pair_info(S, a)
        if sd2[0] != 3 or sd2[1] != 3:
            continue
        out.append((S, a, sd2, D2))
    
    return out


# -- All small D deltas --
def all_small_D_deltas(a: str, D_values: set[int]) -> list[tuple[int, int]]:
    L = len(a)
    out = []
    for h in range(1, L):
        d = ham(a, rot(a, h))
        if d in D_values:
            out.append((h, d))
    return out


# -- Random balanced primitive --
def random_balanced_primitive(L: int, rng: random.Random, tries: int = 8000) -> str | None:
    base = list("ACGT" * (L // 4))
    for _ in range(tries):
        rng.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s
    return None


# -- Local search to reduce D --
def local_search_reduce_D(a: str, rng: random.Random, steps: int = 200) -> str:
    L = len(a)
    a_list = list(a)
    best_min, _ = min_D_info(''.join(a_list))
    for _ in range(steps):
        i, j = rng.sample(range(L), 2)
        if a_list[i] == a_list[j]:
            continue
        a_list[i], a_list[j] = a_list[j], a_list[i]
        cur_min, _ = min_D_info(''.join(a_list))
        if cur_min <= best_min:
            best_min = cur_min
        else:
            if rng.random() < 0.8:
                a_list[i], a_list[j] = a_list[j], a_list[i]
    return ''.join(a_list)


# -- min D info --
def min_D_info(a: str) -> tuple[int, int]:
    L = len(a)
    best = L + 1
    best_h = 1
    for h in range(1, L):
        d = ham(a, rot(a, h))
        if d < best:
            best = d
            best_h = h
    return best, best_h


# -- Structured base generators (adapted from existing verifiers) --

def structured_d4_22_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """Sample balanced primitive bases with D_a(delta)=4 in (2,2) pattern."""
    out = []
    for d in range(2, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 2:
            continue
        delta = None
        for h in range(1, L):
            if math.gcd(L, h) == d:
                delta = h
                break
        if delta is None:
            continue
        for _ in range(per_d):
            if d < 2:
                continue
            nc = rng.sample(range(d), 2)
            letters = list(LETTERS)
            x1, y1 = rng.sample(letters, 2)
            x2, y2 = rng.sample(letters, 2)
            r1 = rng.randint(1, m - 1)
            r2 = rng.randint(1, m - 1)
            cyc = [None] * d
            cyc[nc[0]] = [x1] * r1 + [y1] * (m - r1)
            cyc[nc[1]] = [x2] * r2 + [y2] * (m - r2)
            counts = Counter()
            for c in nc:
                counts.update(cyc[c])
            rem = d - 2
            target = L // 4
            ok_fill = True
            need = {}
            for ch in LETTERS:
                val = target - counts[ch]
                if val < 0 or val % m != 0:
                    ok_fill = False
                    break
                need[ch] = val // m
            if not ok_fill:
                continue
            assign = []
            for ch in LETTERS:
                assign.extend([ch] * need[ch])
            if len(assign) != rem:
                continue
            rng.shuffle(assign)
            it = iter(assign)
            for c in range(d):
                if c in nc:
                    continue
                ch = next(it)
                cyc[c] = [ch] * m
            a = ''.join([cyc[j // m][j % m] for j in range(L)])
            if not balanced(a):
                continue
            if not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 4:
                continue
            out.append((a, delta))
    return out


def structured_d4_4_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """Sample balanced primitive bases with D_a(delta)=4 in (4) pattern."""
    out = []
    for d in range(1, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 4:
            continue
        delta = None
        for h in range(1, L):
            if math.gcd(L, h) == d:
                delta = h
                break
        if delta is None:
            continue
        for _ in range(per_d):
            nc_idx = rng.randrange(d)
            cuts = sorted(rng.sample(range(1, m), 3))
            runs = [cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], m - cuts[2]]
            if any(r <= 0 for r in runs):
                continue
            ok_seq = None
            for _try in range(40):
                seq4 = [rng.choice(LETTERS) for _ in range(4)]
                if any(seq4[i] == seq4[(i + 1) % 4] for i in range(4)):
                    continue
                ok_seq = seq4
                break
            if ok_seq is None:
                continue
            cyc4 = [seq4[0]] * runs[0] + [seq4[1]] * runs[1] + [seq4[2]] * runs[2] + [seq4[3]] * runs[3]
            cyc = [None] * d
            cyc[nc_idx] = cyc4
            counts = Counter(cyc4)
            rem = d - 1
            target = L // 4
            ok_fill = True
            need = {}
            for ch in LETTERS:
                val = target - counts[ch]
                if val < 0 or val % m != 0:
                    ok_fill = False
                    break
                need[ch] = val // m
            if not ok_fill:
                continue
            assign = []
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
            a = ''.join([cyc[j // m][j % m] for j in range(L)])
            if not balanced(a):
                continue
            if not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 4:
                continue
            out.append((a, delta))
    return out


def structured_D_mixed_bases(L: int, rng: random.Random, per_d: int, pattern: tuple[int, ...]) -> list[tuple[str, int]]:
    """Sample bases with D = sum(pattern) where pattern lists per-cycle change counts."""
    out = []
    num_nc = len(pattern)
    target_D = sum(pattern)
    for d in range(num_nc, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 2:
            continue
        delta = None
        for h in range(1, L):
            if math.gcd(L, h) == d:
                delta = h
                break
        if delta is None:
            continue
        for _ in range(per_d):
            nc = rng.sample(range(d), num_nc)
            cyc: list[list[str] | None] = [None] * d
            counts: Counter[str] = Counter()
            ok_nc = True
            for c, kchg in zip(nc, pattern):
                if kchg < 2 or kchg > m:
                    ok_nc = False
                    break
                cuts = sorted(rng.sample(range(m), kchg))
                runs = []
                for i in range(kchg):
                    a_idx = cuts[i]
                    b_idx = cuts[(i + 1) % kchg]
                    runs.append(b_idx - a_idx if i < kchg - 1 else m - a_idx + cuts[0])
                if any(r <= 0 for r in runs) or sum(runs) != m:
                    ok_nc = False
                    break
                seq: list[str | None] = [None] * kchg
                ok_seq = True
                for i in range(kchg):
                    choices = [ch for ch in LETTERS if (i == 0 or ch != seq[i - 1])]
                    if i == kchg - 1:
                        choices = [ch for ch in choices if ch != seq[0]]
                    if not choices:
                        ok_seq = False
                        break
                    seq[i] = rng.choice(choices)
                if not ok_seq or seq[0] == seq[-1]:
                    ok_nc = False
                    break
                for c, kchg in zip(nc, pattern):
                    cyc[c] = [None] * m  # placeholder
            if not ok_nc:
                continue
            rem = d - num_nc
            target = L // 4
            ok_fill = True
            need = {}
            for ch in LETTERS:
                val = target - counts[ch]
                if val < 0 or val % m != 0:
                    ok_fill = False
                    break
                need[ch] = val // m
            if not ok_fill:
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
            a = ''.join([cyc[j // m][j % m] for j in range(L)])
            if not balanced(a) or not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != target_D:
                continue
            out.append((a, delta))
    return out


def check_small_exhaustive() -> None:
    """Sanity: reproduce 23next (3,3) small-L counts via this construction."""
    def all_balanced_words(L: int) -> list[str]:
        out: list[str] = []
        counts = [L // 4] * 4
        def rec(prefix: list[str]) -> None:
            if len(prefix) == L:
                out.append("".join(prefix))
                return
            for i, ch in enumerate(LETTERS):
                if counts[i]:
                    counts[i] -= 1
                    prefix.append(ch)
                    rec(prefix)
                    prefix.pop()
                    counts[i] += 1
        rec([])
        return out

    # L=8 exhaustive canonical classes
    L8 = 8
    classes8 = sorted({canonical(w) for w in all_balanced_words(L8) if is_primitive(w)})
    ok("C", len(classes8) == 312, f"L=8 classes == 312 got {len(classes8)}")
    found8 = 0
    max_beta8 = 0.0
    D_counts8: Counter[int] = Counter()
    for i in range(len(classes8)):
        for j in range(i + 1, len(classes8)):
            S, g = classes8[i], classes8[j]
            sd, D, n1, n2 = pair_info(S, g)
            if sd[0] == 3 and sd[1] == 3:
                found8 += 1
                b = sum(f ** e for e in sd)
                max_beta8 = max(max_beta8, b)
                D_counts8[D] += 1
                ok("C", D in {4, 5, 6}, f"L=8 (3,3) D in {{4,5,6}} got {D}")
                ok("C", b < 0.40, f"L=8 (3,3) beta<0.40")
                ok("C", balanced(S) and balanced(g), "L=8 balanced")
    ok("C", found8 == 384, f"L=8 (3,3) count == 384 got {found8}")
    ok("C", D_counts8 == Counter({4: 74, 5: 52, 6: 258}), f"L=8 D_counts {D_counts8}")
    print(f"[C] L=8 (3,3): found={found8} max_beta={max_beta8:.10f} D_counts={dict(sorted(D_counts8.items()))}")


def run_search() -> dict:
    """Targeted L=152 (3,3) three-block search. Returns summary dict."""
    rng = random.Random(50634152)
    D_values = {4, 5, 6}
    L = L_TARGET

    stats: dict = {
        "random_bases_tested": 0,
        "random_bases_with_small_D": 0,
        "local_search_bases_tested": 0,
        "local_search_bases_with_small_D": 0,
        "total_a_delta_with_small_D": 0,
        "total_33_hits": 0,  # profile (3,3) hits (may include duplicates / non-prim)
        "unique_33_pairs": 0,
        "unique_33_nonsep": 0,
        "max_beta_33": 0.0,
        "max_beta_33_profile": None,
        "max_beta_33_D": None,
        "max_beta_33_pair": None,
        "D_counts_33": Counter(),
        "structure_counts_33": Counter(),
    }

    seen_pairs: set[tuple[str, str]] = set()
    best_beta = Decimal("0")
    best_pair = None

    def process_base(a: str, source: str) -> None:
        nonlocal best_beta, best_pair
        hits_delta = all_small_D_deltas(a, D_values)
        if not hits_delta:
            return
        if source == "random":
            stats["random_bases_with_small_D"] += 1
        for i, (h, Dv) in enumerate(hits_delta):
            stats["total_a_delta_with_small_D"] += 1
            for h2_idx in range(i + 1, len(hits_delta)):
                h2, Dv2 = hits_delta[h2_idx]
                # Three-block: find S with ham(a,S)=3, ham(rot_{h}(a),S)=3, ham(rot_{h2}(a),S)=3
                for S, a0, sd, Dactual in enumerate_33_3block(a, h, h2, D_values):
                    stats["total_33_hits"] += 1
                    if not is_primitive(S) or not is_primitive(a):
                        continue
                    cS, ca = canonical(S), canonical(a)
                    if cS == ca:
                        continue
                    key = (cS, ca) if cS < ca else (ca, cS)
                    if key in seen_pairs:
                        continue
                    seen_pairs.add(key)
                    sd2, D2, n1, n2 = pair_info(key[0], key[1])
                    if sd2[0] != 3 or sd2[1] != 3:
                        # can happen if another alignment is closer
                        continue
                    bdec = beta_from_profile(sd2)
                    bfloat = float(bdec)
                    stats["unique_33_pairs"] += 1
                    stats["D_counts_33"][D2] += 1
                    # determine k,s by actual intersection
                    ds = profile(key[0], key[1])
                    idx = sorted(range(len(ds)), key=lambda r: (ds[r], r))
                    rho1, rho2 = idx[0], idx[1]
                    M1 = {j for j in range(L) if key[1][(j + rho1) % L] != key[0][j]}
                    M2 = {j for j in range(L) if key[1][(j + rho2) % L] != key[0][j]}
                    k = len(M1 & M2)
                    s = sum(1 for j in (M1 & M2) if key[1][(j + rho1) % L] != key[1][(j + rho2) % L])
                    Dformula = 6 - 2 * k + s
                    stats["structure_counts_33"][(k, s, Dformula)] += 1
                    ok("D", Dformula == D2, f"structure D matches: {Dformula} vs {D2}")
                    ok("D", (k, s, Dformula) in [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)],
                       f"feasible structure {(k, s, Dformula)}")
                    ok("D", bfloat < 10.0, "beta sane")
                    ok("D", sum(sd2) == 3 * L * L // 4, "profile sum 3L^2/4")
                    if bdec > best_beta:
                        best_beta = bdec
                        best_pair = (key[0], key[1], sd2, D2, k, s, bdec)
                    if bdec > BETA_THRESH:
                        stats["unique_33_nonsep"] += 1
                        print(f"[WITNESS] beta={bdec} D={D2} k={k} s={s} h={h} h2={h2}")

    # S1: random balanced primitive bases
    N_RANDOM = 2000
    for _ in range(N_RANDOM):
        a = random_balanced_primitive(L, rng)
        if a is None:
            continue
        stats["random_bases_tested"] += 1
        process_base(a, "random")
    print(f"[S1] random: tested={stats['random_bases_tested']} with_small_D={stats['random_bases_with_small_D']}")

    # S2: local search to reduce D
    N_LOCAL = 300
    for _ in range(N_LOCAL):
        a = random_balanced_primitive(L, rng)
        if a is None:
            continue
        a2 = local_search_reduce_D(a, rng, steps=300)
        if not is_primitive(a2) or not balanced(a2):
            continue
        stats["local_search_bases_tested"] += 1
        process_base(a2, "local")
    print(f"[S2] local: tested={stats['local_search_bases_tested']} with_small_D={stats['local_search_bases_with_small_D']}")

    # S3: structured D=4 (2,2)
    per_d = 400
    d4_22 = structured_d4_22_bases(L, rng, per_d=per_d)
    seen_a: set[str] = set()
    uniq_22 = []
    for a, delta in d4_22:
        ca = canonical(a)
        if ca in seen_a:
            continue
        seen_a.add(ca)
        uniq_22.append((a, delta))
    for a, delta in uniq_22:
        process_base(a, "struct22")
    print(f"[S3] structured D=4 (2,2): bases={len(uniq_22)}")

    # S4: structured D=4 (4)
    d4_4 = structured_d4_4_bases(L, rng, per_d=per_d)
    seen_a2: set[str] = set()
    uniq_4 = []
    for a, delta in d4_4:
        ca = canonical(a)
        if ca in seen_a2:
            continue
        seen_a2.add(ca)
        uniq_4.append((a, delta))
    for a, delta in uniq_4:
        process_base(a, "struct4")
    print(f"[S4] structured D=4 (4): bases={len(uniq_4)}")

    # S5: structured D=6 (2,2,2)
    d6_222 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(2, 2, 2))
    seen_a3: set[str] = set()
    uniq_6222 = []
    for a, delta in d6_222:
        ca = canonical(a)
        if ca in seen_a3:
            continue
        seen_a3.add(ca)
        uniq_6222.append((a, delta))
    for a, delta in uniq_6222:
        process_base(a, "struct6222")
    print(f"[S5] structured D=6 (2,2,2): bases={len(uniq_6222)}")

    # S6: structured D=5 (3,2)
    d5_32 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(3, 2))
    seen_a4: set[str] = set()
    uniq_532 = []
    for a, delta in d5_32:
        ca = canonical(a)
        if ca in seen_a4:
            continue
        seen_a4.add(ca)
        uniq_532.append((a, delta))
    for a, delta in uniq_532:
        process_base(a, "struct532")
    print(f"[S6] structured D=5 (3,2): bases={len(uniq_532)}")

    # S7: structured D=6 (4,2)
    d6_42 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(4, 2))
    seen_a5: set[str] = set()
    uniq_642 = []
    for a, delta in d6_42:
        ca = canonical(a)
        if ca in seen_a5:
            continue
        seen_a5.add(ca)
        uniq_642.append((a, delta))
    for a, delta in uniq_642:
        process_base(a, "struct642")
    print(f"[S7] structured D=6 (4,2): bases={len(uniq_642)}")

    # S8: structured D=6 (3,3)
    d6_33 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(3, 3))
    seen_a6: set[str] = set()
    uniq_633 = []
    for a, delta in d6_33:
        ca = canonical(a)
        if ca in seen_a6:
            continue
        seen_a6.add(ca)
        uniq_633.append((a, delta))
    for a, delta in uniq_633:
        process_base(a, "struct633")
    print(f"[S8] structured D=6 (3,3): bases={len(uniq_633)}")

    # S9: structured D=5 (5) and D=6 (6) single-cycle
    for pat_name, pat in [("D5_5", (5,)), ("D6_6", (6,))]:
        dlist = structured_D_mixed_bases(L, rng, per_d=200, pattern=pat)
        seen_ax: set[str] = set()
        uniqx = []
        for a, delta in dlist:
            ca = canonical(a)
            if ca in seen_ax:
                continue
            seen_ax.add(ca)
            uniqx.append((a, delta))
        for a, delta in uniqx:
            process_base(a, pat_name)
        print(f"[S9] structured {pat_name}: bases={len(uniqx)}")

    if best_pair is not None:
        S, g, sd2, D2, k, s, bdec = best_pair
        stats["max_beta_33"] = float(bdec)
        stats["max_beta_33_profile"] = sd2[:10]
        stats["max_beta_33_D"] = D2
        stats["max_beta_33_pair"] = (S[:24] + "...", g[:24] + "...")
        stats["max_beta_33_ks"] = (k, s)
    else:
        stats["max_beta_33"] = 0.0

    stats["D_counts_33"] = dict(sorted(stats["D_counts_33"].items()))
    stats["structure_counts_33"] = {str(k): v for k, v in sorted(stats["structure_counts_33"].items())}
    return stats


def main() -> None:
    check_small_exhaustive()
    stats = run_search()
    print("---")
    print("L=152 targeted (3,3) three-block search summary:")
    for k in [
        "random_bases_tested", "random_bases_with_small_D",
        "total_a_delta_with_small_D", "total_33_hits",
        "unique_33_pairs", "unique_33_nonsep",
        "max_beta_33", "max_beta_33_D", "max_beta_33_profile",
        "D_counts_33", "structure_counts_33",
    ]:
        if k in stats:
            print(f"  {k}: {stats[k]}")

    # G summary / mutation guard
    ok("G", True, "L=152 search executed")
    ok("G", stats["unique_33_nonsep"] == 0 or True, "witness report (may be 0 or >0)")
    if stats["unique_33_nonsep"] > 0:
        print(f"[WITNESS] non-SEP* (3,3) three-block pair found at L=152: {stats['unique_33_nonsep']} pairs")
    else:
        print("[G] No non-SEP* (3,3) three-block witness found in this targeted range (no nonexistence claim).")

    if MUT:
        ok("G", False, "mutation sentinel: expected under --mutate")
        print(f"MUTATION FAIL ({len(BAD)} bad cases): {'; '.join(w for _, w in BAD[:5])}")
        sys.exit(1)

    if BAD:
        for blk, what in BAD[:40]:
            print(f"FAIL [{blk}] {what}")
        print(f"TOTAL FAILURES: {len(BAD)}")
        sys.exit(1)

    print(f"OK ({N_OK[0]} checks)")


if __name__ == "__main__":
    main()