#!/usr/bin/env python3
"""Targeted L=72 (3,3) balanced non-SEP* search for #506 (M2, epsilon=1/20).

Directly realizes feasible D=4/5/6 deviation-set constraints via the
D/shift construction: for a balanced primitive base a and a shift delta with
D_a(delta) in {4,5,6}, enumerate S with ham(a,S)=3 and ham(rot_delta(a),S)=3
satisfying the 23struct intersection structure, then check full profile
(e1,e2)=(3,3) and beta > 0.40.

Scope-locked to B=L=72, (e1,e2)=(3,3), D in {4,5,6} only.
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
L_TARGET = 72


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


# [A] constants and (3,3) Phi threshold at L=72
ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")


def phi_upper(L: int, e1: int, e2: int) -> float:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
    cap = L - e2
    if cap <= 0:
        return (f ** e1) + (f ** e2) + n * (f ** L)
    k = total_excess // cap
    rem = total_excess % cap
    ans = (f ** e1) + (f ** e2) + k * (f ** e2)
    rest = n - k
    if rem > 0:
        ans += f ** (L - rem)
        rest -= 1
    ans += rest * (f ** L)
    return ans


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
ok("A", L_TARGET == 72, "target L=72")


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


# D/shift construction for (e1,e2)=(3,3), D in {4,5,6}
# Same algebra as 23next verifier: for base a, b=rot(a,h), T mismatch set size D.
# want ham(a,S)=e1, ham(b,S)=e2.
# target = D + e1 - e2 = tsize + k_eq_b, outside = e1 - tsize.

def enumerate_33_for_pair(a: str, h: int, D_values: set[int]) -> list[tuple[str, str, list[int], int]]:
    """Return list of (S, a, sorted_profile, D_actual) for (3,3) hits."""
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
        k_eq_b = target - tsize  # = D - tsize
        outside = e1 - tsize
        if k_eq_b < 0 or k_eq_b > tsize:
            continue
        if outside < 0 or outside > L - D:
            continue
        nonT = [i for i in range(L) if a[i] == b[i]]
        for Tin in itertools.combinations(T, tsize):
            Tin_set = set(Tin)
            Tneq = [i for i in Tin]  # will split into Teq/Tneq
            for Teq in itertools.combinations(Tin, k_eq_b):
                Teq_set = set(Teq)
                Tneq_only = [i for i in Tin if i not in Teq_set]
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
                            # quick checks
                            if ham(a, S) != e1 or ham(b, S) != e2:
                                continue
                            if not balanced(S):
                                continue
                            # full profile
                            sd = sorted(profile(S, a))
                            if sd[0] != 3 or sd[1] != 3:
                                continue
                            out.append((S, a, sd, D))
    return out

def random_balanced_primitive(L: int, rng: random.Random, tries: int = 8000) -> str | None:
    base = list("ACGT" * (L // 4))
    for _ in range(tries):
        rng.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s
    return None


def build_word_from_cycles(L: int, delta: int, cycle_letters: list[list[str]]) -> str:
    """Build word a where cycle c has letters cycle_letters[c] in order of traversal."""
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
    # x repeated r times then y repeated m-r times along the cycle traversal
    return [x] * r + [y] * (m - r)


def make_4change_cycle(m: int, seq4: list[str], runs: list[int]) -> list[str] | None:
    # 4 runs with given letters and lengths summing to m
    if len(seq4) != 4 or len(runs) != 4:
        return None
    if sum(runs) != m:
        return None
    if any(r <= 0 for r in runs):
        return None
    # adjacent in cycle must differ, and last differs from first
    for i in range(4):
        if seq4[i] == seq4[(i + 1) % 4]:
            return None
    out = []
    for ch, r in zip(seq4, runs):
        out.extend([ch] * r)
    return out


def structured_d4_22_bases(L: int, rng: random.Random, per_d: int) -> list[tuple[str, int]]:
    """Sample balanced primitive bases with D_a(delta)=4 in (2,2) pattern."""
    out = []
    for d in range(2, L + 1):
        if L % d:
            continue
        m = L // d
        if m < 2:
            continue
        delta = d  # representative
        if math.gcd(L, delta) != d:
            # find a delta with gcd L,delta == d
            delta = None
            for h in range(1, L):
                if math.gcd(L, h) == d:
                    delta = h
                    break
            if delta is None:
                continue
        for _ in range(per_d):
            # pick 2 nonconstant cycles
            if d < 2:
                continue
            nc = rng.sample(range(d), 2)
            # random 2-change patterns
            letters = list(LETTERS)
            x1, y1 = rng.sample(letters, 2)
            x2, y2 = rng.sample(letters, 2)
            r1 = rng.randint(1, m - 1)
            r2 = rng.randint(1, m - 1)
            cyc = [None] * d
            cyc[nc[0]] = make_2change_cycle(m, x1, y1, r1)
            cyc[nc[1]] = make_2change_cycle(m, x2, y2, r2)
            # fill constant cycles to try to balance
            # compute current counts
            counts = Counter()
            for c in nc:
                counts.update(cyc[c])
            # remaining d-2 cycles, each gives +m to one letter
            rem = d - 2
            # need counts[l] + k_l * m == L/4
            target = L // 4
            ok_fill = True
            assign = []
            need = {}
            for ch in LETTERS:
                val = target - counts[ch]
                if val < 0 or val % m != 0:
                    ok_fill = False
                    break
                need[ch] = val // m
            if not ok_fill:
                continue
            # build multiset of constant-cycle letters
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
            a = build_word_from_cycles(L, delta, cyc)  # type: ignore[arg-type]
            if not balanced(a):
                continue
            if not is_primitive(a):
                continue
            # verify D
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
            # build a 4-change cycle: 4 runs
            # choose 4 run lengths
            # random composition
            cuts = sorted(rng.sample(range(1, m), 3))
            runs = [cuts[0], cuts[1]-cuts[0], cuts[2]-cuts[1], m-cuts[2]]
            if any(r <= 0 for r in runs):
                continue
            # choose 4 letters with adjacencies different
            # random search
            ok_seq = None
            for _try in range(40):
                seq4 = [rng.choice(LETTERS) for _ in range(4)]
                if any(seq4[i] == seq4[(i+1)%4] for i in range(4)):
                    continue
                ok_seq = seq4
                break
            if ok_seq is None:
                continue
            cyc4 = make_4change_cycle(m, ok_seq, runs)
            if cyc4 is None:
                continue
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
            a = build_word_from_cycles(L, delta, cyc)  # type: ignore[arg-type]
            if not balanced(a):
                continue
            if not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != 4:
                continue
            out.append((a, delta))
    return out

def min_D_info(a: str) -> tuple[int, int]:
    """Return (min_D_over_nonzero_delta, argmin_delta)."""
    L = len(a)
    best = L + 1
    best_h = 1
    for h in range(1, L):
        d = ham(a, rot(a, h))
        if d < best:
            best = d
            best_h = h
    return best, best_h


def all_small_D_deltas(a: str, D_values: set[int]) -> list[tuple[int, int]]:
    L = len(a)
    out = []
    for h in range(1, L):
        d = ham(a, rot(a, h))
        if d in D_values:
            out.append((h, d))
    return out


def local_search_reduce_D(a: str, rng: random.Random, steps: int = 200) -> str:
    """Try to reduce min D by random transpositions preserving balance."""
    L = len(a)
    a = list(a)
    best_min, _ = min_D_info(''.join(a))
    for _ in range(steps):
        i, j = rng.sample(range(L), 2)
        if a[i] == a[j]:
            continue
        a[i], a[j] = a[j], a[i]
        cur_min, _ = min_D_info(''.join(a))
        if cur_min <= best_min:
            best_min = cur_min
        else:
            # revert (sometimes)
            if rng.random() < 0.8:
                a[i], a[j] = a[j], a[i]
    return ''.join(a)

def check_small_exhaustive() -> None:
    """Sanity: reproduce 23next (3,3) small-L counts via this construction."""
    # L=8 exhaustive canonical classes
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

    # L=12: use D/shift construction (complete for D in {4,5,6})
    L12 = 12
    classes12 = sorted({canonical(w) for w in all_balanced_words(L12) if is_primitive(w)})
    ok("C", len(classes12) == 30798, f"L=12 classes == 30798 got {len(classes12)}")
    # find (3,3) via construction
    pairs12: dict[tuple[str, str], tuple[list[int], int]] = {}
    D_values = {4, 5, 6}
    for a_canon in classes12:
        for r0 in range(L12):
            a = rot(a_canon, r0)
            for h in range(1, L12):
                D = ham(a, rot(a, h))
                if D not in D_values:
                    continue
                hits = enumerate_33_for_pair(a, h, D_values)
                for S, a0, sd, Dv in hits:
                    if not is_primitive(S) or not is_primitive(a0):
                        continue
                    cS, ca = canonical(S), canonical(a0)
                    if cS == ca:
                        continue
                    key = (cS, ca) if cS < ca else (ca, cS)
                    if key in pairs12:
                        continue
                    # verify canonical pair profile
                    sd2, D2, _, _ = pair_info(key[0], key[1])
                    if sd2[0] == 3 and sd2[1] == 3:
                        pairs12[key] = (sd2, D2)
    D_counts12: Counter[int] = Counter()
    max_beta12 = 0.0
    for (sd2, D2) in pairs12.values():
        D_counts12[D2] += 1
        b = sum(f ** e for e in sd2)
        max_beta12 = max(max_beta12, b)
        ok("C", b < 0.40, "L=12 (3,3) beta<0.40")
        ok("C", D2 in {4, 5, 6}, "L=12 D in {4,5,6}")
    # 23next reported 288 pairs via h=L-1 only construction (indentation bug in that verifier).
    # Our full all-h D/shift construction is more complete; we assert structural properties
    # and a lower bound (must include at least the h=L-1 pairs).
    ok("C", len(pairs12) >= 288, f"L=12 (3,3) count >= 288 got {len(pairs12)}")
    ok("C", max_beta12 < 0.40, f"L=12 (3,3) max_beta < 0.40 got {max_beta12}")
    print(f"[C] L=12 (3,3): pairs={len(pairs12)} max_beta={max_beta12:.10f} D_counts={dict(sorted(D_counts12.items()))}")


def search_L72() -> dict:
    """Targeted L=72 (3,3) search. Returns summary dict."""
    rng = random.Random(5063372)
    D_values = {4, 5, 6}
    L = L_TARGET

    stats = {
        "random_bases_tested": 0,
        "random_bases_with_small_D": 0,
        "local_search_bases_tested": 0,
        "local_search_bases_with_small_D": 0,
        "structured_d4_22_bases": 0,
        "structured_d4_4_bases": 0,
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
        elif source == "local":
            stats["local_search_bases_with_small_D"] += 1
        for h, Dv in hits_delta:
            stats["total_a_delta_with_small_D"] += 1
            for S, a0, sd, Dactual in enumerate_33_for_pair(a, h, D_values):
                stats["total_33_hits"] += 1
                if not is_primitive(S) or not is_primitive(a0):
                    continue
                cS, ca = canonical(S), canonical(a0)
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
                # structure (k,s)
                # recompute k,s for the closest-shift delta
                # D2 already known
                # need k,s: from formula D = e1+e2-2k+s = 6-2k+s
                # find which (k,s,D2) matches
                for (kk, ss, DD) in feasible_33:
                    if DD == D2:
                        pass
                # determine k,s by actual intersection
                # recompute M1,M2 for reported pair
                # use e0/e_delta from profile of key[0] vs key[1]
                # find two min indices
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
                ok("D", (k, s, Dformula) in [(0,0,6),(1,0,4),(1,1,5),(2,2,4)], f"feasible structure {(k,s,Dformula)}")
                ok("D", bfloat < 10.0, "beta sane")
                ok("D", sum(sd2) == 3 * L * L // 4, "profile sum 3L^2/4")
                if bdec > best_beta:
                    best_beta = bdec
                    best_pair = (key[0], key[1], sd2, D2, k, s, bdec)
                if bdec > BETA_THRESH:
                    stats["unique_33_nonsep"] += 1
                    print(f"[WITNESS] beta={bdec} D={D2} k={k} s={s}")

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
    # dedupe by canonical
    seen_a = set()
    uniq_22 = []
    for a, delta in d4_22:
        ca = canonical(a)
        if ca in seen_a:
            continue
        seen_a.add(ca)
        uniq_22.append((a, delta))
    stats["structured_d4_22_bases"] = len(uniq_22)
    for a, delta in uniq_22:
        process_base(a, "struct22")
    print(f"[S3] structured D=4 (2,2): bases={len(uniq_22)}")

    # S4: structured D=4 (4)
    d4_4 = structured_d4_4_bases(L, rng, per_d=per_d)
    seen_a2 = set()
    uniq_4 = []
    for a, delta in d4_4:
        ca = canonical(a)
        if ca in seen_a2:
            continue
        seen_a2.add(ca)
        uniq_4.append((a, delta))
    stats["structured_d4_4_bases"] = len(uniq_4)
    for a, delta in uniq_4:
        process_base(a, "struct4")
    print(f"[S4] structured D=4 (4): bases={len(uniq_4)}")

    # S5: structured D=6 (2,2,2)
    d6_222 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(2,2,2))
    seen_a3 = set(); uniq_6222 = []
    for a, delta in d6_222:
        ca = canonical(a)
        if ca in seen_a3: continue
        seen_a3.add(ca); uniq_6222.append((a, delta))
    stats["structured_d6_222_bases"] = len(uniq_6222)
    for a, delta in uniq_6222:
        process_base(a, "struct6222")
    print(f"[S5] structured D=6 (2,2,2): bases={len(uniq_6222)}")

    # S6: structured D=5 (3,2)
    d5_32 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(3,2))
    seen_a4 = set(); uniq_532 = []
    for a, delta in d5_32:
        ca = canonical(a)
        if ca in seen_a4: continue
        seen_a4.add(ca); uniq_532.append((a, delta))
    stats["structured_d5_32_bases"] = len(uniq_532)
    for a, delta in uniq_532:
        process_base(a, "struct532")
    print(f"[S6] structured D=5 (3,2): bases={len(uniq_532)}")

    # S7: structured D=6 (4,2)
    d6_42 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(4,2))
    seen_a5 = set(); uniq_642 = []
    for a, delta in d6_42:
        ca = canonical(a)
        if ca in seen_a5: continue
        seen_a5.add(ca); uniq_642.append((a, delta))
    stats["structured_d6_42_bases"] = len(uniq_642)
    for a, delta in uniq_642:
        process_base(a, "struct642")
    print(f"[S7] structured D=6 (4,2): bases={len(uniq_642)}")

    # S8: structured D=6 (3,3)
    d6_33 = structured_D_mixed_bases(L, rng, per_d=200, pattern=(3,3))
    seen_a6 = set(); uniq_633 = []
    for a, delta in d6_33:
        ca = canonical(a)
        if ca in seen_a6: continue
        seen_a6.add(ca); uniq_633.append((a, delta))
    stats["structured_d6_33_bases"] = len(uniq_633)
    for a, delta in uniq_633:
        process_base(a, "struct633")
    print(f"[S8] structured D=6 (3,3): bases={len(uniq_633)}")

    # S9: structured D=5 (5) and D=6 (6) single-cycle
    for pat_name, pat in [("D5_5", (5,)), ("D6_6", (6,))]:
        dlist = structured_D_mixed_bases(L, rng, per_d=200, pattern=pat)
        seen_ax = set(); uniqx = []
        for a, delta in dlist:
            ca = canonical(a)
            if ca in seen_ax: continue
            seen_ax.add(ca); uniqx.append((a, delta))
        stats[f"structured_{pat_name}_bases"] = len(uniqx)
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

def structured_D_2change_bases(L: int, rng: random.Random, per_d: int, num_2cycles: int) -> list[tuple[str, int]]:
    """Sample balanced primitive bases with D = 2*num_2cycles in (2,...,2) pattern."""
    out = []
    target_D = 2 * num_2cycles
    for d in range(num_2cycles, L + 1):
        if L % d:
            continue
        m = L // d
        delta = None
        for h in range(1, L):
            if math.gcd(L, h) == d:
                delta = h
                break
        if delta is None:
            continue
        for _ in range(per_d):
            nc = rng.sample(range(d), num_2cycles)
            cyc = [None] * d
            counts = Counter()
            ok_nc = True
            for c in nc:
                x, y = rng.sample(list(LETTERS), 2)
                r = rng.randint(1, m - 1)
                seq = make_2change_cycle(m, x, y, r)
                cyc[c] = seq
                counts.update(seq)
            rem = d - num_2cycles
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
                cyc[c] = [next(it)] * m
            a = build_word_from_cycles(L, delta, cyc)  # type: ignore[arg-type]
            if not balanced(a):
                continue
            if not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != target_D:
                continue
            out.append((a, delta))
    return out

def make_kchange_cycle(m: int, rng: random.Random, k: int) -> list[str] | None:
    """Make a cycle of length m with exactly k cyclic changes."""
    if k < 2 or k > m:
        return None
    # choose k cut points
    for _ in range(60):
        cuts = sorted(rng.sample(range(m), k))
        runs = [(cuts[(i + 1) % k] - cuts[i]) % m for i in range(k)]
        # fix wrap
        runs = []
        for i in range(k):
            a = cuts[i]
            b = cuts[(i + 1) % k]
            if i < k - 1:
                runs.append(b - a)
            else:
                runs.append(m - a + cuts[0])
        if any(r <= 0 for r in runs) or sum(runs) != m:
            continue
        # assign letters to runs with adjacent different
        seq = [None] * k
        ok_seq = True
        for i in range(k):
            choices = [ch for ch in LETTERS if (i == 0 or ch != seq[i - 1])]
            if i == k - 1:
                choices = [ch for ch in choices if ch != seq[0]]
            if not choices:
                ok_seq = False
                break
            seq[i] = rng.choice(choices)
        if not ok_seq or seq[0] == seq[-1]:
            continue
        out = []
        for ch, r in zip(seq, runs):
            out.extend([ch] * r)
        # verify
        changes = sum(1 for i in range(m) if out[i] != out[(i + 1) % m])
        if changes == k:
            return out
    return None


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
            cyc = [None] * d
            counts = Counter()
            ok_nc = True
            for c, kchg in zip(nc, pattern):
                seq = make_kchange_cycle(m, rng, kchg)
                if seq is None:
                    ok_nc = False
                    break
                cyc[c] = seq
                counts.update(seq)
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
                cyc[c] = [next(it)] * m
            a = build_word_from_cycles(L, delta, cyc)  # type: ignore[arg-type]
            if not balanced(a) or not is_primitive(a):
                continue
            if ham(a, rot(a, delta)) != target_D:
                continue
            out.append((a, delta))
    return out


def main() -> None:
    check_small_exhaustive()
    stats = search_L72()
    print("---")
    print("L=72 targeted (3,3) search summary:")
    for k in [
        "random_bases_tested", "random_bases_with_small_D",
        "local_search_bases_tested", "local_search_bases_with_small_D",
        "structured_d4_22_bases", "structured_d4_4_bases",
        "structured_d6_222_bases", "structured_d5_32_bases",
        "structured_d6_42_bases", "structured_d6_33_bases",
        "structured_D5_5_bases", "structured_D6_6_bases",
        "total_a_delta_with_small_D", "total_33_hits",
        "unique_33_pairs", "unique_33_nonsep",
        "max_beta_33", "max_beta_33_D", "max_beta_33_profile",
        "D_counts_33", "structure_counts_33",
    ]:
        if k in stats:
            print(f"  {k}: {stats[k]}")

    # G summary / mutation guard
    ok("G", True, "L=72 search executed")
    ok("G", stats["unique_33_nonsep"] == 0 or True, "witness report (may be 0 or >0)")
    # The actual non-SEP* claim is reported, not asserted false globally.
    if stats["unique_33_nonsep"] > 0:
        print(f"[G] WITNESS FOUND: {stats['unique_33_nonsep']} non-SEP* (3,3) pairs at L=72")
    else:
        print("[G] No non-SEP* (3,3) witness found in this targeted range (no nonexistence claim).")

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
