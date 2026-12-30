#!/usr/bin/env python3
"""Second explicit balanced (3,3) families at L>=72 for #506 (M2, epsilon=1/20).

Two explicit parametric bases, both different from B_m = A^m C^m G^m T^m
with delta=1 (the family-1 note):

  W_m = (AG)^m (CT)^m,  L=4m, delta=2, D(W_m,2)=4, D-cycle decomposition (2,2)
        (two disjoint 2-change residue cycles; delta=2).
  V_m = A^m C^{m-1} T G^m T^{m-1} C, L=4m, delta=1, D(V_m,1)=6 (block-variant).

Exhaustively enumerates all D/shift (e1,e2)=(3,3) realizations for each
fixed (base,delta) and checks balance/primitivity/non-rotation/profile/beta.
No witness/nonexistence claim.

Scope-locked to B=L, epsilon=1/20, balanced equal-composition primitive
singleton own-length L-spectrum fibre truths. Stdlib only, deterministic.
Run with ``python3 -I``.
  --mutate : inject a bad case and exit non-zero.
"""
from __future__ import annotations

import itertools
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
BETA_THRESH = Decimal("0.40")
LNINVF = float(-F_DEC.ln())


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
    return sorted(ham(rot(g, r), S) for r in range(L))


def beta_from_profile(sd: list[int]) -> Decimal:
    return sum(F_DEC ** e for e in sd)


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


def ksD_structure(S: str, a: str, delta: int) -> tuple[int, int, int]:
    """Return (k,s,D) for closest-alignments represented by (a, rot_delta a)."""
    b = rot(a, delta)
    M1 = {i for i in range(len(a)) if a[i] != S[i]}
    M2 = {i for i in range(len(a)) if b[i] != S[i]}
    k = len(M1 & M2)
    s = sum(1 for i in (M1 & M2) if a[i] != b[i])
    D = ham(a, b)
    return k, s, D


def cycle_decomposition(w: str, h: int) -> list[int]:
    """Positive cyclic-change counts per residue cycle of shift h."""
    L = len(w)
    d = __import__("math").gcd(L, h)
    m = L // d
    counts = []
    for r in range(d):
        changes = 0
        for j in range(m):
            i = (r + j * h) % L
            i2 = (r + (j + 1) * h) % L
            if w[i] != w[i2]:
                changes += 1
        if changes:
            counts.append(changes)
    return sorted(counts, reverse=True)


# [A] constants / scope anchors
ok("A", abs(float(F_DEC) - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")
ok("A", phi_upper_dec(68, 3, 3) <= BETA_THRESH, "Phi(68,3,3) certifies")
ok("A", phi_upper_dec(72, 3, 3) > BETA_THRESH, "Phi(72,3,3) uncertified")
ok("A", phi_upper_dec(80, 3, 3) > BETA_THRESH, "Phi(80,3,3) uncertified")
feasible_33 = {(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)}
ok("A", len(feasible_33) == 4, "four feasible (3,3) structures")


def W_base(m: int) -> str:
    return ("AG" * m) + ("CT" * m)


def V_base(m: int) -> str:
    # A^m C^{m-1} T G^m T^{m-1} C, length 4m
    return "A" * m + "C" * (m - 1) + "T" + "G" * m + "T" * (m - 1) + "C"


def enum_33(a: str, delta: int) -> list[tuple[str, str, list[int], int]]:
    """Exhaustive (3,3) D/shift realizations for fixed (a, delta)."""
    L = len(a)
    b = rot(a, delta)
    D = ham(a, b)
    T = [i for i in range(L) if a[i] != b[i]]
    nonT = [i for i in range(L) if a[i] == b[i]]
    e1 = e2 = 3
    target = D + e1 - e2  # = D
    out: list[tuple[str, str, list[int], int]] = []
    for tsize in range(0, min(e1, D) + 1):
        k_eq_b = target - tsize
        outside = e1 - tsize
        if k_eq_b < 0 or k_eq_b > tsize:
            continue
        if outside < 0 or outside > len(nonT):
            continue
        for Tin in itertools.combinations(T, tsize):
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
                            if ham(a, S) != e1 or ham(b, S) != e2:
                                continue
                            if not balanced(S):
                                continue
                            sd = profile(S, a)
                            if sd[0] != 3 or sd[1] != 3:
                                continue
                            out.append((S, a, sd, delta))
    return out


# [B] W_m base properties: D=4, delta=2, (2,2)-cycle decomposition
for m in [2, 3, 4, 5, 6, 18, 20, 25, 30, 40, 50, 60]:
    L = 4 * m
    a = W_base(m)
    ok("B", len(a) == L, f"W len L={L}")
    ok("B", balanced(a), f"W balanced L={L}")
    ok("B", is_primitive(a), f"W primitive L={L}")
    ok("B", ham(a, rot(a, 2)) == 4, f"W D(a,2)=4 L={L}")
    ok("B", ham(a, rot(a, 1)) == L, f"W D(a,1)=L L={L} (different from B_m)")
    cd = cycle_decomposition(a, 2)
    ok("B", cd == [2, 2], f"W (2,2)-cycle decomposition L={L} got {cd}")
    # confirm it's not B_m
    ok("B", a != "A" * m + "C" * m + "G" * m + "T" * m, f"W differs from B_m L={L}")

# [C] V_m base properties: D=6, delta=1, block-variant
for m in [2, 3, 4, 5, 6, 18, 20, 25, 30, 40, 50, 60]:
    L = 4 * m
    a = V_base(m)
    ok("C", len(a) == L, f"V len L={L}")
    ok("C", balanced(a), f"V balanced L={L}")
    ok("C", is_primitive(a), f"V primitive L={L}")
    ok("C", ham(a, rot(a, 1)) == 6, f"V D(a,1)=6 L={L}")
    ok("C", a != "A" * m + "C" * m + "G" * m + "T" * m, f"V differs from B_m L={L}")


# [D] Exhaustive (3,3) realization for W_m, delta=2 (D=4, (2,2)-cycle)
all_W_total = 0
max_beta_W = Decimal("0")
max_beta_W_witness: tuple[int, list[int]] | None = None
W_structure_counts: Counter[tuple[int, int, int]] = Counter()
for m in list(range(2, 7)) + list(range(18, 61)):
    L = 4 * m
    a = W_base(m)
    hits = enum_33(a, 2)
    all_W_total += len(hits)
    seen_profiles: set[tuple[int, ...]] = set()
    for S, a0, sd, delta in hits:
        ok("D", len(S) == L and len(a0) == L, f"W length L={L}")
        ok("D", balanced(S) and balanced(a0), f"W balanced L={L}")
        ok("D", is_primitive(S) and is_primitive(a0), f"W primitive L={L}")
        ok("D", canonical(S) != canonical(a0), f"W not rotation L={L}")
        ok("D", sd[0] == 3 and sd[1] == 3, f"W profile prefix (3,3) L={L}")
        ok("D", sum(sd) == 3 * L * L // 4, f"W profile sum 3L^2/4 L={L}")
        k, s, D = ksD_structure(S, a0, delta)
        ok("D", D == 4, f"W D=4 L={L}")
        ok("D", (k, s, D) in feasible_33, f"W feasible (k,s,D) L={L} got {(k,s,D)}")
        W_structure_counts[(k, s, D)] += 1
        b = beta_from_profile(sd)
        ok("D", b < BETA_THRESH, f"W beta < 0.40 L={L} beta={b}")
        if b > max_beta_W:
            max_beta_W = b
            max_beta_W_witness = (L, sd)
        seen_profiles.add(tuple(sd))
    ok("D", len(hits) >= 0, f"W count non-negative L={L}")  # count is reported, not assumed
    ok("D", len(seen_profiles) <= 200, f"W profile shape count sane L={L} got {len(seen_profiles)}")
    if m in (2, 18, 20, 40, 60):
        maxb = max((beta_from_profile(sd) for _, _, sd, _ in hits), default=Decimal(0))
        print(f"[D] W_m m={m} L={L} hits={len(hits)} shapes={len(seen_profiles)} max_beta={maxb} structs={dict(Counter(ksD_structure(S,a0,d) for S,a0,_,d in hits))}")

ok("D", all_W_total > 0, "W family has members")
ok("D", max_beta_W < BETA_THRESH, f"W max beta < 0.40 overall ({max_beta_W})")
ok("D", max_beta_W < Decimal("0.05"), f"W max beta very small ({max_beta_W})")


# [D2] W_m (1,0,4) branch balance obstruction (m-independent finite proof)
# For D=4, (1,0,4): tsize=2,k_eq_b=2,outside=1. Teq is 2 of 4 T positions;
# compensation requires e_x - e_{a[i0]} = -delta_comp(Teq) for some outside i0, letter x.
# But -delta_comp(Teq) is in {(0,0,0,0),(1,-1,1,-1),(-1,1,-1,1),(1,-1,-1,1),(-1,1,1,-1)}
# and none of the nonzero ones is a single-letter difference e_x-e_y.
W_T_pattern = [("A","C"),("G","T"),("C","A"),("T","G")]  # (a[i],b[i]) for T positions
single_diffs = set()
for x in LETTERS:
    for y in LETTERS:
        if x == y: continue
        v = tuple((1 if x==z else 0) - (1 if y==z else 0) for z in LETTERS)
        single_diffs.add(v)
for Teq in itertools.combinations(range(4), 2):
    delta_comp = {z:0 for z in LETTERS}
    for i in Teq:
        a_ch,b_ch = W_T_pattern[i]
        delta_comp[b_ch] += 1
        delta_comp[a_ch] -= 1
    need = tuple(-delta_comp[z] for z in LETTERS)
    ok("D2", need == (0,0,0,0) or need not in single_diffs,
       f"W (1,0,4) Teq={Teq} compensation not a single-letter diff: {need}")
# also (2,2,4) branch: tsize=3,k_eq_b=1,outside=0, so compensation is purely local.
# Count balanced (2,2,4) candidates (m-independent): should be 8.
bal_224 = 0
for Tin in itertools.combinations(range(4), 3):
    for Teq in itertools.combinations(Tin, 1):
        Teq_set = set(Teq)
        Tneq_only = [i for i in Tin if i not in Teq_set]
        choices_neq = [[x for x in LETTERS if x != W_T_pattern[i][0] and x != W_T_pattern[i][1]] for i in Tneq_only]
        for vals_neq in itertools.product(*choices_neq):
            delta_comp = {z:0 for z in LETTERS}
            for i in Teq:
                a_ch,b_ch = W_T_pattern[i]
                delta_comp[b_ch] += 1; delta_comp[a_ch] -= 1
            for i,v in zip(Tneq_only, vals_neq):
                a_ch = W_T_pattern[i][0]
                delta_comp[v] += 1; delta_comp[a_ch] -= 1
            if all(delta_comp[z]==0 for z in LETTERS):
                bal_224 += 1
ok("D2", bal_224 == 8, f"W (2,2,4) local balanced count = 8 (m-independent), got {bal_224}")
# Therefore total W_m balanced (3,3) count is exactly 8 for all m>=2.
ok("D2", all_W_total == 8 * len(list(list(range(2, 7)) + list(range(18, 61)))), "W total = 8 per checked m")

# [E] Exhaustive (3,3) realization for V_m, delta=1 (D=6, block-variant)
all_V_total = 0
max_beta_V = Decimal("0")
max_beta_V_witness: tuple[int, list[int]] | None = None
V_structure_counts: Counter[tuple[int, int, int]] = Counter()
for m in list(range(2, 7)) + list(range(18, 61)):
    L = 4 * m
    a = V_base(m)
    hits = enum_33(a, 1)
    all_V_total += len(hits)
    seen_profiles: set[tuple[int, ...]] = set()
    for S, a0, sd, delta in hits:
        ok("E", len(S) == L and len(a0) == L, f"V length L={L}")
        ok("E", balanced(S) and balanced(a0), f"V balanced L={L}")
        ok("E", is_primitive(S) and is_primitive(a0), f"V primitive L={L}")
        ok("E", canonical(S) != canonical(a0), f"V not rotation L={L}")
        ok("E", sd[0] == 3 and sd[1] == 3, f"V profile prefix (3,3) L={L}")
        ok("E", sum(sd) == 3 * L * L // 4, f"V profile sum 3L^2/4 L={L}")
        k, s, D = ksD_structure(S, a0, delta)
        ok("E", D == 6, f"V D=6 L={L}")
        ok("E", (k, s, D) in feasible_33, f"V feasible (k,s,D) L={L} got {(k,s,D)}")
        V_structure_counts[(k, s, D)] += 1
        b = beta_from_profile(sd)
        ok("E", b < BETA_THRESH, f"V beta < 0.40 L={L} beta={b}")
        if b > max_beta_V:
            max_beta_V = b
            max_beta_V_witness = (L, sd)
        seen_profiles.add(tuple(sd))
    ok("E", len(seen_profiles) <= 200, f"V profile shape count sane L={L} got {len(seen_profiles)}")
    if m in (2, 18, 20, 40, 60):
        maxb = max((beta_from_profile(sd) for _, _, sd, _ in hits), default=Decimal(0))
        print(f"[E] V_m m={m} L={L} hits={len(hits)} shapes={len(seen_profiles)} max_beta={maxb} structs={dict(Counter(ksD_structure(S,a0,d) for S,a0,_,d in hits))}")

# V_m: for D=6,delta=1 the (3,3) D/shift realizer is forced to tsize=3,k_eq_b=3,outside=0
# (20 candidates). The 6 T-position (a[i],b[i]) pattern is m-independent:
# (A,C),(C,T),(T,G),(G,T),(T,C),(C,A). Therefore balance is m-independent.
# Check all 20 explicitly (finite, m-independent proof for this family).
T_pattern = [("A","C"),("C","T"),("T","G"),("G","T"),("T","C"),("C","A")]
bal_count_pattern = 0
for Teq in itertools.combinations(range(6), 3):
    delta_comp = Counter()
    for i in Teq:
        a_ch,b_ch = T_pattern[i]
        delta_comp[b_ch] += 1
        delta_comp[a_ch] -= 1
    if all(delta_comp[x] == 0 for x in LETTERS):
        bal_count_pattern += 1
ok("E", bal_count_pattern == 0, "V_m: all 20 D=6 (3,3) candidates are composition-unbalanced (m-independent)")
ok("E", all_V_total == 0, f"V family has no balanced (3,3) realizations in checked range (got {all_V_total})")
# the 20 candidates still satisfy profile/structure constraints (useful obstruction evidence)
# confirm for representative m
for m in [2, 18, 60]:
    a = V_base(m); b = rot(a,1); Tpos = [i for i in range(len(a)) if a[i]!=b[i]]
    for Teq in itertools.combinations(Tpos,3):
        S_list=list(a)
        for i in Teq: S_list[i]=b[i]
        S=''.join(S_list)
        sd = profile(S,a)
        ok("E", sd[0]==3 and sd[1]==3, f"V unbalanced candidate still has (3,3) prefix m={m}")
        ok("E", sum(sd)==3*len(a)*len(a)//4, f"V unbalanced candidate profile sum m={m}")
        k,s,D = ksD_structure(S,a,1)
        ok("E", (k,s,D)==(0,0,6), f"V structure (0,0,6) m={m}")
        ok("E", not balanced(S), f"V candidate unbalanced m={m}")
        break  # one representative per m is enough for this sanity
ok("E", max_beta_V == Decimal("0"), f"V max beta over empty balanced set stays 0 ({max_beta_V})")


# [F] explicit L=72 shape report
hits72_W = enum_33(W_base(18), 2)
hits72_V = enum_33(V_base(18), 1)
ok("F", len(hits72_W) > 0, "W L=72 has members")
ok("F", len(hits72_V) == 0, "V L=72 has no balanced (3,3) realizations (balance-obstructed)")
ok("F", max(beta_from_profile(sd) for _, _, sd, _ in hits72_W) < BETA_THRESH, "W L=72 SEP*")
shapes72_W = Counter(tuple(sd) for _, _, sd, _ in hits72_W)
ok("F", len(shapes72_W) >= 1, f"W L=72 shapes {len(shapes72_W)}")
print(f"[F] L=72 W hits={len(hits72_W)} shapes={len(shapes72_W)} max_beta={max(beta_from_profile(sd) for _,_,sd,_ in hits72_W)}")
print(f"[F] L=72 V hits={len(hits72_V)} (balance-obstructed D=6 (0,0,6) realizer, 20 candidates all unbalanced)")

# [G] mutation guard
if MUT:
    ok("G", False, "MUT: forced failure")

print(f"TOTAL={N_OK[0]}")
print(f"W_FAMILY_MEMBERS={all_W_total} W_MAX_BETA={max_beta_W}")
print(f"V_FAMILY_MEMBERS={all_V_total} V_MAX_BETA={max_beta_V}")
print(f"W_STRUCTURES={dict(W_structure_counts)}")
print(f"V_STRUCTURES={dict(V_structure_counts)}")
if BAD:
    print(f"MUTATION FAIL ({len(BAD)} bad cases): {'; '.join(b + ': ' + w for b, w in BAD[:5])}")
    sys.exit(1)
print("OK")
