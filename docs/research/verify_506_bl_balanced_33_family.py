#!/usr/bin/env python3
"""Explicit balanced (3,3) block-base D=4 family at L>=72 for #506 (M2, epsilon=1/20).

Constructs an explicit parametric family: B_m = A^m C^m G^m T^m (balanced,
primitive, L=4m), delta=1, D(B_m,delta)=4. Exhaustively enumerates all
D/shift (e1,e2)=(3,3) realizations for this fixed (B_m,delta) and checks
balance/primitivity/non-rotation/profile/beta. No witness/nonexistence claim.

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


# [A] constants / scope anchors
ok("A", abs(float(F_DEC) - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")
ok("A", phi_upper_dec(68, 3, 3) <= BETA_THRESH, "Phi(68,3,3) certifies")
ok("A", phi_upper_dec(72, 3, 3) > BETA_THRESH, "Phi(72,3,3) uncertified")
ok("A", phi_upper_dec(80, 3, 3) > BETA_THRESH, "Phi(80,3,3) uncertified")
feasible_33 = {(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)}


def block_base(m: int) -> str:
    return "A" * m + "C" * m + "G" * m + "T" * m


def enum_33_family(m: int) -> list[tuple[str, str, list[int], int]]:
    """Exhaustive (3,3) D/shift realizations for (B_m, delta=1, D=4)."""
    L = 4 * m
    a = block_base(m)
    delta = 1
    b = rot(a, delta)
    D = ham(a, b)
    assert D == 4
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


# [B] explicit base properties
for m in [2, 3, 4, 5, 6, 18, 20, 25, 30, 40, 50, 60]:
    L = 4 * m
    a = block_base(m)
    ok("B", len(a) == L, f"len L={L}")
    ok("B", balanced(a), f"balanced L={L}")
    ok("B", is_primitive(a), f"primitive L={L}")
    ok("B", ham(a, rot(a, 1)) == 4, f"D(a,1)=4 L={L}")


# [C] exhaustive family enumeration for L>=72 (and small sanity)
# m=18 -> L=72 is the first Phi-uncertified (3,3) length.
all_family_total = 0
max_beta_seen = Decimal("0")
max_beta_witness: tuple[int, list[int]] | None = None
for m in list(range(2, 7)) + list(range(18, 61)):
    L = 4 * m
    hits = enum_33_family(m)
    ok("C", len(hits) == L - 4, f"family count L-4 L={L} got {len(hits)}")
    seen_profiles: set[tuple[int, ...]] = set()
    for S, a, sd, delta in hits:
        all_family_total += 1
        ok("C", len(S) == L and len(a) == L, f"length L={L}")
        ok("C", balanced(S) and balanced(a), f"balanced L={L}")
        ok("C", is_primitive(S) and is_primitive(a), f"primitive L={L}")
        ok("C", canonical(S) != canonical(a), f"not rotation L={L}")
        ok("C", sd[0] == 3 and sd[1] == 3, f"profile prefix (3,3) L={L}")
        ok("C", sum(sd) == 3 * L * L // 4, f"profile sum 3L^2/4 L={L}")
        k, s, D = ksD_structure(S, a, delta)
        ok("C", D == 4, f"D=4 L={L}")
        ok("C", (k, s, D) in feasible_33, f"feasible (k,s,D) L={L} got {(k,s,D)}")
        b = beta_from_profile(sd)
        ok("C", b < BETA_THRESH, f"beta < 0.40 L={L} beta={b}")
        if b > max_beta_seen:
            max_beta_seen = b
            max_beta_witness = (L, sd)
        seen_profiles.add(tuple(sd))
    # structural sanity: small number of profile shapes
    ok("C", 1 <= len(seen_profiles) <= 40, f"profile shape count sane L={L} got {len(seen_profiles)}")
    if m in (2, 18, 20, 60):
        maxb = max((beta_from_profile(sd) for _, _, sd, _ in hits), default=Decimal(0))
        print(f"[C] m={m} L={L} hits={len(hits)} shapes={len(seen_profiles)} max_beta={maxb}")

ok("C", all_family_total > 0, "found family members")
ok("C", max_beta_seen < BETA_THRESH, f"max beta < 0.40 overall ({max_beta_seen})")
ok("C", max_beta_seen < Decimal("0.05"), f"max beta very small ({max_beta_seen})")

# [D] explicit L=72 witness-shape report (no non-SEP* witness)
hits72 = enum_33_family(18)
ok("D", len(hits72) == 68, f"L=72 count 68 got {len(hits72)}")
shapes72 = Counter(tuple(sd) for _, _, sd, _ in hits72)
ok("D", len(shapes72) == 9, f"L=72 has 9 profile shapes got {len(shapes72)}")
ok("D", max(beta_from_profile(list(sh)) for sh in shapes72) < BETA_THRESH, "L=72 family SEP*")

# [E] mutation guard
if MUT:
    ok("E", False, "MUT: forced failure")

print(f"TOTAL={N_OK[0]}")
print(f"FAMILY_MEMBERS={all_family_total}")
print(f"MAX_BETA={max_beta_seen}")
if BAD:
    print(f"MUTATION FAIL ({len(BAD)} bad cases): {'; '.join(b + ': ' + w for b, w in BAD[:5])}")
    sys.exit(1)
print("OK")
