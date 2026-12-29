#!/usr/bin/env python3
"""Finite checks for bl-balanced-d2next-506.md (#506, M2).

Standard library only, deterministic, run with ``python3 -I``.

Checks:
  [A] constants and high-precision f-algebra;
  [B] the balanced-word floor D_w(h) not in {1,2,3} on exhaustive small
      balanced words (primitive balanced words have D_w(h) >= 4);
  [C] exhaustive L=8 balanced primitive (e1,e2)=(2,2) canonical pairs:
      D=4, exactly two alignments at distance 2, beta < 0.40;
  [D] exhaustive L=12 balanced primitive (e1,e2)=(2,2) canonical pairs
      (via the D=4/shift construction): 540 pairs, all D=4, n2=2, SEP*;
  [E] the explicit family S_m = "CGTA" + ("TGCA")^(m-1),
      g_m = swap positions 0 and 4 of S_m: balanced, primitive,
      non-rotation, rho=4k term pattern giving lower bound
      beta >= 2 f^2 + (m-2) f^4; m=38 is SEP*, m=39 (L=156) is
      non-SEP* (beta > 0.40), with an exact profile pin;
  [F] mutation: --mutate changes the expected D to 3 and exits non-zero.
"""
from __future__ import annotations

import itertools
import math
import sys
from collections import Counter
from decimal import Decimal, getcontext

MUT = "--mutate" in sys.argv
EXPECTED_D = 3 if MUT else 4

N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LETTERS = "ACGT"


def rot(s: str, r: int) -> str:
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
    c = Counter(s)
    return all(c[a] == L // 4 for a in LETTERS)


def canonical(s: str) -> str:
    return min(rot(s, r) for r in range(len(s)))


def profile(S: str, g: str) -> list[int]:
    L = len(S)
    return [ham(rot(g, r), S) for r in range(L)]


def pair_D(S: str, g: str) -> tuple[list[int], int, int]:
    """Return (sorted profile, D for the closest-rotation shift, n2)."""
    ds = profile(S, g)
    sd = sorted(ds)
    idx = sorted(range(len(ds)), key=lambda r: ds[r])
    delta = (idx[1] - idx[0]) % len(ds)
    D = ham(g, rot(g, delta)) if delta else 0
    n2 = sum(1 for e in ds if e == 2)
    return sd, D, n2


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


getcontext().prec = 70
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
f = float(F_DEC)
assert 0.28499 < f < 0.285

# [A] constants and high-precision algebra
ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", math.log(1.0 / f) >= 1.255, "ln(1/f) >= 1.255")
ok("A", abs(F_DEC * F_DEC - (Decimal(29) + Decimal(57).sqrt()) / Decimal(450))
      < Decimal("1e-50"), "f^2 exact algebraic identity")
lb39 = 2 * F_DEC * F_DEC + 37 * (F_DEC ** 4)
ok("A", lb39 > Decimal("0.40"), "2 f^2 + 37 f^4 > 0.40")
lb38 = 2 * F_DEC * F_DEC + 36 * (F_DEC ** 4)
ok("A", lb38 < Decimal("0.40"), "2 f^2 + 36 f^4 < 0.40")

# [B] balanced-word floor D_w(h) not in {1,2,3}
cnt_b_words = 0
for L in (4, 8):
    for w in all_balanced_words(L):
        cnt_b_words += 1
        prim = is_primitive(w)
        for h in range(1, L):
            D = ham(w, rot(w, h))
            ok("B", D not in (1, 2, 3), f"balanced floor L={L} h={h} D={D}")
            if prim:
                ok("B", D >= 4, f"primitive balanced floor L={L} h={h} D={D}")
ok("B", cnt_b_words == 24 + 2520, "exhaustive L=4,8 balanced word counts")

# [C] exhaustive L=8 balanced primitive (e1,e2)=(2,2) canonical pairs
L = 8
classes8 = sorted({canonical(w) for w in all_balanced_words(L) if is_primitive(w)})
ok("C", len(classes8) == 312, f"L=8 primitive balanced canonical classes == 312 (got {len(classes8)})")
found_c = 0
max_beta_c = 0.0
for i in range(len(classes8)):
    for j in range(i + 1, len(classes8)):
        S, g = classes8[i], classes8[j]
        sd, D, n2 = pair_D(S, g)
        if sd[0] == 2 and sd[1] == 2:
            found_c += 1
            beta = sum(f ** e for e in sd)
            max_beta_c = max(max_beta_c, beta)
            ok("C", D == EXPECTED_D, f"L=8 (2,2) D=={EXPECTED_D} (got {D})")
            ok("C", n2 == 2, f"L=8 (2,2) n2==2 (got {n2})")
            ok("C", beta < 0.40, f"L=8 (2,2) beta<0.40 (got {beta})")
ok("C", found_c == 30, f"L=8 (2,2) canonical pairs == 30 (got {found_c})")
ok("C", abs(max_beta_c - 0.1692582995772014) < 1e-12,
   f"L=8 max (2,2) beta pinned (got {max_beta_c})")

# [D] exhaustive L=12 balanced primitive (e1,e2)=(2,2) pairs.
# Every such pair is generated from a primitive balanced class a and a
# nonzero shift h with D_a(h)=4: T has four mismatch positions; choose the
# 2-position subset A of T whose replacement a_i -> a_{i-h} preserves
# composition, set S_i = a_{i-h} on A and S_i = a_i on T\A.
L = 12
classes12 = sorted({canonical(w) for w in all_balanced_words(L) if is_primitive(w)})
ok("D", len(classes12) == 30798, f"L=12 classes == 30798 (got {len(classes12)})")
pairs12: dict[tuple[str, str], tuple[list[int], int]] = {}
for a in classes12:
    for h in range(1, L):
        b = rot(a, h)
        T = [i for i in range(L) if a[i] != b[i]]
        if len(T) != 4:
            continue
        for A in itertools.combinations(T, 2):
            Aset = set(A)
            S = "".join(b[i] if i in Aset else a[i] for i in range(L))
            if not balanced(S) or not is_primitive(S):
                continue
            cS, ca = canonical(S), canonical(a)
            if cS == ca:
                continue
            key = (cS, ca) if cS < ca else (ca, cS)
            if key in pairs12:
                continue
            sd, D, n2 = pair_D(key[0], key[1])
            if sd[0] == 2 and sd[1] == 2:
                pairs12[key] = (sd, D)
ok("D", len(pairs12) == 540, f"L=12 (2,2) canonical pairs == 540 (got {len(pairs12)})")
max_beta_d = 0.0
for (S, g), (sd, D) in pairs12.items():
    ok("D", D == EXPECTED_D, f"L=12 (2,2) D=={EXPECTED_D} (got {D})")
    ok("D", sum(1 for e in sd if e == 2) == 2, "L=12 (2,2) n2==2")
    beta = sum(f ** e for e in sd)
    max_beta_d = max(max_beta_d, beta)
    ok("D", beta < 0.40, f"L=12 (2,2) beta<0.40 (got {beta})")
ok("D", abs(max_beta_d - 0.1691297484806965) < 1e-12,
   f"L=12 max (2,2) beta pinned (got {max_beta_d})")

# [E] explicit family and the L=156 non-SEP* witness


def family_pair(m: int) -> tuple[str, str]:
    assert m >= 2
    S = "CGTA" + "TGCA" * (m - 1)
    arr = list(S)
    arr[0], arr[4] = arr[4], arr[0]
    return S, "".join(arr)


witness = None
for m in range(2, 46):
    S, g = family_pair(m)
    Lm = 4 * m
    ok("E", len(S) == len(g) == Lm, f"family length m={m}")
    ok("E", balanced(S) and balanced(g), f"family balanced m={m}")
    ok("E", is_primitive(S) and is_primitive(g), f"family primitive m={m}")
    ok("E", canonical(S) != canonical(g), f"family non-rotation m={m}")
    ds = profile(S, g)
    ok("E", ds[0] == 2 and ds[4] == 2, f"family low terms rho=0,4 e=2 m={m}")
    for k in range(2, m):
        ok("E", ds[4 * k] == 4, f"family rho={4 * k} e=4 m={m}")
    beta = sum(f ** e for e in ds)
    lb = 2 * f * f + (m - 2) * (f ** 4)
    ok("E", beta >= lb - 1e-15, f"family beta >= lower bound m={m}")
    if m >= 39:
        ok("E", lb > 0.40, f"family m={m} lower bound > 0.40 (got {lb})")
        ok("E", beta > 0.40, f"family m={m} beta > 0.40 (got {beta})")
    if m == 38:
        ok("E", beta < 0.40, f"family m=38 beta < 0.40 (got {beta})")
    if m == 39:
        witness = (S, g, ds, beta)

S39, g39, ds39, beta39 = witness
ok("E", len(S39) == 156, "witness length 156")
ok("E", balanced(S39) and balanced(g39), "witness balanced equal composition")
c39 = Counter(S39)
ok("E", all(c39[a] == 39 for a in LETTERS), "witness each letter count 39")
ok("E", is_primitive(S39) and is_primitive(g39), "witness both primitive")
ok("E", len({rot(S39, r) for r in range(156)}) == 156,
   "witness S has 156 distinct rotations")
ok("E", canonical(S39) != canonical(g39), "witness non-rotation")
ok("E", sorted(ds39) == [2] * 2 + [4] * 37 + [152] * 38 + [156] * 79,
   "witness exact profile pinned")
ok("E", sum(ds39) == 3 * 156 * 156 // 4, "witness profile sum 3L^2/4")
ok("E", ham(g39, rot(g39, 4)) == EXPECTED_D,
   f"witness closest shift D=={EXPECTED_D} (got {ham(g39, rot(g39, 4))})")
ok("E", abs(beta39 - 0.40653232439424564) < 1e-12,
   f"witness beta pinned (got {beta39})")
ok("E", beta39 > 0.40 + 0.006, "witness beta margin > 0.006 over 0.40")
ok("E", beta39 > 0.405, "witness beta > 0.405")
for wname, w in (("S39", S39), ("g39", g39)):
    for h in range(1, 156):
        D = ham(w, rot(w, h))
        ok("E", D not in (1, 2, 3) and D >= 4,
           f"witness {wname} floor h={h} D={D}")

if MUT:
    print(f"MUTATION FAIL ({len(BAD)} failures)")
    sys.exit(1)
if BAD:
    for blk, what in BAD[:25]:
        print(f"FAIL [{blk}] {what}", file=sys.stderr)
    print(f"TOTAL FAILURES: {len(BAD)}", file=sys.stderr)
    sys.exit(1)
print(f"OK ({N_OK[0]} checks)")
