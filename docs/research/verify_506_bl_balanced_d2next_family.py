#!/usr/bin/env python3
"""Finite checks for bl-balanced-d2next-family-506.md (#506, M2).

Standard library only, deterministic, run with ``python3 -I``.

Checks:
  [A] constants and high-precision f-algebra;
  [B] construction sanity for m=2..200: S_m/g_m balanced, explicit strings,
      deviation sets from P_m=("TGCA")^m are exactly {0,2} and {2,4};
  [C] proved rho=4k term pattern checked numerically for m=2..200:
      e_0=e_4=2 and e_{4k}=4 for k=2..m-1;
  [D] proof-case modular arithmetic sanity for m=2..200, k=0..m-1:
      A_k intersection with B is {2} (k=0), {0} (k=1), empty (k>=2),
      and intersection letters are equal in the k=0,1 cases;
  [E] beta lower bound / threshold: 2*f^2+(m-2)*f^4 is the lower bound from
      the proved term pattern; it crosses 0.40 between m=38 and m=39 and is
      monotone, so m>=39 implies beta > 0.40 (given the term pattern);
  [F] pinned m=39 (L=156) witness profile/beta and m=38 below threshold;
  [G] mutation: --mutate flips the expected k=0 term to 4 and exits non-zero.
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from decimal import Decimal, getcontext

MUT = "--mutate" in sys.argv
EXPECTED_K0 = 4 if MUT else 2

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


def S_m(m: int) -> str:
    return "CGTA" + ("TGCA") * (m - 1)


def g_m(m: int) -> str:
    s = list(S_m(m))
    s[0], s[4] = s[4], s[0]
    return "".join(s)


def P_m(m: int) -> str:
    return ("TGCA") * m


getcontext().prec = 80
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
f = float(F_DEC)
assert 0.28499 < f < 0.285


# [A]
ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", math.log(1.0 / f) >= 1.255, "ln(1/f) >= 1.255")
ok(
    "A",
    abs(F_DEC * F_DEC - (Decimal(29) + Decimal(57).sqrt()) / Decimal(450))
    < Decimal("1e-60"),
    "f^2 exact algebraic identity",
)
# monotonicity helper
for m in range(2, 60):
    lb = 2 * F_DEC * F_DEC + (m - 2) * (F_DEC**4)
    lb_next = 2 * F_DEC * F_DEC + (m - 1) * (F_DEC**4)
    ok("A", lb_next > lb, f"lower bound strictly increasing at m={m}")

# [B] construction / deviation sets
for m in range(2, 201):
    Sm = S_m(m)
    gm = g_m(m)
    Pm = P_m(m)
    L = 4 * m
    ok("B", len(Sm) == L and len(gm) == L, f"m={m} length")
    ok("B", balanced(Sm), f"m={m} S balanced")
    ok("B", balanced(gm), f"m={m} g balanced")
    ok("B", Sm == "CGTA" + ("TGCA") * (m - 1), f"m={m} S formula")
    ok(
        "B",
        gm == "TGTA" + "CGCA" + ("TGCA") * (m - 2),
        f"m={m} g formula",
    )
    diff_S = [i for i in range(L) if Sm[i] != Pm[i]]
    diff_g = [i for i in range(L) if gm[i] != Pm[i]]
    ok("B", diff_S == [0, 2], f"m={m} S deviation set")
    ok("B", diff_g == [2, 4], f"m={m} g deviation set")
    # explicit deviation values (used in intersection-equality argument)
    ok("B", Pm[0] == "T" and Sm[0] == "C" and gm[0] == "T", f"m={m} pos0 values")
    ok("B", Pm[2] == "C" and Sm[2] == "T" and gm[2] == "T", f"m={m} pos2 values")
    ok("B", Pm[4] == "T" and Sm[4] == "T" and gm[4] == "C", f"m={m} pos4 values")

# [C] proved rho=4k term pattern (numerical sanity)
for m in range(2, 201):
    Sm = S_m(m)
    gm = g_m(m)
    L = 4 * m
    e0 = ham(rot(gm, 0), Sm)
    e4 = ham(rot(gm, 4), Sm)
    ok("C", e0 == EXPECTED_K0, f"m={m} e_0==2")
    ok("C", e4 == 2, f"m={m} e_4==2")
    for k in range(2, m):
        e4k = ham(rot(gm, 4 * k), Sm)
        ok("C", e4k == 4, f"m={m} k={k} e_{{4k}}==4")

# [D] modular-arithmetic proof cases
for m in range(2, 201):
    L = 4 * m
    B = {0, 2}
    for k in range(m):
        A_k = {((2 - 4 * k) % L), ((4 - 4 * k) % L)}
        # equivalently block form
        A_k_block = {4 * ((-k) % m) + 2, 4 * ((1 - k) % m)}
        ok("D", A_k == A_k_block, f"m={m} k={k} block form")
        inter = A_k & B
        if k == 0:
            ok("D", inter == {2}, f"m={m} k=0 intersection")
            # equality at intersection position 2
            Sm = S_m(m)
            gm = g_m(m)
            ok("D", rot(gm, 0)[2] == Sm[2] == "T", f"m={m} k=0 intersection equal")
        elif k == 1:
            ok("D", inter == {0}, f"m={m} k=1 intersection")
            Sm = S_m(m)
            gm = g_m(m)
            ok("D", rot(gm, 4)[0] == Sm[0] == "C", f"m={m} k=1 intersection equal")
        else:
            ok("D", inter == set(), f"m={m} k={k} empty intersection")
            ok("D", len(A_k ^ B) == 4, f"m={m} k={k} symmetric diff size 4")

# [E] lower bound / threshold
lb38 = 2 * F_DEC * F_DEC + (38 - 2) * (F_DEC**4)
lb39 = 2 * F_DEC * F_DEC + (39 - 2) * (F_DEC**4)
ok("E", lb38 < Decimal("0.40"), "m=38 lower bound < 0.40")
ok("E", lb39 > Decimal("0.40"), "m=39 lower bound > 0.40")
ok("E", lb38 == 2 * F_DEC * F_DEC + 36 * (F_DEC**4), "m=38 formula")
ok("E", lb39 == 2 * F_DEC * F_DEC + 37 * (F_DEC**4), "m=39 formula")
# abstract consequence: for every integer m>=39, lb(m) >= lb(39) > 0.40
for m in range(39, 200):
    lbm = 2 * F_DEC * F_DEC + (m - 2) * (F_DEC**4)
    ok("E", lbm >= lb39, f"m={m} lower bound >= m=39 bound")
    ok("E", lbm > Decimal("0.40"), f"m={m} lower bound > 0.40")

# [F] pinned m=39 / m=38 witnesses
m39 = 39
S39 = S_m(m39)
g39 = g_m(m39)
L39 = 4 * m39
ok("F", L39 == 156, "m=39 length")
ok("F", balanced(S39) and balanced(g39), "m=39 balanced")
ok("F", is_primitive(S39) and is_primitive(g39), "m=39 primitive")
ok("F", not any(rot(g39, r) == S39 for r in range(L39)), "m=39 not rotations")
prof39 = [ham(rot(g39, r), S39) for r in range(L39)]
sd39 = sorted(prof39)
c39 = Counter(sd39)
ok("F", c39 == Counter({2: 2, 4: 37, 152: 38, 156: 79}), "m=39 profile counts")
ok("F", sum(sd39) == 3 * L39 * L39 // 4, "m=39 sum e_rho = 3L^2/4")
# exact beta
beta39 = sum(F_DEC**e for e in sd39)
ok("F", beta39 > Decimal("0.40"), "m=39 beta > 0.40")
ok("F", abs(beta39 - Decimal("0.40653232439424564")) < Decimal("1e-15"), "m=39 beta value")
# lower bound is below actual beta (remaining 3m terms are nonnegative)
lb39_terms = sum(F_DEC**e for e in [2, 2] + [4] * (m39 - 2))
ok("F", beta39 >= lb39_terms - Decimal("1e-70"), "m=39 actual beta >= 4k-term lower bound")
ok("F", abs(lb39_terms - (F_DEC**2 + F_DEC**2 + (m39 - 2) * (F_DEC**4))) <= Decimal("1e-70"), "m=39 lower bound algebra (decimal rounding)")
# D_g(4)=4 as before
ok("F", ham(g39, rot(g39, 4)) == 4, "m=39 D_g(4)=4")

m38 = 38
S38 = S_m(m38)
g38 = g_m(m38)
L38 = 4 * m38
prof38 = [ham(rot(g38, r), S38) for r in range(L38)]
beta38 = sum(F_DEC**e for e in prof38)
ok("F", beta38 < Decimal("0.40"), "m=38 beta < 0.40")
ok("F", abs(beta38 - Decimal("0.3999353348")) < Decimal("1e-9"), "m=38 beta value")
lb38_terms = sum(F_DEC**e for e in [2, 2] + [4] * (m38 - 2))
ok("F", beta38 >= lb38_terms - Decimal("1e-70"), "m=38 actual beta >= 4k-term lower bound")

# also pin the actual betas in the small-m range for sanity
for m in range(2, 46):
    Sm = S_m(m)
    gm = g_m(m)
    L = 4 * m
    ok("F", balanced(Sm) and balanced(gm), f"m={m} balanced (small range)")
    ok("F", is_primitive(Sm) and is_primitive(gm), f"m={m} primitive (small range)")
    ok("F", not any(rot(gm, r) == Sm for r in range(L)), f"m={m} non-rotation")
    prof = [ham(rot(gm, r), Sm) for r in range(L)]
    beta = sum(F_DEC**e for e in prof)
    lb_terms = sum(F_DEC**e for e in [2, 2] + [4] * (m - 2))
    ok("F", beta >= lb_terms - Decimal("1e-70"), f"m={m} beta >= 4k-term lower bound")
    # threshold direction (numerical sanity, not the proof)
    if m <= 38:
        ok("F", beta < Decimal("0.40"), f"m={m} below threshold")
    else:
        ok("F", beta > Decimal("0.40"), f"m={m} above threshold")


def main() -> int:
    if MUT:
        if BAD:
            print(f"MUTATION FAIL ({len(BAD)} failures)")
            for blk, what in BAD[:20]:
                print(f"  [{blk}] {what}")
            return 1
        print("MUTATION UNDETECTED")
        return 1
    if BAD:
        for blk, what in BAD[:25]:
            print(f"FAIL [{blk}] {what}", file=sys.stderr)
        print(f"TOTAL FAILURES: {len(BAD)}", file=sys.stderr)
        return 1
    print(f"OK ({N_OK[0]} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
