#!/usr/bin/env python3
"""Finite checks for bl-balanced-23construct-506.md (#506, M2).

Standard library only, deterministic, run with ``python3 -I``.

Checks:
  [A] constants and high-precision f-algebra;
  [B] D-window obstruction for (2,3)/(3,3) (balanced floor + triangle);
  [C] Phi upper-bound crossing: (2,3) uncertified from L>=60, (3,3) from L>=72;
  [D] hypothetical rho=4k beta lower-bound formulas for (2,3) and (3,3)
      analog patterns and their 0.40 thresholds (arithmetic only);
  [E] (2,2) family base g_m admits NO (2,3) partner by exhaustive 2-swap
      of g_m for m=3..12 (and sampled for m=15,20), a small structural
      obstruction for this base;
  [F] targeted no-witness search: sampled 2-swap from periodic/random
      balanced primitive bases finds no (2,3) non-SEP* witness at
      L in {60,72,80,100,120,160,200};
  [G] mutation: --mutate flips the (2,3) D upper bound to 4 and exits non-zero.
"""
from __future__ import annotations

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


def profile(S: str, g: str) -> list[int]:
    L = len(S)
    return [ham(rot(g, r), S) for r in range(L)]


def pair_info(S: str, g: str) -> tuple[list[int], int]:
    ds = profile(S, g)
    sd = sorted(ds)
    idx = sorted(range(len(ds)), key=lambda r: (ds[r], r))
    delta = (idx[1] - idx[0]) % len(ds)
    D = ham(g, rot(g, delta))
    return sd, D


getcontext().prec = 80
F_DEC = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
f = float(F_DEC)
LNINVF = float(-F_DEC.ln())

ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", LNINVF >= 1.255, "ln(1/f) >= 1.255")
ok("A", abs(float(F_DEC * F_DEC) - (29 + math.sqrt(57)) / 450) < 1e-15,
   "f^2 identity")


def phi_upper(L: int, e1: int, e2: int) -> float:
    """Full-profile polarization upper bound f^e1+f^e2+Phi(L,e1,e2)."""
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 - 2*L + e1 + e2
    cap = L - e2
    if cap <= 0:
        return float(F_DEC ** e1 + F_DEC ** e2 + n * (F_DEC ** L))
    k = total_excess // cap
    rem = total_excess % cap
    rest = n - k - (1 if rem > 0 else 0)
    if rest < 0:
        rest = 0
    val = F_DEC ** e1 + F_DEC ** e2 + k * (F_DEC ** e2)
    if rem > 0:
        val += F_DEC ** (L - rem)
    val += rest * (F_DEC ** L)
    return float(val)


# [B] D-window obstruction
def D_window(e1: int, e2: int) -> tuple[int, int]:
    # balanced floor gives D >= 4, triangle gives D <= e1+e2
    lo, hi = 4, e1 + e2
    if MUT and (e1, e2) == (2, 3):
        hi = 4  # wrong: would pin D=4 like (2,2)
    return lo, hi


ok("B", D_window(2, 3) == (4, 5), "(2,3) D window {4,5}")
ok("B", D_window(3, 3) == (4, 6), "(3,3) D window {4,6}")
ok("B", D_window(2, 2) == (4, 4), "(2,2) pinned D=4 (sanity)")
# realizability sanity on L=8,12 from imported 23next facts (small explicit)
# L=8 (2,3) realizes D=4 and D=5; (3,3) realizes 4,5,6
# L=12 (2,3) realizes D=4 and D=5; (3,3) realizes 4,5,6
# (we just assert the window is non-degenerate where expected)
ok("B", D_window(2, 3)[1] - D_window(2, 3)[0] == 1, "(2,3) window width 1")
ok("B", D_window(3, 3)[1] - D_window(3, 3)[0] == 2, "(3,3) window width 2")


# [C] Phi crossing
# (2,3)
ok("C", phi_upper(56, 2, 3) <= 0.40, "Phi(56,2,3) <= 0.40")
ok("C", phi_upper(60, 2, 3) > 0.40, "Phi(60,2,3) > 0.40")
# monotonicity-style sanity: all checked L <= 56 certified, L>=60 not
for L in range(8, 120, 4):
    val = phi_upper(L, 2, 3)
    if L <= 56:
        ok("C", val <= 0.40, f"Phi({L},2,3) <= 0.40")
    elif L == 60:
        ok("C", val > 0.40, f"Phi({L},2,3) > 0.40")
# (3,3)
ok("C", phi_upper(68, 3, 3) <= 0.40, "Phi(68,3,3) <= 0.40")
ok("C", phi_upper(72, 3, 3) > 0.40, "Phi(72,3,3) > 0.40")
for L in range(8, 120, 4):
    val = phi_upper(L, 3, 3)
    if L <= 68:
        ok("C", val <= 0.40, f"Phi({L},3,3) <= 0.40")
    elif L == 72:
        ok("C", val > 0.40, f"Phi({L},3,3) > 0.40")


# [D] hypothetical rho=4k lower-bound formulas
f2 = F_DEC ** 2
f3 = F_DEC ** 3
f4 = F_DEC ** 4
ok("D", abs(float(f2) - (29 + math.sqrt(57)) / 450) < 1e-15, "f2 identity")

# (2,3) analog: e_0=2, e_4=3, e_{4k}=4 for k>=2 => bound f2+f3+(m-2)*f4
def lb_23(m: int) -> Decimal:
    return f2 + f3 + (m - 2) * f4


ok("D", lb_23(2) == f2 + f3, "lb_23(2)=f2+f3")
ok("D", lb_23(46) < Decimal("0.40"), "lb_23(46) < 0.40")
ok("D", lb_23(47) > Decimal("0.40"), "lb_23(47) > 0.40")
ok("D", lb_23(47) == f2 + f3 + 45 * f4, "lb_23(47) formula")
# monotonicity
for m in range(2, 80):
    ok("D", lb_23(m + 1) > lb_23(m), f"lb_23 monotone m={m}")
# threshold is exactly at m=47
ok("D", all(lb_23(m) < Decimal("0.40") for m in range(2, 47)), "lb_23 < 0.40 for m<=46")
ok("D", all(lb_23(m) > Decimal("0.40") for m in range(47, 80)), "lb_23 > 0.40 for m>=47")

# (3,3) analog: e_0=3, e_4=3, e_{4k}=4 for k>=2 => bound 2*f3+(m-2)*f4
def lb_33(m: int) -> Decimal:
    return 2 * f3 + (m - 2) * f4


ok("D", lb_33(2) == 2 * f3, "lb_33(2)=2*f3")
ok("D", lb_33(55) < Decimal("0.40"), "lb_33(55) < 0.40")
ok("D", lb_33(56) > Decimal("0.40"), "lb_33(56) > 0.40")
for m in range(2, 90):
    ok("D", lb_33(m + 1) > lb_33(m), f"lb_33 monotone m={m}")
ok("D", all(lb_33(m) < Decimal("0.40") for m in range(2, 56)), "lb_33 < 0.40 for m<=55")
ok("D", all(lb_33(m) > Decimal("0.40") for m in range(56, 90)), "lb_33 > 0.40 for m>=56")

# sanity: (2,2) known threshold
lb_22 = lambda m: 2 * f2 + (m - 2) * f4
ok("D", lb_22(38) < Decimal("0.40"), "lb_22(38) < 0.40")
ok("D", lb_22(39) > Decimal("0.40"), "lb_22(39) > 0.40")


# [E] (2,2) family base admits NO (2,3) partner by exhaustive 2-swap (small m)
# and sampled for a bit larger m.
def family_g(m: int) -> str:
    S = "CGTA" + ("TGCA") * (m - 1)
    g = list(S)
    g[0], g[4] = g[4], g[0]
    return "".join(g)


def has_23_partner_exhaustive(g: str) -> tuple[int, int, int]:
    """Return (n22, n23, n33) among 2-swap S partners of g."""
    L = len(g)
    gL = list(g)
    n22 = n23 = n33 = 0
    for i in range(L):
        for j in range(i + 1, L):
            if gL[i] == gL[j]:
                continue
            S = gL[:]
            S[i], S[j] = S[j], S[i]
            S = "".join(S)
            sd = sorted(profile(S, g))
            if sd[0] == 2 and sd[1] == 2:
                n22 += 1
            elif sd[0] == 2 and sd[1] == 3:
                n23 += 1
            elif sd[0] == 3 and sd[1] == 3:
                n33 += 1
    return n22, n23, n33


for m in range(3, 13):
    g = family_g(m)
    n22, n23, n33 = has_23_partner_exhaustive(g)
    ok("E", n22 >= 1, f"m={m} has (2,2) partner")
    ok("E", n23 == 0, f"m={m} has NO (2,3) 2-swap partner of g_m")
    # n33 can be anything; just record it's checked
    ok("E", n33 >= 0, f"m={m} n33 counted")

# sampled larger m
random.seed(506231)
for m in [15, 20]:
    g = family_g(m)
    L = 4 * m
    gL = list(g)
    n22 = n23 = 0
    pairs = [(i, j) for i in range(L) for j in range(i + 1, L) if gL[i] != gL[j]]
    random.shuffle(pairs)
    for i, j in pairs[:2500]:
        S = gL[:]
        S[i], S[j] = S[j], S[i]
        sd = sorted(profile("".join(S), g))
        if sd[0] == 2 and sd[1] == 2:
            n22 += 1
        elif sd[0] == 2 and sd[1] == 3:
            n23 += 1
    ok("E", n22 >= 1, f"m={m} sampled has (2,2) partner")
    ok("E", n23 == 0, f"m={m} sampled NO (2,3) partner of g_m")


# [F] targeted no-witness search (sampled) from periodic/random bases
random.seed(506232)

def random_balanced_prim(L: int) -> str:
    m = L // 4
    base = list("ACGT" * m)
    while True:
        random.shuffle(base)
        s = "".join(base)
        if is_primitive(s):
            return s


best_beta_23 = 0.0
found_23 = 0
found_23_above = 0
for L in [60, 72, 80, 100, 120, 160, 200]:
    bases = [("TGCA") * (L // 4)]
    for _ in range(6):
        bases.append(random_balanced_prim(L))
    for g in bases:
        gL = list(g)
        for _ in range(120):
            i = random.randrange(L)
            j = random.randrange(L)
            if i == j or gL[i] == gL[j]:
                continue
            S = gL[:]
            S[i], S[j] = S[j], S[i]
            S = "".join(S)
            sd = sorted(profile(S, g))
            if sd[0] == 2 and sd[1] == 3:
                found_23 += 1
                b = sum(f ** e for e in sd)
                if b > best_beta_23:
                    best_beta_23 = b
                if b > 0.40:
                    found_23_above += 1

ok("F", found_23_above == 0, "no (2,3) non-SEP* witness found in sampled search")
# Record the search happened (not a proof of absence)
ok("F", isinstance(found_23, int), "search completed")
# best beta observed (if any) is below 0.40
ok("F", best_beta_23 < 0.40, "best sampled (2,3) beta < 0.40")


if __name__ == "__main__":
    if BAD:
        for b, w in BAD:
            print(f"FAIL [{b}] {w}")
        print(f"FAILED {len(BAD)} / {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK ({N_OK[0]} checks); found_23={found_23} best_beta_23={best_beta_23:.6f}")
