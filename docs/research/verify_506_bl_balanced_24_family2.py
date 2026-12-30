#!/usr/bin/env python3
"""Finite checks for bl-balanced-24-family2-506.md (stdlib only)."""
from __future__ import annotations

from math import log, sqrt
import sys

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS = []


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


ALPH = "ACGT"
F = (sqrt(57.0) + 1.0) / 30.0
LN1F = log(1.0 / F)


def d_log(L):
    return log(L / 0.40) / LN1F


def d2_log(L):
    return log((L - 1) / 0.115) / LN1F


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    L = len(S)
    return tuple(sorted(mm(rot(g, r), S) for r in range(L)))


def beta_of_profile(e):
    return sum(F ** x for x in e)


def is_primitive(w):
    L = len(w)
    for dd in range(1, L):
        if L % dd == 0 and rot(w, dd) == w:
            return False
    return True


def is_balanced_comp(w):
    L = len(w)
    if L % 4 != 0:
        return False
    q = L // 4
    c = {a: 0 for a in ALPH}
    for ch in w:
        c[ch] += 1
    return all(c[a] == q for a in ALPH)


def phi_formula(L, e1, e2):
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M
    cap = L - e2
    if cap <= 0:
        return n * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    phi = k * (F ** e2)
    if rem > 0:
        phi += F ** (L - rem)
    rest = n - k - (1 if rem > 0 else 0)
    phi += rest * (F ** L)
    return phi


def upper_bound(L, e1, e2):
    return (F ** e1) + (F ** e2) + phi_formula(L, e1, e2)


def block_base(m):
    return "A" * m + "C" * m + "G" * m + "T" * m


def gm_base(m):
    # d2next balanced near-periodic base used in bl-balanced-24-l200-construct-506.md
    return "TGTACGCA" + ("TGCA") * (m - 2)


def swap_at(g, i, j):
    s = list(g)
    s[i], s[j] = s[j], s[i]
    return "".join(s)


def expected_profile_block_family(m):
    L = 4 * m
    prof = [2]
    prof.extend([4, 4])
    for k in range(2, m):
        prof.extend([4 * k, 4 * k])
    prof.extend([4 * m - 1, 4 * m - 1])
    prof.extend([4 * m] * (2 * m - 1))
    return tuple(sorted(prof))


def expected_beta_block_family(m):
    L = 4 * m
    b = F ** 2 + 2 * (F ** 4)
    for k in range(2, m):
        b += 2 * (F ** (4 * k))
    b += 2 * (F ** (4 * m - 1))
    b += (2 * m - 1) * (F ** (4 * m))
    return b


def beta_limit_block_family():
    # f^2 + 2*sum_{k>=1} f^{4k} = f^2 + 2*f^4/(1-f^4)
    return F ** 2 + 2 * (F ** 4) / (1.0 - F ** 4)


# [A] constants and Phi boundary for (2,4)
check(LN1F >= 1.255 and LN1F <= 1.256, "A ln(1/f)")
check(abs(F - 0.28499) < 0.001, "A f")
u192 = upper_bound(192, 2, 4)
u196 = upper_bound(196, 2, 4)
u200 = upper_bound(200, 2, 4)
check(u192 <= 0.40, "A U_24(192) <= 0.40")
check(abs(u192 - 0.39787735586995354) < 1e-12, "A U_24(192) value")
check(u196 > 0.40, "A U_24(196) > 0.40")
check(abs(u196 - 0.4044743454859817) < 1e-12, "A U_24(196) value")
check(u200 > 0.40, "A U_24(200) > 0.40")
check(abs(u200 - 0.4110713351020099) < 1e-12, "A U_24(200) value")
check(abs(beta_limit_block_family() - 0.0945034520953945) < 1e-12, "A block-family beta limit")

# [B] block-base properties
for m in [2, 3, 5, 10, 20, 30, 49, 50, 60]:
    g = block_base(m)
    L = 4 * m
    check(len(g) == L, f"B length m={m}")
    check(is_balanced_comp(g), f"B balanced m={m}")
    check(is_primitive(g), f"B primitive m={m}")
    # D(B_m,1)=4 (the four block boundaries)
    check(mm(g, rot(g, 1)) == 4, f"B D(B_m,1)=4 m={m}")
    # boundary mismatch positions are exactly m-1,2m-1,3m-1,4m-1
    mism = [i for i in range(L) if g[i] != rot(g, 1)[i]]
    check(mism == [m - 1, 2 * m - 1, 3 * m - 1, 4 * m - 1], f"B boundary mismatches m={m}")


# [C] explicit boundary-swap family
def fast_profile_swap(g, i, j):
    L = len(g)
    gi, gj = g[i], g[j]
    # Dg[r] = mm(g, rot(g,r))
    Dg = [0] * L
    for r in range(L):
        # mm(g, rot(g,r))
        d = 0
        for p in range(L):
            if g[p] != g[(p + r) % L]:
                d += 1
        Dg[r] = d
    dists = []
    for r in range(L):
        if r == 0:
            dists.append(2)
            continue
        ir = (i + r) % L
        jr = (j + r) % L
        d = Dg[r]
        d -= 1 if g[ir] != gi else 0
        d -= 1 if g[jr] != gj else 0
        d += 1 if g[ir] != gj else 0
        d += 1 if g[jr] != gi else 0
        dists.append(d)
    return tuple(sorted(dists))

for m in list(range(5, 31)) + [40, 49, 50, 60, 80, 100, 120]:
    L = 4 * m
    g = block_base(m)
    i, j = m - 1, m
    S = swap_at(g, i, j)  # swap last A with first C
    check(is_balanced_comp(S), f"C balanced m={m}")
    check(is_primitive(S), f"C primitive m={m}")
    check(S != g, f"C differs m={m}")
    # not a rotation of g
    is_rot = any(rot(g, r) == S for r in range(L))
    check(not is_rot, f"C not rotation m={m}")
    check(mm(g, S) == 2, f"C e0=2 m={m}")
    check(mm(rot(g, 1), S) == 4, f"C delta=1 gives 4 m={m}")
    check(mm(rot(g, L - 1), S) == 4, f"C delta=-1 gives 4 m={m}")
    prof = fast_profile_swap(g, i, j)
    check(prof[0] == 2 and prof[1] == 4, f"C prefix (2,4) m={m}")
    exp = expected_profile_block_family(m)
    check(prof == exp, f"C exact profile shape m={m}")
    check(sum(prof) == 3 * L * L // 4, f"C sum 3L^2/4 m={m}")
    b = beta_of_profile(prof)
    b_formula = expected_beta_block_family(m)
    check(abs(b - b_formula) < 1e-12, f"C beta matches formula m={m}")
    check(b < 0.10, f"C beta < 0.10 m={m}")
    check(b < 0.40, f"C SEP* m={m}")
    lim = beta_limit_block_family()
    check(abs(b - lim) < 2e-10, f"C beta near limit m={m}")


# [D] exhaustive swap scan over B_m: (2,4) swaps are D=4-only and max beta is boundary value
def scan_block_swaps(m):
    g = block_base(m)
    L = 4 * m
    # precompute D_g(r)
    Dg = [mm(g, rot(g, r)) for r in range(L)]
    hits = []  # (beta, Dvals_for_deltas_with_dist4, i,j, profile_prefix)
    for i in range(L):
        gi = g[i]
        for j in range(i + 1, L):
            gj = g[j]
            if gi == gj:
                continue
            # fast profile via localized delta
            # we need full sorted profile only for (2,4) candidates
            # first pass: compute min distances and detect (2,4)
            dists = []
            e0 = 2
            min_other = 10 ** 9
            second_other = 10 ** 9
            # compute all distances
            for r in range(L):
                if r == 0:
                    d = 2
                else:
                    ir = (i + r) % L
                    jr = (j + r) % L
                    # mm(rot_r(g),S) = Dg[r] - [g[ir]!=g[i]] - [g[jr]!=g[j]] + [g[ir]!=g[j]] + [g[jr]!=g[i]]
                    d = Dg[r]
                    d -= 1 if g[ir] != gi else 0
                    d -= 1 if g[jr] != gj else 0
                    d += 1 if g[ir] != gj else 0
                    d += 1 if g[jr] != gi else 0
                dists.append(d)
            dists.sort()
            if dists[0] != 2 or dists[1] != 4:
                continue
            # (2,4) candidate: record D values for shifts with distance 4
            S = swap_at(g, i, j)
            if not is_primitive(S):
                continue
            d4_deltas = []
            for r in range(1, L):
                ir = (i + r) % L
                jr = (j + r) % L
                d = Dg[r]
                d -= 1 if g[ir] != gi else 0
                d -= 1 if g[jr] != gj else 0
                d += 1 if g[ir] != gj else 0
                d += 1 if g[jr] != gi else 0
                if d == 4:
                    d4_deltas.append((r, Dg[r]))
            b = beta_of_profile(dists)
            hits.append((b, d4_deltas, i, j, tuple(dists[:12])))
    return hits


for m in [5, 10, 20, 30, 49]:
    hits = scan_block_swaps(m)
    check(len(hits) > 0, f"D found (2,4) swaps m={m}")
    maxb = max(b for b, _, _, _, _ in hits)
    lim = beta_limit_block_family()
    # boundary-adjacent swaps are present and achieve the max
    g = block_base(m)
    Sb = swap_at(g, m - 1, m)
    bb = beta_of_profile(profile(g, Sb))
    check(abs(maxb - bb) < 1e-12, f"D max beta is boundary value m={m}")
    check(abs(bb - beta_limit_block_family()) < 2e-10, f"D boundary beta near limit m={m}")
    for b, d4_deltas, i, j, pref in hits:
        check(b <= bb + 1e-12, f"D no beta above boundary m={m} ij={i},{j}")
        check(len(d4_deltas) >= 1, f"D has d4 delta m={m} ij={i},{j}")
        for r, Dv in d4_deltas:
            check(Dv == 4, f"D only D=4 realization m={m} ij={i},{j} r={r} D={Dv}")
    # count: 8m-8 = 8*(m-1) observed for checked m
    check(len(hits) == 8 * (m - 1), f"D count 8(m-1) m={m} got={len(hits)}")


# [E] cross-check g_m family: (2,4) swaps are D=4-only in checked range
def scan_gm_swaps(m):
    g = gm_base(m)
    L = 4 * m
    Dg = [mm(g, rot(g, r)) for r in range(L)]
    hits = []
    for i in range(L):
        gi = g[i]
        for j in range(i + 1, L):
            gj = g[j]
            if gi == gj:
                continue
            dists = []
            for r in range(L):
                if r == 0:
                    d = 2
                else:
                    ir = (i + r) % L
                    jr = (j + r) % L
                    d = Dg[r]
                    d -= 1 if g[ir] != gi else 0
                    d -= 1 if g[jr] != gj else 0
                    d += 1 if g[ir] != gj else 0
                    d += 1 if g[jr] != gi else 0
                dists.append(d)
            dists.sort()
            if dists[0] != 2 or dists[1] != 4:
                continue
            S = swap_at(g, i, j)
            if not is_primitive(S):
                continue
            d4_deltas = []
            for r in range(1, L):
                ir = (i + r) % L
                jr = (j + r) % L
                d = Dg[r]
                d -= 1 if g[ir] != gi else 0
                d -= 1 if g[jr] != gj else 0
                d += 1 if g[ir] != gj else 0
                d += 1 if g[jr] != gi else 0
                if d == 4:
                    d4_deltas.append((r, Dg[r]))
            b = beta_of_profile(dists)
            hits.append((b, d4_deltas, i, j, tuple(dists[:12])))
    return hits


for m in [10, 20, 49]:
    hits = scan_gm_swaps(m)
    check(len(hits) > 0, f"E found (2,4) swaps gm m={m}")
    maxb = max(b for b, _, _, _, _ in hits)
    # l200-construct reported best beta 0.11906354108577644 at m=49 and same family shape
    check(maxb < 0.12, f"E gm max beta < 0.12 m={m}")
    for b, d4_deltas, i, j, pref in hits:
        for r, Dv in d4_deltas:
            check(Dv == 4, f"E only D=4 realization gm m={m} ij={i},{j} r={r} D={Dv}")


if MUTATE:
    # mutation: claim the block-family beta limit crosses 0.40
    check(beta_limit_block_family() > 0.40, "MUT: block-family beta limit should cross 0.40 (false)")
    if FAILS:
        print(f"MUTATION FAIL ({len(FAILS)} bad cases):")
        for fmsg in FAILS:
            print(" -", fmsg)
        sys.exit(1)


if FAILS:
    print(f"FAIL ({len(FAILS)}):")
    for fmsg in FAILS:
        print(" -", fmsg)
    sys.exit(1)

print(f"TOTAL={N_CHECKS} / FAILS=0 / OK")
sys.exit(0)
