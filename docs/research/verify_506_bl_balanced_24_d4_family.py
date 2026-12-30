#!/usr/bin/env python3
"""Finite checks for bl-balanced-24-d4-family-506.md (stdlib only)."""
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
    return "TGTACGCA" + ("TGCA") * (m - 2)


def swap_at(g, i, j):
    s = list(g)
    s[i], s[j] = s[j], s[i]
    return "".join(s)


def expected_profile_224(m):
    L = 4 * m
    prof = [2 * k for k in range(1, 2 * m - 1)]  # 2..4m-4
    prof.extend([4 * m - 2] * (m + 1))
    prof.extend([4 * m] * (m + 1))
    return tuple(sorted(prof))


def expected_beta_224(m):
    b = sum(F ** (2 * k) for k in range(1, 2 * m - 1))
    b += (m + 1) * (F ** (4 * m - 2))
    b += (m + 1) * (F ** (4 * m))
    return b


def beta_limit_224():
    return F ** 2 / (1.0 - F ** 2)


def fast_profile_swap(g, i, j):
    L = len(g)
    gi, gj = g[i], g[j]
    Dg = [mm(g, rot(g, r)) for r in range(L)]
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
    return tuple(sorted(dists)), Dg


def classify_24_hit(g, i, j, Dg):
    """Return list of (r, k, s, D) for distance-4 alignments of a (2,4) swap."""
    L = len(g)
    gi, gj = g[i], g[j]
    rows = []
    for r in range(1, L):
        ir = (i + r) % L
        jr = (j + r) % L
        er = Dg[r]
        er -= 1 if g[ir] != gi else 0
        er -= 1 if g[jr] != gj else 0
        er += 1 if g[ir] != gj else 0
        er += 1 if g[jr] != gi else 0
        if er != 4:
            continue
        in_p = (gj != g[ir])  # S[i] != g[i+r]
        in_q = (gi != g[jr])  # S[j] != g[j+r]
        k = (1 if in_p else 0) + (1 if in_q else 0)
        s = 0
        if in_p and g[i] != g[ir]:
            s += 1
        if in_q and g[j] != g[jr]:
            s += 1
        Dv = Dg[r]
        rows.append((r, k, s, Dv))
    return rows


# [A] constants and Phi boundary
check(LN1F >= 1.255 and LN1F <= 1.256, "A ln(1/f)")
check(abs(F - 0.28499448117569165) < 1e-12, "A f")
u192 = upper_bound(192, 2, 4)
u196 = upper_bound(196, 2, 4)
u200 = upper_bound(200, 2, 4)
check(u192 <= 0.40, "A U_24(192) <= 0.40")
check(abs(u192 - 0.39787735586995354) < 1e-12, "A U_24(192)")
check(u196 > 0.40, "A U_24(196) > 0.40")
check(abs(u196 - 0.4044743454859817) < 1e-12, "A U_24(196)")
check(u200 > 0.40, "A U_24(200) > 0.40")
check(abs(u200 - 0.4110713351020099) < 1e-12, "A U_24(200)")
check(abs(beta_limit_224() - 0.08840203119848201) < 1e-12, "A (2,2,4) beta limit")

# [B] block-base properties
for m in [2, 3, 5, 10, 20, 30, 49, 50, 60]:
    g = block_base(m)
    L = 4 * m
    check(len(g) == L, f"B length m={m}")
    check(is_balanced_comp(g), f"B balanced m={m}")
    check(is_primitive(g), f"B primitive m={m}")
    check(mm(g, rot(g, 1)) == 4, f"B D(B_m,1)=4 m={m}")
    check(mm(g, rot(g, L - 1)) == 4, f"B D(B_m,L-1)=4 m={m}")
    mism1 = [i for i in range(L) if g[i] != rot(g, 1)[i]]
    mismm1 = [i for i in range(L) if g[i] != rot(g, L - 1)[i]]
    check(mism1 == [m - 1, 2 * m - 1, 3 * m - 1, 4 * m - 1], f"B D1 positions m={m}")
    check(mismm1 == [0, m, 2 * m, 3 * m], f"B D(L-1) positions m={m}")


# [C] explicit (2,2,4) family
members = lambda m: [
    (0, 2 * m, 4 * m - 1),        # A0 <-> G0, delta=L-1
    (m - 1, 3 * m - 1, 1),        # A_{m-1} <-> G_{m-1}, delta=1
    (m, 3 * m, 4 * m - 1),        # C0 <-> T0, delta=L-1
    (2 * m - 1, 4 * m - 1, 1),    # C_{m-1} <-> T_{m-1}, delta=1
]

for m in [3, 5, 10, 20, 30, 49, 50, 60]:
    g = block_base(m)
    L = 4 * m
    for (i, j, delta) in members(m):
        S = swap_at(g, i, j)
        check(is_balanced_comp(S), f"C balanced m={m} i={i} j={j}")
        check(is_primitive(S), f"C primitive m={m} i={i} j={j}")
        check(not any(rot(g, r) == S for r in range(L)), f"C not rotation m={m} i={i} j={j}")
        check(mm(g, S) == 2, f"C e0=2 m={m} i={i} j={j}")
        # realizing delta
        check(mm(g, rot(g, delta)) == 4, f"C Dg(delta)=4 m={m} delta={delta}")
        e_delta = mm(rot(g, delta), S)
        check(e_delta == 4, f"C e_delta=4 m={m} i={i} j={j} delta={delta}")
        # (k,s) structure
        ir = (i + delta) % L
        jr = (j + delta) % L
        in_p = (S[i] != g[ir])
        in_q = (S[j] != g[jr])
        k = (1 if in_p else 0) + (1 if in_q else 0)
        s_count = 0
        if in_p and g[i] != g[ir]:
            s_count += 1
        if in_q and g[j] != g[jr]:
            s_count += 1
        check((k, s_count) == (2, 2), f"C (k,s)=(2,2) m={m} i={i} j={j} delta={delta}")
        prof = fast_profile_swap(g, i, j)[0]
        check(prof[0] == 2 and prof[1] == 4, f"C prefix (2,4) m={m} i={i} j={j}")


# [D] exact profile shape/sum/beta
for m in list(range(5, 31)) + [40, 49, 50, 60, 80, 100, 120]:
    g = block_base(m)
    L = 4 * m
    S = swap_at(g, 0, 2 * m)
    prof, _ = fast_profile_swap(g, 0, 2 * m)
    exp = expected_profile_224(m)
    check(prof == exp, f"D profile shape m={m}")
    check(sum(prof) == 3 * L * L // 4, f"D sum 3L^2/4 m={m}")
    b = beta_of_profile(prof)
    b_formula = expected_beta_224(m)
    check(abs(b - b_formula) < 1e-12, f"D beta formula m={m}")
    check(b < 0.09, f"D beta < 0.09 m={m}")
    check(b < 0.40, f"D SEP* m={m}")
    lim = beta_limit_224()
    tol = 1e-9 if m <= 6 else 2e-10
    check(abs(b - lim) < tol, f"D beta near limit m={m}")


# [E] exhaustive swap scan over B_m: classify (2,4) hits by (k,s,D)
def scan_block_swaps_rows(m):
    g = block_base(m)
    L = 4 * m
    Dg = [mm(g, rot(g, r)) for r in range(L)]
    hits = []
    for i in range(L):
        gi = g[i]
        for j in range(i + 1, L):
            gj = g[j]
            if gi == gj:
                continue
            # compute profile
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
            dists_sorted = tuple(sorted(dists))
            if dists_sorted[0] != 2 or dists_sorted[1] != 4:
                continue
            S = swap_at(g, i, j)
            if not is_primitive(S):
                continue
            rows = classify_24_hit(g, i, j, Dg)
            b = beta_of_profile(dists_sorted)
            hits.append((i, j, b, tuple(rows), dists_sorted[:12]))
    return hits


for m in [5, 10, 20, 30]:
    hits = scan_block_swaps_rows(m)
    check(len(hits) > 0, f"E has (2,4) hits m={m}")
    rows_224 = []
    for i, j, b, rows, pref in hits:
        check(len(rows) >= 1, f"E has d4-align row m={m} i={i} j={j}")
        for (r, k, s, Dv) in rows:
            check((k, s, Dv) in [(1, 0, 4), (2, 2, 4), (1, 1, 5), (0, 0, 6)], f"E row in table m={m}")
            check(Dv == 4, f"E D=4 only in B_m swap scan m={m} got D={Dv}")
            check((k, s, Dv) in [(1, 0, 4), (2, 2, 4)], f"E only D=4 rows m={m} got {(k,s,Dv)}")
        has_224 = any((k, s, Dv) == (2, 2, 4) for (r, k, s, Dv) in rows)
        has_104 = any((k, s, Dv) == (1, 0, 4) for (r, k, s, Dv) in rows)
        # a hit may have multiple distance-4 alignments? record
        if has_224:
            rows_224.append((i, j, b, rows))
    # exactly the 4 symmetric (2,2,4) members
    check(len(rows_224) == 4, f"E exactly 4 (2,2,4) hits m={m} got={len(rows_224)}")
    expected_ijs = {(min(i, j), max(i, j)) for (i, j, _) in members(m)}
    got_ijs = {(min(i, j), max(i, j)) for (i, j, _, _) in rows_224}
    check(got_ijs == expected_ijs, f"E (2,2,4) hit positions match family m={m}")
    for (i, j, b, rows) in rows_224:
        check(abs(b - expected_beta_224(m)) < 1e-12, f"E (2,2,4) beta matches formula m={m}")
        check(all((k, s, Dv) == (2, 2, 4) for (_, k, s, Dv) in rows), f"E (2,2,4) rows pure m={m}")
    # no (1,1,5) / (0,0,6) anywhere
    for i, j, b, rows, pref in hits:
        for (_, k, s, Dv) in rows:
            check((k, s, Dv) != (1, 1, 5), f"E no (1,1,5) m={m}")
            check((k, s, Dv) != (0, 0, 6), f"E no (0,0,6) among e2=4 hits m={m}")


# [F] cross-check: no (2,2,4) swap hit on g_m for checked m
def scan_gm_224(m):
    g = gm_base(m)
    L = 4 * m
    Dg = [mm(g, rot(g, r)) for r in range(L)]
    hits_224 = []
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
            rows = classify_24_hit(g, i, j, Dg)
            if any((k, s, Dv) == (2, 2, 4) for (_, k, s, Dv) in rows):
                hits_224.append((i, j, rows))
    return hits_224

for m in [10, 20, 30, 49]:
    hits_224 = scan_gm_224(m)
    check(len(hits_224) == 0, f"F no (2,2,4) on g_m m={m} got={len(hits_224)}")


# [G] row sanity: explicit (1,0,4) family2 member vs (2,2,4)
for m in [10, 49]:
    g = block_base(m)
    L = 4 * m
    # (1,0,4) boundary-adjacent swap
    S104 = swap_at(g, m - 1, m)
    prof104, Dg = fast_profile_swap(g, m - 1, m)
    rows104 = classify_24_hit(g, m - 1, m, Dg)
    check(prof104[0] == 2 and prof104[1] == 4, f"G (1,0,4) prefix m={m}")
    check(any((k, s, Dv) == (1, 0, 4) for (_, k, s, Dv) in rows104), f"G has (1,0,4) row m={m}")
    # (2,2,4) opposite-block swap
    S224 = swap_at(g, 0, 2 * m)
    prof224, Dg2 = fast_profile_swap(g, 0, 2 * m)
    rows224 = classify_24_hit(g, 0, 2 * m, Dg2)
    check(prof224[0] == 2 and prof224[1] == 4, f"G (2,2,4) prefix m={m}")
    check(any((k, s, Dv) == (2, 2, 4) for (_, k, s, Dv) in rows224), f"G has (2,2,4) row m={m}")
    # different profiles / betas
    b104 = beta_of_profile(prof104)
    b224 = beta_of_profile(prof224)
    check(b104 > b224, f"G (1,0,4) has larger beta than (2,2,4) on B_m m={m}")
    check(abs(b104 - 0.0945034520953945) < 2e-10, f"G (1,0,4) beta near limit m={m}")
    check(abs(b224 - 0.08840203119848201) < 2e-10, f"G (2,2,4) beta near limit m={m}")


if MUTATE:
    # mutation: claim (2,2,4) family beta crosses 0.40
    check(beta_limit_224() > 0.40, "MUT: (2,2,4) beta limit should cross 0.40 (false)")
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
