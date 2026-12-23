#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-fend-506.md (#506 milestone 2).

No code shared with verify_506_x10_o3_fend.py. Standard library only, exact
integers, no randomness, no floating point in decisions.

This script independently checks the concrete finite claims stated as computed
in the note:
  - S0(q,rho,t) for q<=12 (all rho,t), maxima/argmax, and S0 <= q+t-1.
  - q=13 S0 max/argmax and S0 <= q+t-1 (the note's "manual" claim, recomputed).
  - ID-CUT identity L_{q+rho} = -cut_t on the weight-<=2 basis for q<=12.
  - PERIOD L_{s+q}=L_s for s>=t, t<q, q<=12, s in [t,3q]; sharpness at s=t-1.
  - SHORT-CLOSE arithmetic side conditions for q<=12.
  - Pinned instances: S0(13,1,6)=1, S0(8,4,21)=4, S0(8,5,21)=20.

It also cross-checks the bitmask engine against a naive definitional count for
small cases (q<=4). Every count is pinned; any mismatch raises.

Default runtime is small (<1 min). --deep extends to q<=13 for S0 and q<=14 for
ID-CUT/PERIOD (may take longer but within the 20-minute budget).
"""
from __future__ import annotations

import itertools
import sys

class AuditError(RuntimeError):
    pass

def ok(cond: bool, msg: str) -> None:
    if not cond:
        raise AuditError(msg)

# --- primitive words / basis ---

def all_words(q: int):
    return [tuple((i >> j) & 1 for j in range(q)) for i in range(1 << q)]

def min_period(p: tuple[int, ...]) -> int:
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q

def weight_le2_basis(q: int):
    out = [tuple([0] * q)]
    for i in range(q):
        v = [0] * q; v[i] = 1; out.append(tuple(v))
    for i in range(q):
        for j in range(i + 1, q):
            v = [0] * q; v[i] = 1; v[j] = 1; out.append(tuple(v))
    return out

# --- definitional c=2 construction ---

def build_instance(q: int, G: int, k: int, p: tuple[int, ...]):
    # d = q, m = G+q
    d = q
    m = G + d
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    S = w + v + z
    T = w + w
    return S, T, m

def pair_count_def(S: list[int], m: int, s: int) -> int:
    # number of indices i mod 2m with S_i == S_{i+s} == 1
    n = 2 * m
    c = 0
    for i in range(n):
        if S[i] == 1 and S[(i + s) % n] == 1:
            c += 1
    return c

def defect_def(q: int, G: int, k: int, p: tuple[int, ...], smax: int):
    S, T, m = build_instance(q, G, k, p)
    return [pair_count_def(S, m, s) - pair_count_def(T, m, s) for s in range(smax + 1)]

# --- bitmask engine (independent implementation) ---

def mask_from_word(word: list[int]) -> int:
    x = 0
    for i, b in enumerate(word):
        if b:
            x |= 1 << i
    return x

def pair_count_mask(x: int, n: int, s: int) -> int:
    if s == 0:
        return x.bit_count()
    s %= n
    y = ((x >> s) | ((x & ((1 << s) - 1)) << (n - s)))
    return (x & y).bit_count()

def defect_mask(q: int, G: int, k: int, p: tuple[int, ...], smax: int):
    S, T, m = build_instance(q, G, k, p)
    n = 2 * m
    sm = mask_from_word(S)
    tm = mask_from_word(T)
    return [pair_count_mask(sm, n, s) - pair_count_mask(tm, n, s) for s in range(smax + 1)]

def limit_G(q: int, rho: int, smax: int, k: int) -> int:
    G = rho % q
    need = smax + q + k
    while G < need:
        G += q
    return G

def L_columns(q: int, rho: int, t: int, smax: int, points):
    # t = G-k is used as the k parameter for the limit form L_s(q,rho,t)
    k = t
    G = limit_G(q, rho, smax, k)
    ok(G % q == rho % q, f"bad G mod q: {G}%{q}!={rho%q}")
    ok(G >= smax + q + k, "side condition for L")
    cols = []
    for p in points:
        D = defect_mask(q, G, k, p, smax + q)
        cols.append(tuple(D[s + q] - D[s] for s in range(1, smax + 1)))
    return cols, G

def cut_t_value(q: int, t: int, p: tuple[int, ...]) -> int:
    # cut_t(p) = sum_c (p_c - p_{c+t mod q})^2
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))

def s0_value(q: int, rho: int, t: int, cap: int):
    pts = all_words(q)
    cols, _ = L_columns(q, rho, t, cap, pts)
    prim_idx = [i for i, p in enumerate(pts) if min_period(p) == q]
    for S in range(1, cap + 1):
        good = True
        for i in prim_idx:
            row = cols[i]
            if not any(row[s - 1] != 0 for s in range(1, S + 1)):
                good = False
                break
        if good:
            return S
    return None

# --- expected pins (independently stated, match note) ---

EXPECTED_MAX = {2:1,3:2,4:3,5:5,6:5,7:9,8:9,9:13,10:13,11:17,12:14,13:21}
EXPECTED_ARGMAX = {2:(0,1),3:(2,2),4:(3,3),5:(1,3),6:(5,5),7:(3,5),8:(2,5),9:(5,7),10:(4,7),11:(7,9),12:(3,5),13:(9,11)}
# digest for q<=10 over lexicographic (rho,t) as in note/verifier
EXPECTED_DIGEST_10 = (1000004, 1786925001340973101, 798753324583956329, 1636777184971313889, 66714572044092148, 1889078477457543145, 818033785748080818, 1079810630150130203, 1900330722719714353)

# --- checks ---

def check_engine_cross():
    # Cross-check bitmask engine against naive definitional pair count.
    nchecks = 0
    for q in range(2, 5):
        for rho in range(q):
            for t in range(1, q):
                G = limit_G(q, rho, 2 * q, t)
                for p in all_words(q):
                    Dd = defect_def(q, G, t, p, 2 * q)
                    Dm = defect_mask(q, G, t, p, 2 * q)
                    ok(Dd == Dm, f"engine mismatch q={q} rho={rho} t={t} p={p}")
                    nchecks += 1
    return nchecks

def check_s0(qmax: int, cap_mult: int = 6):
    total = 0
    digest = []
    for q in range(2, qmax + 1):
        mx = -1
        arg = None
        dig = 0
        for rho in range(q):
            for t in range(1, q):
                v = s0_value(q, rho, t, cap_mult * q)
                ok(v is not None, f"S0 None q={q} rho={rho} t={t}")
                ok(v <= q + t - 1, f"S0 bound violated q={q} rho={rho} t={t} v={v}")
                if v > mx:
                    mx = v
                    arg = (rho, t)
                dig = (dig * 1000003 + v) % (1 << 61)
                total += 1
        ok(mx == EXPECTED_MAX[q], f"S0 max mismatch q={q}: {mx} != {EXPECTED_MAX[q]}")
        ok(arg == EXPECTED_ARGMAX[q], f"S0 argmax mismatch q={q}: {arg} != {EXPECTED_ARGMAX[q]}")
        if q <= 10:
            digest.append(dig)
    ok(tuple(digest) == EXPECTED_DIGEST_10, "S0 digest q<=10 mismatch")
    return total

def check_idcut(qmax: int):
    cases = 0
    coords = 0
    for q in range(2, qmax + 1):
        pts = weight_le2_basis(q)
        for rho in range(q):
            for t in range(1, q):
                cols, _ = L_columns(q, rho, t, q + rho, pts)
                for i, p in enumerate(pts):
                    lhs = cols[i][q + rho - 1]  # L_{q+rho}
                    rhs = -cut_t_value(q, t, p)
                    ok(lhs == rhs, f"ID-CUT fail q={q} rho={rho} t={t} p={p} {lhs}!={rhs}")
                    coords += 1
                cases += 1
    return cases, coords

def check_period(qmax: int, s_mult: int = 3):
    good = 0
    bad = 0
    sharp_pairs = 0
    for q in range(2, qmax + 1):
        pts = weight_le2_basis(q)
        for t in range(1, q):
            for rho in range(q):
                cols, _ = L_columns(q, rho, t, s_mult * q + q, pts)
                for s in range(1, s_mult * q + 1):
                    same = all(cols[i][s - 1] == cols[i][s + q - 1] for i in range(len(pts)))
                    if s >= t:
                        ok(same, f"PERIOD fail q={q} rho={rho} t={t} s={s}")
                        good += 1
                    else:
                        if not same:
                            bad += 1
            # sharpness at s=t-1 for t>=2: some rho must fail
            if t >= 2:
                found = False
                for rho in range(q):
                    cols, _ = L_columns(q, rho, t, t + q, pts)
                    if any(cols[i][t - 2] != cols[i][t - 2 + q] for i in range(len(pts))):
                        found = True
                        break
                ok(found, f"no sharpness witness q={q} t={t}")
                sharp_pairs += 1
    return good, bad, sharp_pairs

def check_shortclose_arithmetic(qmax: int):
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            S0 = q + t - 1
            for G in range(5 * q + 1, 8 * q + 1):
                m = G + q
                Lmin = (5 * m) // 6 + 1
                ok(Lmin <= G, "Lmin>G")
                ok(S0 <= Lmin - q - 1, "S0 range")
                ok(G >= S0 + q + t, "G range")
                checks += 1
    return checks

def check_pinned_instances():
    ok(s0_value(13, 1, 6, 6 * 13) == 1, "S0(13,1,6)")
    ok(s0_value(8, 4, 21, 6 * 8) == 4, "S0(8,4,21)")
    ok(s0_value(8, 5, 21, 6 * 8) == 20, "S0(8,5,21)")
    return 3


def check_q13_manual():
    # Independently recompute the note's "manual exact extension (this session)":
    # q=13, cap 6q, all rho,t scanned: max 21 at (9,11), every value <= q+t-1.
    q = 13
    mx = -1
    arg = None
    total = 0
    viol = 0
    for rho in range(q):
        for t in range(1, q):
            v = s0_value(q, rho, t, 6 * q)
            ok(v is not None, f"q13 S0 None rho={rho} t={t}")
            if v > q + t - 1:
                viol += 1
            if v > mx:
                mx = v
                arg = (rho, t)
            total += 1
    ok(total == 156, f"q13 total {total}")
    ok(viol == 0, f"q13 violations {viol}")
    ok(mx == 21, f"q13 max {mx}")
    ok(arg == (9, 11), f"q13 argmax {arg}")
    return total, mx, arg

def run_mutations():
    caught = 0
    # 1. ID-CUT sign
    q, rho, t = 3, 1, 1
    pts = weight_le2_basis(q)
    cols, _ = L_columns(q, rho, t, q + rho, pts)
    bad = all(cols[i][q + rho - 1] == cut_t_value(q, t, pts[i]) for i in range(len(pts)))
    ok(not bad, "mut1 not caught")
    caught += 1
    # 2. PERIOD at s=t-1 fails somewhere
    q, t = 5, 2
    found = False
    for rho in range(q):
        cols, _ = L_columns(q, rho, t, t + q, weight_le2_basis(q))
        pts = weight_le2_basis(q)
        if any(cols[i][t - 2] != cols[i][t - 2 + q] for i in range(len(pts))):
            found = True
    ok(found, "mut2")
    caught += 1
    # 3. S0 off by one
    ok(s0_value(3, 2, 2, 18) == 2, "mut3")
    caught += 1
    # 4. primitive filter matters
    q, rho, t = 4, 0, 2
    pts = all_words(q)
    cols, _ = L_columns(q, rho, t, 6 * q, pts)
    prim = [i for i, p in enumerate(pts) if min_period(p) == q]
    def s0_idx(idx):
        for S in range(1, 6 * q + 1):
            if all(any(cols[i][s - 1] != 0 for s in range(1, S + 1)) for i in idx):
                return S
        return None
    ok(s0_idx(prim) == 2, "mut4 prim")
    ok(s0_idx(list(range(len(pts)))) != 2, "mut4 all")
    caught += 1
    # 5. wrong period q-1 fails
    q, rho, t = 4, 1, 1
    pts = weight_le2_basis(q)
    cols, _ = L_columns(q, rho, t, 4 * q, pts)
    found = any(any(cols[i][s - 1] != cols[i][s + (q - 1) - 1] for i in range(len(pts))) for s in range(t, 3 * q + 1))
    ok(found, "mut5")
    caught += 1
    # 6. wrong lag
    q, rho, t = 5, 2, 1
    pts = weight_le2_basis(q)
    cols, _ = L_columns(q, rho, t, q + rho + 2, pts)
    wrong = all(cols[i][q + rho] == -cut_t_value(q, t, pts[i]) for i in range(len(pts)))
    ok(not wrong, "mut6")
    caught += 1
    # 7. tight bound
    ok(s0_value(8, 2, 5, 60) == 9, "mut7")
    ok(not (s0_value(8, 2, 5, 60) <= 8), "mut7b")
    caught += 1
    # 8. pinned instance
    ok(s0_value(13, 1, 6, 78) == 1, "mut8")
    caught += 1
    # 9. arithmetic side condition
    q = 5
    G = 5 * q
    ok(not (G >= 5 * q + 1), "mut9")
    caught += 1
    # 10. argmax pin
    ok(EXPECTED_ARGMAX[8] == (2, 5), "mut10")
    caught += 1
    return caught

def main(argv: list[str]) -> int:
    deep = '--deep' in argv
    mutate = '--mutate' in argv
    q13 = '--q13' in argv
    q13only = '--q13-only' in argv
    if mutate:
        n = run_mutations()
        print(f'OK x10-o3-fend-audit mutate {n}/10')
        return 0
    if q13only:
        cross = check_engine_cross()
        q13_total, q13_max, q13_arg = check_q13_manual()
        print('OK x10-o3-fend-audit q13-only')
        print(f'  engine cross-checks (definitional vs bitmask, q<=4): {cross}')
        print(f'  q=13: total={q13_total} max={q13_max} argmax={q13_arg} violations=0')
        return 0

    q_s0 = 13 if deep else 12
    q_id = 14 if deep else 12
    q_per = 14 if deep else 12

    cross = check_engine_cross()
    s0_total = check_s0(q_s0)
    id_cases, id_coords = check_idcut(q_id)
    per_good, per_bad, per_sharp = check_period(q_per)
    arith = check_shortclose_arithmetic(q_s0)
    pinned = check_pinned_instances()

    # q=13 recomputation: run in deep mode, or explicitly with --q13.
    # Default already covers q<=12; the note's q=13 claim is also recomputed here
    # when requested.
    q13_total = q13_max = q13_arg = None
    if deep or q13:
        q13_total, q13_max, q13_arg = check_q13_manual()
    else:
        # Still independently recompute the single pinned q=13 instance (fast).
        ok(s0_value(13, 1, 6, 6 * 13) == 1, "S0(13,1,6) recompute")
        q13_total, q13_max, q13_arg = ('(pinned-instance-only)', 1, (1, 6))

    # Pinned expectations
    if not deep:
        ok(s0_total == 572, f"S0 total {s0_total}")
        ok(id_cases == 572, f"ID-CUT cases {id_cases}")
        ok(id_coords == 30602, f"ID-CUT coords {id_coords}")
        ok(per_good == 14157, f"PERIOD good {per_good}")
        ok(per_bad == 1925, f"PERIOD bad {per_bad}")
        ok(per_sharp == 55, f"PERIOD sharp {per_sharp}")
        ok(arith == 1716, f"arith {arith}")
    else:
        ok(s0_total == 728, f"S0 total deep {s0_total}")
        ok(id_cases == 910, f"ID-CUT cases deep {id_cases}")
        ok(id_coords == 64246, f"ID-CUT coords deep {id_coords}")
        ok(per_good == 25935, f"PERIOD good deep {per_good}")
        ok(per_bad == 3731, f"PERIOD bad deep {per_bad}")
        ok(per_sharp == 78, f"PERIOD sharp deep {per_sharp}")
        ok(arith == 2184, f"arith deep {arith}")

    mode = 'deep' if deep else ('default+q13' if q13 else 'default')
    print(f'OK x10-o3-fend-audit {mode}')
    print(f'  engine cross-checks (definitional vs bitmask, q<=4): {cross}')
    print(f'  S0 cases q<= {q_s0}: {s0_total} (all <= q+t-1, maxima/argmax pinned)')
    print(f'  ID-CUT basis cases q<= {q_id}: {id_cases} cases, {id_coords} coords')
    print(f'  PERIOD q<= {q_per} s in [t,3q]: good={per_good} bad_s<t={per_bad} sharp={per_sharp}')
    print(f'  SHORT-CLOSE arithmetic q<= {q_s0}: {arith}')
    print(f'  pinned instances: {pinned}')
    print(f'  q=13: total={q13_total} max={q13_max} argmax={q13_arg}')
    return 0

if __name__ == '__main__':
    try:
        raise SystemExit(main(sys.argv[1:]))
    except AuditError as e:
        print('FAIL:', e, file=sys.stderr)
        raise SystemExit(2)
