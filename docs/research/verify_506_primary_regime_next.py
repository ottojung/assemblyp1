#!/usr/bin/env python3
"""Verifier for primary-regime-next-506.md (issue #506, epsilon=1/20).

Checks Lemma PR1 cover/single-shadow logic, B2 consistency, and the
two-separator dominant-run corollary on a small exhaustive family.

Stdlib only. Prints OK on success. --mutate flips one checked claim and exits 1.
"""
from __future__ import annotations

import argparse
import os
import sys


def klog(H: int) -> int:
    # largest k with rho^k <= H, rho=3307/3136
    # use integer/rational comparison: 3307^k <= H * 3136^k
    k = 0
    p = 1  # 3307^k
    q = 1  # 3136^k
    while p * 1 <= H * q:  # always true? no
        # check (k+1)
        p2 = p * 3307
        q2 = q * 3136
        if p2 <= H * q2:
            k += 1
            p, q = p2, q2
        else:
            break
    return k


def count_window(S: list[str], h: int, F: list[str], lam: int) -> int:
    c = 0
    for y in range(h):
        ok = True
        for i in range(lam):
            if S[(y + i) % h] != F[i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def count_block(S: list[str], h: int, F: list[str], start: int, length: int) -> int:
    # count occurrences of contiguous block F[start:start+length]
    c = 0
    for y in range(h):
        ok = True
        for i in range(length):
            if S[(y + i) % h] != F[start + i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def count_ea(S: list[str], h: int, F: list[str], lam: int, s: int, b1: int, b2: int) -> int:
    c = 0
    for y in range(h):
        ok = True
        for i in range(b1):
            if S[(y + s + i) % h] != F[s + i]:
                ok = False
                break
        if not ok:
            continue
        for i in range(b2):
            if S[(y + lam - b2 + i) % h] != F[lam - b2 + i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def count_sa(S: list[str], h: int, F: list[str], lam: int, d: int, b1: int, b2: int) -> int:
    c = 0
    for y in range(h):
        ok = True
        for i in range(b1):
            if S[(y + i) % h] != F[i]:
                ok = False
                break
        if not ok:
            continue
        for i in range(b2):
            if S[(y + d - b2 + i) % h] != F[d - b2 + i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def ea_cert_offsets(S: list[str], h: int, F: list[str], lam: int, k: int, cU: int) -> list[int]:
    b1 = (k + 1) // 2
    b2 = k // 2
    out = []
    for s in range(0, lam - k + 1):
        if count_ea(S, h, F, lam, s, b1, b2) == cU:
            out.append(s)
    return out


def sa_cert_count(S: list[str], h: int, F: list[str], lam: int, k: int, cU: int) -> int:
    b1 = (k + 1) // 2
    b2 = k // 2
    n = 0
    for d in range(k + 1, lam + 1):
        if count_sa(S, h, F, lam, d, b1, b2) == cU:
            n += 1
    return n


def check_a_cover(mutate: bool) -> None:
    # Lemma PR1(2): union of [s,s+b1) over s=0..lam-k and [lam-b2,lam) is [0,lam)
    cases = [(999, 33), (199, 30), (119, 20), (59, 10), (10, 4), (5, 2)]
    for lam, k in cases:
        b1 = (k + 1) // 2
        b2 = k // 2
        assert b1 + b2 == k
        covered = [False] * lam
        for s in range(0, lam - k + 1):
            for i in range(s, s + b1):
                covered[i] = True
        for i in range(lam - b2, lam):
            covered[i] = True
        ok = all(covered)
        if mutate and lam == 199 and k == 30:
            ok = False  # flip
        if not ok:
            raise SystemExit(f"MUTATE/FAIL [A] cover failed lam={lam} k={k} uncovered={[i for i,v in enumerate(covered) if not v][:10]}")


def check_b_b2(mutate: bool) -> None:
    # Witness B2
    L = 1000
    lam = 999
    h = 1600
    k = 33
    b1, b2 = 17, 16
    S = ['A'] * 1098 + ['C'] + ['A'] * 500 + ['C']
    assert len(S) == h
    F = S[100:100 + lam]
    assert len(F) == lam
    cU = count_window(S, h, F, lam)
    cR = count_block(S, h, F, lam - b2, b2)  # right anchor block as contiguous block in window coords
    # but cR should be counted as pattern occurrences in S at relative position
    # count occurrences of R as the b2-length block (contiguous) in S
    R = F[lam - b2:lam]
    cR_pat = 0
    for y in range(h):
        ok = True
        for i in range(b2):
            if S[(y + i) % h] != R[i]:
                ok = False
                break
        if ok:
            cR_pat += 1
    ea = ea_cert_offsets(S, h, F, lam, k, cU)
    sa_n = sa_cert_count(S, h, F, lam, k, cU)

    conds = [
        cU == 1,
        cR_pat == 2,
        ea == list(range(481, 498)),
        len(ea) == 17,
        sa_n == 0,
        b1 == 17,
        b2 == 16,
        k == b1 + b2,
    ]
    if mutate:
        conds[2] = (ea == list(range(481, 497)))  # off by one
    if not all(conds):
        raise SystemExit(f"MUTATE/FAIL [B] B2 check: cU={cU} cR={cR_pat} ea={ea[:3]}..{ea[-3:] if ea else []} n={len(ea)} sa_n={sa_n}")


def check_c_two_separator_family(mutate: bool) -> None:
    # Corollary PR2: two-separator band words, one-break A-run exit heads.
    # Exhaustive over small L,h.
    checked = 0
    for L in (20, 24, 28):
        lam = L - 1
        H0 = 2 * L
        k = min(klog(H0), L // 2)
        b1 = (k + 1) // 2
        b2 = k // 2
        for h in range(L + 1, 2 * L):
            # two-separator form A^m sep1 A^p sep2
            for m in range(lam - b2, h - 2):  # ensure enough A-run for a head
                p = h - m - 2
                if p < 2:
                    continue
                for sep1 in ['C', 'G', 'T']:
                    for sep2 in ['C', 'G', 'T']:
                        S = ['A'] * m + [sep1] + ['A'] * p + [sep2]
                        # find one-break A-run exit heads U = A^(lam-1) b
                        for pos in range(h):
                            window = [S[(pos + i) % h] for i in range(lam)]
                            if not (all(window[i] == 'A' for i in range(lam - 1)) and window[lam - 1] != 'A'):
                                continue
                            U = window
                            cU = count_window(S, h, U, lam)
                            if cU != 1:
                                continue
                            # right anchor
                            R = U[lam - b2:lam]
                            cR = 0
                            for y in range(h):
                                ok = True
                                for i in range(b2):
                                    if S[(y + i) % h] != R[i]:
                                        ok = False
                                        break
                                if ok:
                                    cR += 1
                            ea = ea_cert_offsets(S, h, U, lam, k, cU)
                            ok = (cR <= 2) and (len(ea) >= 1)
                            if mutate and checked == 0:
                                ok = (cR <= 1) and (len(ea) >= 1)  # too strong
                            if not ok:
                                raise SystemExit(
                                    f"MUTATE/FAIL [C] L={L} h={h} m={m} p={p} seps={sep1}{sep2} pos={pos} cU={cU} cR={cR} ea_n={len(ea)}"
                                )
                            checked += 1
    if checked < 10:
        raise SystemExit(f"FAIL [C] too few cases checked: {checked}")
    print(f"[C] checked {checked} two-separator one-break heads")


def check_d_multi_shadow_sanity(mutate: bool) -> None:
    # Sanity: construct a case where the right anchor has count >=3 (multi-shadow)
    # so PR1(4) hypothesis c(R)<=2 is not vacuous/narrowing is real.
    # Use a periodic-like separator pattern: S = (A^q C)^r gives many C positions.
    q = 30
    r = 4
    S = (['A'] * q + ['C']) * r
    h = len(S)
    L = 20
    lam = L - 1
    k = min(klog(2 * L), L // 2)
    b1 = (k + 1) // 2
    b2 = k // 2
    # window U = A^(lam-1) C starting at position 0 in this S
    # find a position where window is A^(lam-1)C
    # position q - (lam-1) gives A^(lam-1) then C at q
    pos = q - (lam - 1)
    U = [S[(pos + i) % h] for i in range(lam)]
    if not (all(U[i] == 'A' for i in range(lam - 1)) and U[lam - 1] == 'C'):
        # try to find
        found = None
        for pos2 in range(h):
            U2 = [S[(pos2 + i) % h] for i in range(lam)]
            if all(U2[i] == 'A' for i in range(lam - 1)) and U2[lam - 1] == 'C':
                found = pos2
                U = U2
                break
        if found is None:
            print("[D] no suitable head found; skip")
            return
    cU = count_window(S, h, U, lam)
    R = U[lam - b2:lam]
    cR = 0
    for y in range(h):
        ok = True
        for i in range(b2):
            if S[(y + i) % h] != R[i]:
                ok = False
                break
        if ok:
            cR += 1
    # R ends with C and has A's before: in this S there are r C's, so cR can be r
    cond = cR >= 3
    if mutate:
        cond = cR <= 2
    if not cond:
        raise SystemExit(f"MUTATE/FAIL [D] expected multi-shadow anchor, got cU={cU} cR={cR} h={h} k={k}")
    print(f"[D] synthetic multi-shadow anchor: cU={cU} cR={cR} (r={r} separators)")


def check_l_links(mutate: bool) -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, 'primary-regime-next-506.md')
    text = open(note, encoding='utf-8').read()
    # crude relative markdown link check
    import re
    links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
    missing = []
    for link in links:
        if link.startswith('http') or link.startswith('#') or link.startswith('mailto:'):
            continue
        path = link.split('#')[0]
        if not path:
            continue
        target = os.path.join(base, path)
        if not os.path.exists(target):
            missing.append(link)
    ok = (len(missing) == 0)
    if mutate:
        ok = False
    if not ok:
        raise SystemExit(f"MUTATE/FAIL [L] missing links: {missing}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    check_a_cover(args.mutate)
    check_b_b2(args.mutate)
    check_c_two_separator_family(args.mutate)
    check_d_multi_shadow_sanity(args.mutate)
    check_l_links(args.mutate)
    print('OK')


if __name__ == '__main__':
    main()
