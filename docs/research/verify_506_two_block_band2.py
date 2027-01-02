#!/usr/bin/env python3
"""Verifier for two-block-band2-506.md (issue #506 M2, epsilon=1/20).

Checks the EPB case-(3) contiguous-k-mer split for the B2fam band subfamily.
Stdlib only. Exits 0 on pass.
"""
from __future__ import annotations

import argparse
import math
import os
import re
import sys

NOTE = "two-block-band2-506.md"
ROOT = os.path.dirname(os.path.abspath(__file__))


def klog(x: int) -> int:
    # max j>=0 with (5/4)^j <= x
    j = 0
    p5 = 1
    p4 = 1
    while p5 * 5 <= x * p4 * 4:
        p5 *= 5
        p4 *= 4
        j += 1
    # j+1 check done by loop condition; return j
    # But above computes (5/4)^(j+1)? Wait: loop checks (5/4)^(j+1) <= x then increments.
    return j


def kS(h: int, L: int) -> int:
    return min(klog(h), L // 2)


def b1(k: int) -> int:
    return (k + 1) // 2


def b2(k: int) -> int:
    return k // 2


def full(H: int, L: int) -> bool:
    # Full(H): L * rho^k * bitlen(H*L) <= kappa*H, kappa=32, rho=3307/3136
    k = min(klog(H), L // 2)
    bitlen = (H * L).bit_length()
    lhs = L * pow(3307, k) * bitlen
    rhs = 32 * H * pow(3136, k)
    return lhs <= rhs


def S_pq(p: int, q: int) -> str:
    return ("A" * p) + "C" + ("A" * q) + "C"


def cyclic_window(S: str, start: int, length: int) -> str:
    n = len(S)
    return "".join(S[(start + i) % n] for i in range(length))


def count_contig(S: str, pat: str) -> int:
    n = len(S)
    m = len(pat)
    c = 0
    for y in range(n):
        ok = True
        for i in range(m):
            if S[(y + i) % n] != pat[i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def end_pattern_points(F: str, k: int):
    # F has length lambda = L-1
    lam = len(F)
    bb1 = b1(k)
    bb2 = b2(k)
    pts = []
    for i in range(bb1):
        pts.append((i, F[i]))
    for i in range(lam - bb2, lam):
        pts.append((i, F[i]))
    # dedupe by position keeping value
    seen = {}
    for pos, val in pts:
        if pos in seen:
            assert seen[pos] == val
        seen[pos] = val
    return sorted(seen.items())


def count_subpattern(S: str, points) -> int:
    n = len(S)
    c = 0
    for y in range(n):
        ok = True
        for off, val in points:
            if S[(y + off) % n] != val:
                ok = False
                break
        if ok:
            c += 1
    return c


def check_A(mut: str | None) -> list[str]:
    errs = []
    # Full(2L) false for sampled L
    for L in [400, 500, 1000, 2000, 5000, 10000, 100000, 1000000]:
        v = full(2 * L, L)
        if mut == "A":
            v = True
        if v:
            errs.append(f"A: Full(2*{L}) should be false")
    # L=1000 scale values
    k2000 = min(klog(2000), 500)
    k3200 = min(klog(3200), 500)
    ks1600 = kS(1600, 1000)
    if mut == "A":
        ks1600 += 1
    if k2000 != 34:
        errs.append(f"A: k(2000)={k2000} != 34")
    if k3200 != 36:
        errs.append(f"A: k(3200)={k3200} != 36")
    if ks1600 != 33:
        errs.append(f"A: k_S(1600,1000)={ks1600} != 33")
    return errs


def witness_row(L, h, p, q):
    S = S_pq(p, q)
    assert len(S) == h
    assert p + q + 2 == h
    k = kS(h, L)
    lam = L - 1
    y0 = p - L + 2
    F = cyclic_window(S, y0, lam)
    assert F == ("A" * (lam - 1)) + "C"
    cF = count_contig(S, F)
    Epts = end_pattern_points(F, k)
    cE = count_subpattern(S, Epts)
    cAk_1C = count_contig(S, ("A" * (k - 1)) + "C")
    cAk = count_contig(S, "A" * k)
    return {
        "L": L, "h": h, "p": p, "q": q, "k": k,
        "b1": b1(k), "b2": b2(k), "cF": cF, "cE": cE,
        "cAk_1C": cAk_1C, "cAk": cAk, "S": S, "F": F,
    }


def check_B(mut: str | None) -> list[str]:
    errs = []
    rows = [
        ("B2", 1000, 1600, 1098, 500, dict(cF=1, cE=2, cAk_1C=2, cAk=1534, k=33, case="3b")),
        ("D1", 1000, 1600, 1578, 20,  dict(cF=1, cE=2, cAk_1C=1, cAk=1546, k=33, case="3a")),
        ("C1", 1000, 1600, 1588, 10,  dict(cF=1, cE=1, cAk_1C=1, cAk=1556, k=33, case="4")),
    ]
    for name, L, h, p, q, expect in rows:
        r = witness_row(L, h, p, q)
        for key, val in expect.items():
            got = r[key] if key in r else None
            if key == "case":
                # derive case
                bb1, bb2 = r["b1"], r["b2"]
                qq = r["q"]
                kk = r["k"]
                if bb2 - 1 <= qq <= L - 3 - bb1:
                    got_case = "3a" if qq <= kk - 2 else "3b"
                elif qq <= bb2 - 2 or qq >= L - 2 - bb1:
                    got_case = "4"
                else:
                    got_case = "other"
                got = got_case
            if mut == "B" and name == "D1" and key == "cAk_1C":
                got = got + 1
            if got != val:
                errs.append(f"B:{name}:{key} got {got} expected {val}")
        # extra structural checks
        if r["cF"] != 1:
            errs.append(f"B:{name}: c(F) != 1")
        # formula checks
        kk = r["k"]
        qq = r["q"]
        pp = r["p"]
        formula_Ak_1C = 1 + (1 if qq >= kk - 1 else 0)
        formula_Ak = (pp - kk + 1) + max(qq - kk + 1, 0)
        if mut == "B" and name == "B2":
            formula_Ak_1C = 99
        if r["cAk_1C"] != formula_Ak_1C:
            errs.append(f"B:{name}: cAk_1C formula {r['cAk_1C']} != {formula_Ak_1C}")
        if r["cAk"] != formula_Ak:
            errs.append(f"B:{name}: cAk formula {r['cAk']} != {formula_Ak}")
    return errs


def check_C(mut: str | None) -> list[str]:
    errs = []
    L = 1000
    for h in [1200, 1600, 1999]:
        k = kS(h, L)
        bb1, bb2 = b1(k), b2(k)
        # B2fam: p >= L-2, 0 <= q <= L-3, p+q+2=h
        q_min = max(0, h - 2 - (10**9))  # not binding
        q_max_bound = min(L - 3, h - 2 - (L - 2))  # from q<=L-3 and p>=L-2 => q <= h-L
        # also q >= h-2-p and p>=L-2 means q <= h-L; and q>=0
        q_lo = 0
        q_hi = min(L - 3, h - L)
        for q in range(q_lo, q_hi + 1):
            p = h - 2 - q
            if p < L - 2:
                continue
            S = S_pq(p, q)
            lam = L - 1
            y0 = p - L + 2
            F = cyclic_window(S, y0, lam)
            cF = count_contig(S, F)
            cE = count_subpattern(S, end_pattern_points(F, k))
            cAk_1C = count_contig(S, ("A" * (k - 1)) + "C")
            cAk = count_contig(S, "A" * k)
            # formulas
            exp_cF = 1
            exp_cAk_1C = 1 + (1 if q >= k - 1 else 0)
            exp_cAk = (p - k + 1) + max(q - k + 1, 0)
            in_case3 = (bb2 - 1 <= q <= L - 3 - bb1)
            in_case4 = (q <= bb2 - 2) or (q >= L - 2 - bb1)
            exp_cE = 2 if in_case3 else 1
            if mut == "C" and h == 1600 and q == 20:
                exp_cAk_1C = 2
            if cF != exp_cF:
                errs.append(f"C:h={h},q={q}: cF {cF} != {exp_cF}")
                return errs
            if cAk_1C != exp_cAk_1C:
                errs.append(f"C:h={h},q={q}: cAk_1C {cAk_1C} != {exp_cAk_1C}")
                return errs
            if cAk != exp_cAk:
                errs.append(f"C:h={h},q={q}: cAk {cAk} != {exp_cAk}")
                return errs
            if cE != exp_cE:
                errs.append(f"C:h={h},q={q}: cE {cE} != {exp_cE}")
                return errs
            # split
            if in_case3:
                if q <= k - 2:
                    if cAk_1C != 1:
                        errs.append(f"C:h={h},q={q}: case3a but cAk_1C={cAk_1C}")
                        return errs
                else:
                    if cAk_1C != 2:
                        errs.append(f"C:h={h},q={q}: case3b but cAk_1C={cAk_1C}")
                        return errs
                if cE != 2:
                    errs.append(f"C:h={h},q={q}: case3 but cE={cE}")
                    return errs
            elif in_case4:
                if cE != 1:
                    errs.append(f"C:h={h},q={q}: case4 but cE={cE}")
                    return errs
            else:
                errs.append(f"C:h={h},q={q}: neither case3 nor case4")
                return errs
            # whole family min
            fam_min = min(cAk, cAk_1C, cE)
            if in_case3 and q >= k - 1:
                if fam_min < 2:
                    errs.append(f"C:h={h},q={q}: case3b but fam_min={fam_min}")
                    return errs
            if (not in_case3) or (q <= k - 2):
                # should be certified (case4 by end pattern or contig; case3a by contig)
                # case4: cE==1 or cAk_1C could be 1; but at least one certifies
                cert = (cE == cF) or (cAk_1C == cF) or (cAk == cF)
                if not cert:
                    errs.append(f"C:h={h},q={q}: expected certified but none")
                    return errs
    return errs


def check_L(mut: str | None) -> list[str]:
    errs = []
    path = os.path.join(ROOT, NOTE)
    text = open(path, encoding="utf-8").read()
    if mut == "L":
        text += "\n[broken](./no-such-file-506.md)\n"
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        link = m.group(1)
        if link.startswith("http") or link.startswith("#") or link.startswith("mailto:"):
            continue
        # strip anchor
        link = link.split("#")[0]
        if not link:
            continue
        target = os.path.join(ROOT, link)
        if not os.path.exists(target):
            errs.append(f"L: broken link {link}")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", choices=["A", "B", "C", "L"])
    args = ap.parse_args()

    blocks = [
        ("A", check_A),
        ("B", check_B),
        ("C", check_C),
        ("L", check_L),
    ]
    all_errs = []
    for name, fn in blocks:
        errs = fn(args.mutate if args.mutate == name else None)
        all_errs.extend(errs)
        if errs:
            for e in errs:
                print(f"FAIL: {e}")
        else:
            print(f"OK: block {name}")

    if args.mutate:
        if all_errs:
            print(f"OK: --mutate {args.mutate} caught {len(all_errs)} issue(s)")
            return 0
        print(f"FAIL: --mutate {args.mutate} was not caught")
        return 1

    if all_errs:
        print(f"FAIL: {len(all_errs)} issue(s)")
        return 1
    print("OK: verify_506_two_block_band2.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
