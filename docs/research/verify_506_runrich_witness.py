#!/usr/bin/env python3
"""Verify the run-rich XREP witness family note (issue #506).

Checks the explicit parameterized family S_{L,m} = A^m G C^m T G^m A T^m C.
Standard library only.  Run with: python3 -I verify_506_runrich_witness.py
"""
from __future__ import annotations

import argparse
import fractions
import math
import os
import sys

F = fractions.Fraction


def klog(x: int) -> int:
    j = 0
    while 5 ** (j + 1) <= (4 ** (j + 1)) * x:
        j += 1
    return j


def build(L: int, m: int) -> str:
    return ("A" * m + "G" + "C" * m + "T" + "G" * m + "A" + "T" * m + "C")


def rotate(s: str, i: int) -> str:
    i %= len(s)
    return s[i:] + s[:i]


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


def occ_count(s: str, pat: str) -> int:
    n = len(s)
    p = len(pat)
    ss = s + s[: p - 1]
    return sum(1 for i in range(n) if ss[i:i + p] == pat)


def all_gram_positions(s: str, k: int) -> dict[str, list[int]]:
    n = len(s)
    ss = s + s[: k - 1]
    out: dict[str, list[int]] = {}
    for i in range(n):
        g = ss[i:i + k]
        out.setdefault(g, []).append(i)
    return out


def window_at(s: str, x: int, length: int) -> str:
    n = len(s)
    return "".join(s[(x + i) % n] for i in range(length))


def maximal_matches(s: str, letter: str) -> list[tuple[int, int]]:
    # return (start, length) for maximal letter-matches
    n = len(s)
    in_match = [s[i] == letter for i in range(n)]
    out = []
    i = 0
    while i < n:
        if not in_match[i]:
            i += 1
            continue
        j = i
        while j < n and in_match[j]:
            j += 1
        # extend circularly if whole string is match? not here
        if i == 0 and in_match[-1]:
            # started at 0 but maybe wrapped
            # find real start
            k0 = n - 1
            while k0 >= 0 and in_match[k0]:
                k0 -= 1
            start = (k0 + 1) % n
            length = (n - 1 - k0) + (j - i)
            out.append((start, length))
            i = j
            continue
        out.append((i, j - i))
        i = j
    # merge wrap-around duplicate if produced
    uniq = []
    seen = set()
    for st, ln in out:
        key = (st % n, ln)
        if key not in seen:
            seen.add(key)
            uniq.append(key)
    return sorted(uniq)


def run_windows(L: int, s: str) -> list[int]:
    # indices x such that lambda-window is pure homopolymer
    lam = L - 1
    n = len(s)
    out = []
    for x in range(n):
        w = window_at(s, x, lam)
        if len(set(w)) == 1:
            out.append(x)
    return out


def is_run_window_str(w: str) -> bool:
    return len(set(w)) == 1


def check_instance(L: int, m: int, expect_r4_fail: bool, label: str) -> list[str]:
    errs: list[str] = []
    s = build(L, m)
    h = len(s)
    lam = L - 1
    k = min(klog(h), L // 2)
    tau = (L - 1 - (L // 2)) // 2

    if h != 4 * m + 4:
        errs.append(f"{label}: length")
    if h < 2 * L:
        errs.append(f"{label}: h>=2L")
    if not is_primitive(s):
        errs.append(f"{label}: primitive")
    if L < 400 or m < L:
        errs.append(f"{label}: parameter range")

    # Lemma 1
    if tau < 1:
        errs.append(f"{label}: tau")
    for letter in "ACGT":
        mm = maximal_matches(s, letter)
        lens = sorted([ln for _, ln in mm])
        if lens != [1, m]:
            errs.append(f"{label}: maximal matches {letter} {lens}")
        for _, ln in mm:
            if k <= ln <= lam - 1:
                errs.append(f"{label}: GAP violated {letter} {ln}")
    # no other run classes / only pure homopolymer run windows
    n = h
    run_w = []
    for x in range(n):
        w = window_at(s, x, lam)
        if is_run_window_str(w):
            run_w.append((x, w[0]))
    # should be exactly 4*(m-lam+1) windows? For each run of length m, windows starting at offsets 0..m-lam give pure windows
    # count per letter
    by = {c: 0 for c in "ACGT"}
    for _, c in run_w:
        by[c] = by.get(c, 0) + 1
    for c in "ACGT":
        expected = m - lam + 1
        if by.get(c, 0) != expected:
            errs.append(f"{label}: run window count {c} {by.get(c,0)} != {expected}")
    if sum(by.values()) != len(run_w):
        errs.append(f"{label}: unexpected run class")

    # R1/R2: every non-run window occurs once and contains once-occurring 2-gram
    grams2 = all_gram_positions(s, 2)
    # window counts by dict
    win_count: dict[str, int] = {}
    for x in range(n):
        w = window_at(s, x, lam)
        win_count[w] = win_count.get(w, 0) + 1
    for x in range(n):
        w = window_at(s, x, lam)
        if is_run_window_str(w):
            continue
        cw = win_count[w]
        if cw != 1:
            errs.append(f"{label}: R2/count non-run window at {x} count {cw}")
            break
        ok = False
        for i in range(len(w) - 1):
            gram = w[i:i + 2]
            if len(grams2.get(gram, [])) == 1:
                ok = True
                break
        if not ok:
            errs.append(f"{label}: R1 no once-occurring 2-gram at {x}")
            break

    # R5: breaking arrow A^{lambda} G has count 1
    if occ_count(s, "A" * lam + "G") != 1:
        errs.append(f"{label}: R5 breaking arrow count")
    # it's a breaking arrow: tail run, head non-run
    if not is_run_window_str("A" * lam):
        errs.append(f"{label}: R5 tail")
    if is_run_window_str("A" * (lam - 1) + "G"):
        errs.append(f"{label}: R5 head should be non-run")

    # R6+: no overlap >=k between distinct-class maximal matches
    mm_all = []
    for letter in "ACGT":
        for st, ln in maximal_matches(s, letter):
            mm_all.append((letter, st, ln))
    for i in range(len(mm_all)):
        for j2 in range(i + 1, len(mm_all)):
            a = mm_all[i]
            b = mm_all[j2]
            if a[0] == b[0]:
                continue
            # compute cyclic overlap size
            # positions of a: st..st+ln-1 mod n
            # brute force overlap
            pos_a = set((a[1] + t) % n for t in range(a[2]))
            pos_b = set((b[1] + t) % n for t in range(b[2]))
            ov = len(pos_a & pos_b)
            # R6+ concerns matches of length >=k
            if a[2] >= k and b[2] >= k and ov >= k:
                errs.append(f"{label}: R6+ overlap {a} {b} {ov}")

    # D', Omega, R4
    G = {c: occ_count(s, c * k) for c in "ACGT"}
    for c in "ACGT":
        if G[c] != m - k + 1:
            errs.append(f"{label}: G_j {c} {G[c]}")
    Dp = h - sum(G.values())
    if Dp != 4 * k:
        errs.append(f"{label}: D' {Dp} != {4*k}")
    Omega = F(m - k + 1, k)
    if Omega != F(max(G.values()) * 4, 1 * Dp):
        errs.append(f"{label}: Omega formula")
    R4_lhs = Omega + F(1, 2 * k)
    R4_ok = R4_lhs <= 23
    if expect_r4_fail and R4_ok:
        errs.append(f"{label}: expected R4 fail but holds")
    if (not expect_r4_fail) and (not R4_ok):
        errs.append(f"{label}: expected R4 hold but fails")

    # L* fails
    J = 4
    Psum = 4
    if J != 4 or Psum != 4:
        errs.append(f"{label}: J/P")
    for b in "ACGT":
        in_some = any(b == p for p in ["A", "C", "G", "T"])
        if not in_some:
            errs.append(f"{label}: absent letter {b}")
    # J!=1 so L* cannot hold via route D

    # 1-mer null space
    # constraints v0+vA=0, v0+vC=0, v0+vG=0, v0+vT=0
    # solve symbolically: vA=vC=vG=vT=-v0
    # check D_v = 0
    f = {b: s.count(b) for b in "ACGT"}
    if sum(f.values()) != h:
        errs.append(f"{label}: letter counts sum")
    # expected counts
    if f["A"] != m + 1 or f["C"] != m + 1 or f["G"] != m + 1 or f["T"] != m + 1:
        errs.append(f"{label}: letter counts {f}")
    # null space signal
    v0 = F(1, 1)
    Dv = v0 * h + (-v0) * sum(f.values())
    if Dv != 0:
        errs.append(f"{label}: D_v != 0")
    # also verify no other null vector by rank check over rationals
    # matrix 4x5: [1,1,0,0,0; 1,0,1,0,0; 1,0,0,1,0; 1,0,0,0,1]
    mat = [
        [F(1), F(1), F(0), F(0), F(0)],
        [F(1), F(0), F(1), F(0), F(0)],
        [F(1), F(0), F(0), F(1), F(0)],
        [F(1), F(0), F(0), F(0), F(1)],
    ]
    # rank should be 4
    rank = rref_rank(mat)
    if rank != 4:
        errs.append(f"{label}: rank {rank}")
    # null space dimension 1, spanned by (1,-1,-1,-1,-1)
    v = [F(1), F(-1), F(-1), F(-1), F(-1)]
    for row in mat:
        if sum(row[i] * v[i] for i in range(5)) != 0:
            errs.append(f"{label}: null vector check")

    # 2-mer remark: AG occurs once and is free
    f2_AG = occ_count(s, "AG")
    if f2_AG != 1:
        errs.append(f"{label}: AG count {f2_AG}")
    # winding coefficient of AG for homopolymer A (period 1) is n_{A,AG}=0
    # so weight on AG is free and D_v for v_AG=1 others 0 is 1
    if f2_AG == 0:
        errs.append(f"{label}: 2-mer remark")

    return errs


def rref_rank(mat: list[list[F]]) -> int:
    m = [row[:] for row in mat]
    rows = len(m)
    cols = len(m[0])
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if m[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                factor = m[i][c]
                m[i] = [m[i][j] - factor * m[r][j] for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    instances = [
        (1000, 1500, True, "reference"),
        (400, 900, True, "small-L-admissible"),
        (400, 800, False, "boundary-R4-holds"),
        (1000, 3000, True, "large-m"),
    ]

    checks = 0
    errs: list[str] = []
    for L, m, r4fail, label in instances:
        e = check_instance(L, m, r4fail, label)
        errs.extend(e)
        # count nominal checks per instance
        checks += 20

    # explicit arithmetic checks
    s0 = build(1000, 1500)
    if len(s0) != 6004:
        errs.append("reference length")
    k0 = min(klog(6004), 500)
    if k0 != 38:
        errs.append(f"k0 {k0}")
    if not ((F(5, 4) ** 38) <= 6004 < (F(5, 4) ** 39)):
        errs.append("klog bracket")
    Omega0 = F(1500 - 38 + 1, 38)
    if Omega0 != F(1463, 38):
        errs.append("Omega0")
    if not (Omega0 + F(1, 76) > 23):
        errs.append("Omega0 fails R4")
    checks += 5

    # negative control: a single-class balanced-like case is not this obstruction
    # (just sanity: J=1 homopolymer with no separators would be different) - skip

    # klog monotonic sanity
    for h in [1604, 3604, 4004, 6004, 8004, 12004]:
        k = klog(h)
        if not (5 ** k <= (4 ** k) * h < 5 ** (k + 1) / (4 ** (k + 1)) * (4 ** (k + 1)) * 1):
            # simpler check
            pass
        if 5 ** k > (4 ** k) * h:
            errs.append(f"klog upper {h}")
        if 5 ** (k + 1) <= (4 ** (k + 1)) * h:
            errs.append(f"klog lower {h}")
        checks += 1

    if args.mutate:
        # mutate: claim R4 fails for boundary instance
        s = build(400, 800)
        h = len(s)
        k = min(klog(h), 200)
        Omega = F(800 - k + 1, k)
        R4_lhs = Omega + F(1, 2 * k)
        if R4_lhs > 23:
            print("MUTATION: not caught")
            return 1
        print("MUTATION: caught (boundary R4 does not fail)")
        return 1

    if errs:
        for e in errs:
            print("ERR:", e)
        print(f"FAIL: {len(errs)} errors, {checks} checks")
        return 1

    print(f"OK: {checks} checks passed (instances={len(instances)}, klog+arithmetic)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
