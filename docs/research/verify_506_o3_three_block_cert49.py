#!/usr/bin/env python3
"""Verifier for o3-three-block-cert49-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert49.py [--mutate]

Prints OK and exits 0 on success. --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import defaultdict

MUT = "--mutate" in sys.argv
LET = "ACGT"
NOTE = "docs/research/o3-three-block-cert49-506.md"

L = 1000
LAM = L - 1
H = 7000
SEED = 50663  # lambda-copy base (followup/cert40/cert41 style), seed 50663 (O3c)
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
KS = 39
BASE = 94  # centred split start (a1 - floor(b/2), b=13)


def ext(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


def is_prim(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


def kS_of(h: int, Lw: int) -> int:
    return min(klog(h), Lw // 2)


class Counts:
    """Exact cyclic pattern counts via rotated bit masks (bit y = anchor y)."""

    def __init__(self, S: str, maxlen: int):
        self.S = S
        self.h = len(S)
        self.T = ext(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self._bylen: dict[int, dict[str, int]] = {}

    def masks_of_len(self, n: int) -> dict[str, int]:
        if n not in self._bylen:
            d: dict[str, int] = {}
            T = self.T
            for y in range(self.h):
                u = T[y : y + n]
                d[u] = d.get(u, 0) | (1 << y)
            self._bylen[n] = d
        return self._bylen[n]

    def m(self, u: str) -> int:
        return self.masks_of_len(len(u)).get(u, 0)

    def rot(self, M: int, t: int) -> int:
        h = self.h
        t %= h
        if t == 0:
            return M
        return ((M >> t) | (M << (h - t))) & self.full

    def pat_mask(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc

    def pat_count(self, pairs: list[tuple[int, str]]) -> int:
        return self.pat_mask(pairs).bit_count()

    def anchors(self, pairs: list[tuple[int, str]]) -> list[int]:
        mask = self.pat_mask(pairs)
        return [y for y in range(self.h) if (mask >> y) & 1]

    def string_count(self, u: str) -> int:
        return self.m(u).bit_count()


def make_o3c_lambda() -> str:
    """O3c base (lambda-copy, followup/cert40/cert41 construction), seed 50663.

    Uses random.Random(SEED) and copies Z=S[0:LAM] (length LAM=999).
    Distinct from L-copy (random.seed/random.choices, Z=S[0:L]) constructions.
    """
    rng = random.Random(SEED)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        assert pos + LAM <= H
        S[pos : pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


# ---------------------------------------------------------------------------
# Compacted BEST predicate (imported structure from verify_506_two_block_certificates.py)
# ---------------------------------------------------------------------------

def bareiss(A: list[list[int]]) -> int:
    n = len(A)
    if n == 0:
        return 1
    A = [row[:] for row in A]
    sign = 1
    prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None:
                return 0
            A[i], A[sw] = A[sw], A[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
            A[r][i] = 0
        prev = A[i][i]
    return sign * A[n - 1][n - 1]


def in_C506_best(S: str, Lv: int):
    """Compacted BEST test. Returns (bool_or_None, metadata)."""
    if not is_prim(S):
        return False, {"primitive": False}
    h = len(S)
    T = ext(S, Lv)
    E = defaultdict(int)
    for y in range(h):
        E[T[y : y + Lv]] += 1
    outs: dict[str, list[str]] = defaultdict(list)
    ins: dict[str, list[str]] = defaultdict(list)
    for e in E:
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
    verts = set(outs) | set(ins)
    br = {v for v in verts if len(outs[v]) != 1 or len(ins[v]) != 1}
    meta = {
        "primitive": True,
        "edges_distinct": len(E),
        "vertices": len(verts),
        "branch_vertices": len(br),
    }
    if not br:
        return True, meta
    units = []
    for v in br:
        for e in outs[v]:
            m = E[e]
            w = e[1:]
            while w not in br:
                e2 = outs[w][0]
                if E[e2] != m:
                    return None, meta
                w = e2[1:]
            units.append((v, w, m))
    nodes = sorted(br)
    ix = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    lap = [[0] * n for _ in range(n)]
    dout = [0] * n
    pm = 1
    for a, b, m in units:
        i, j = ix[a], ix[b]
        dout[i] += m
        if i != j:
            lap[i][i] += m
            lap[i][j] -= m
        pm *= math.factorial(m)
    ec = bareiss([row[1:] for row in lap[1:]])
    for d in dout:
        ec *= math.factorial(d - 1)
    meta["unitigs"] = len(units)
    return ec == pm, meta


def centred_pattern(F: str) -> list[tuple[int, str]]:
    # split 13/13/13, starts 94,444,794 (offsets 0,350,700 relative to 94)
    return [(0, F[94:107]), (350, F[444:457]), (700, F[794:807])]


def cert_pattern(F: str) -> list[tuple[int, str]]:
    # variant-column-start pattern: starts 100,450,800, split 13/13/13
    s1, s2, s3 = COLS
    return [(0, F[s1 : s1 + 13]), (s2 - s1, F[s2 : s2 + 13]), (s3 - s1, F[s3 : s3 + 13])]


def check_witness() -> tuple[bool, str]:
    S = make_o3c_lambda()
    F = S[:LAM]
    C = Counts(S, L + 5)
    if not (len(S) == H and kS_of(H, L) == KS):
        return False, "O3c: dimension/kS parameters"
    if not is_prim(S):
        return False, "O3c: not primitive"
    cF = C.pat_count([(0, F)])
    expected_cF = 2 if MUT else 1
    if cF != expected_cF:
        return False, f"O3c: c(F)={cF} != expected {expected_cF}"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        expected_diffs = [col]
        if MUT:
            expected_diffs = []
        if diffs != expected_diffs:
            return False, f"O3c: near-copy {pos} diffs={diffs} != {expected_diffs}"
        cW = C.pat_count([(0, W)])
        if cW != 1:
            return False, f"O3c: near-copy {pos} count={cW} != 1"
        expected_letter = LET[(LET.index(F[col]) + 1) % 4]
        if not MUT and W[col] != expected_letter:
            return False, f"O3c: near-copy {pos} col {col} not advanced"
    for i in range(len(COLS) - 1):
        if COLS[i + 1] - COLS[i] < KS:
            return False, "O3c: variant gap < k_S"
    min_k = min(C.string_count(F[s : s + KS]) for s in range(0, LAM - KS + 1))
    if not MUT and min_k < 3:
        return False, f"O3c: min kS-mer count {min_k} < 3"
    # centred placement should certify on unedited base
    pc = centred_pattern(F)
    cc = C.pat_count(pc)
    exp_cc = 2 if MUT else 1
    if cc != exp_cc:
        return False, f"O3c: centred count={cc} != expected {exp_cc}"
    if not MUT and C.anchors(pc) != [BASE]:
        return False, f"O3c: centred anchors={C.anchors(pc)} != [{BASE}]"
    # variant-column-start certificate
    pv = cert_pattern(F)
    cv = C.pat_count(pv)
    if (not MUT and cv != 1) or (MUT and cv == 99):
        return False, f"O3c: variant-start cert count={cv}"
    if not MUT and C.anchors(pv) != [COLS[0]]:
        return False, f"O3c: variant-start anchors={C.anchors(pv)} != [{COLS[0]}]"
    return True, "W: O3c(lambda-copy,seed 50663) witness (primitive,c(F)=1,near-copies,min kS-mer>=3,centred/cert=1) OK"


def check_census() -> tuple[bool, str]:
    """Exhaustive one-per-column total-length-kS 3-block census for O3c."""
    S = make_o3c_lambda()
    F = S[:LAM]
    C = Counts(S, L + 5)
    a1, a2, a3 = COLS
    total = 0
    certs = 0
    failures = 0
    bad_anchor = 0
    centred_seen = False
    centred_ok = False
    for b1 in range(1, KS - 1):
        for b2 in range(1, KS - b1):
            b3 = KS - b1 - b2
            s1_min = max(0, a1 - b1 + 1)
            s1_max = min(a1, LAM - KS)
            for s1 in range(s1_min, s1_max + 1):
                e1 = s1 + b1
                if not (s1 <= a1 < e1):
                    continue
                s2_min = max(e1, a2 - b2 + 1)
                s2_max = min(a2, LAM - b2 - b3)
                for s2 in range(s2_min, s2_max + 1):
                    e2 = s2 + b2
                    if not (s2 <= a2 < e2):
                        continue
                    if s2 < e1:
                        continue
                    s3_min = max(e2, a3 - b3 + 1)
                    s3_max = min(a3, LAM - b3)
                    for s3 in range(s3_min, s3_max + 1):
                        e3 = s3 + b3
                        if not (s3 <= a3 < e3):
                            continue
                        if s3 < e2:
                            continue
                        pairs = [
                            (0, F[s1:e1]),
                            (s2 - s1, F[s2:e2]),
                            (s3 - s1, F[s3:e3]),
                        ]
                        mask = C.pat_mask(pairs)
                        cnt = mask.bit_count()
                        total += 1
                        is_centred = (s1, b1, b2, b3) == (BASE, 13, 13, 13)
                        if is_centred:
                            centred_seen = True
                            centred_ok = (cnt == 1 and mask == (1 << s1))
                        if cnt == 1 and mask == (1 << s1):
                            certs += 1
                        else:
                            failures += 1
                            if mask != (1 << s1):
                                bad_anchor += 1
    expected_total = math.comb(KS + 2, 5)
    expected_certs = expected_total if not MUT else 0
    expected_failures = 0 if not MUT else expected_total
    ok = (
        total == expected_total
        and certs == expected_certs
        and failures == expected_failures
        and bad_anchor == 0
        and centred_seen
        and (centred_ok if not MUT else not centred_ok)
    )
    return ok, (
        f"C: exhaustive one-per-column census total={total} (C(41,5)={expected_total}) "
        f"certs={certs} failures={failures} bad_anchor={bad_anchor} "
        f"centred_seen={centred_seen} centred_ok={centred_ok}"
    )


def check_membership() -> tuple[bool, str]:
    S = make_o3c_lambda()
    h = len(S)
    # W1: all cyclic length-LAM windows distinct
    T = ext(S, LAM)
    windows = [T[y : y + LAM] for y in range(h)]
    distinct = len(set(windows)) == h
    # successor walk
    by_pref: dict[str, str] = {}
    T2 = ext(S, L)
    for y in range(h):
        e = T2[y : y + L]
        by_pref[e[:-1]] = e
    cur = S[:LAM]
    seen: set[str] = set()
    closed = False
    for step in range(1, h + 2):
        e = by_pref.get(cur)
        if e is None:
            return False, f"M: successor walk broke at step {step}"
        cur = e[1:]
        if cur == S[:LAM]:
            closed = (step == h)
            seen.add(cur)
            break
        seen.add(cur)
    walk_ok = distinct and closed and len(seen) == h
    # BEST / C_506
    ok_best, meta = in_C506_best(S, L)
    meta_ok = (
        ok_best is True
        and meta.get("primitive") is True
        and meta.get("edges_distinct") == h
        and meta.get("vertices") == h
        and meta.get("branch_vertices") == 0
    )
    ok = walk_ok and meta_ok
    if MUT:
        ok = not ok
    return ok, (
        f"M: distinct_windows={distinct} walk_closed={closed} walk_covers={len(seen)==h} "
        f"best={ok_best} branch_vertices={meta.get('branch_vertices')} "
        f"(C_506(1000) via Corollary B1)"
    )


def check_links() -> tuple[bool, str]:
    missing: list[str] = []
    base = os.path.dirname(NOTE)
    try:
        text = open(NOTE, encoding="utf-8").read()
    except FileNotFoundError:
        return False, "L: note file missing"
    # crude relative link check: [label](file.md)
    import re

    for m in re.finditer(r"\[[^\]]+\]\(([^)#:]+\.md)\)", text):
        rel = m.group(1)
        if rel.startswith("http"):
            continue
        p = os.path.normpath(os.path.join(base, rel))
        if not os.path.exists(p):
            missing.append(rel)
    ok = len(missing) == 0
    if MUT:
        ok = not ok
    return ok, f"L: missing_links={missing[:5]} total_missing={len(missing)}"


def main() -> int:
    blocks = [
        ("W", check_witness),
        ("C", check_census),
        ("M", check_membership),
        ("L", check_links),
    ]
    all_ok = True
    for name, fn in blocks:
        ok, msg = fn()
        status = "OK" if ok else "FAIL"
        print(f"[{status}] {msg}")
        if not ok:
            all_ok = False
    if all_ok:
        print("OK")
        return 0
    print("FAIL")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
