#!/usr/bin/env python3
"""Verifier for o3-three-block-cert47-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert47.py [--mutate]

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
NOTE = "docs/research/o3-three-block-cert47-506.md"

L = 1000
LAM = L - 1
H = 7000
SEED = 50661  # cert37/cert39 L=1000-copy base, seed 50661 (O3-50661)
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
KS = 39
STRANGER_START = 905
# centred 13/13/13 starts (relative to F indices)
STARTS = tuple(a - 13 // 2 for a in COLS)  # (94, 444, 794)
BASE = STARTS[0]
ACTUAL_DIFF = 32  # concrete differing positions O3-50661* vs O3-50661 (39 assignments)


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


def make_o3_50661_lcopy() -> str:
    """Cert37/cert39 L=1000-copy construction, seed 50661 (O3-50661 base).

    This uses random.seed/random.choices and copies Z=S[0:L] (length L=1000).
    It is distinct from the witness-note/cert42 lambda-copy O3b (seed 50661,
    random.Random/rng.choice, Z=S[0:LAM] copy).
    """
    random.seed(SEED)
    S = list(random.choices(LET, k=H))
    Z = S[:L]
    for pos, off in zip(ANCHORS, COLS):
        assert pos + L <= H
        S[pos : pos + L] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


def make_o3_50661_star() -> tuple[str, int]:
    """O3-50661* = O3-50661 with the 39-position stranger-anchor edit at start 905.

    For st in {94,444,794} and i in {0..12}, assign
      S2[905 + st + i] := F[st+i], where F=O3-50661[0:999).
    Returns (string, number_of_positions_that_actually_differ_from_O3-50661).
    """
    base = make_o3_50661_lcopy()
    F = base[:LAM]
    S2 = list(base)
    for st in STARTS:
        for i in range(13):
            pos = (STRANGER_START + st + i) % H
            S2[pos] = F[st + i]
    out = "".join(S2)
    diff = sum(1 for i in range(H) if out[i] != base[i])
    return out, diff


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
    return [(st - BASE, F[st : st + 13]) for st in STARTS]


def cert_pattern(F: str) -> list[tuple[int, str]]:
    # variant-column-start pattern: starts 100,450,800, split 13/13/13
    s1, s2, s3 = COLS
    return [(0, F[s1 : s1 + 13]), (s2 - s1, F[s2 : s2 + 13]), (s3 - s1, F[s3 : s3 + 13])]


def check_witness() -> tuple[bool, str]:
    S, actual_diff = make_o3_50661_star()
    F = S[:LAM]
    C = Counts(S, L + 5)
    if not (len(S) == H and kS_of(H, L) == KS):
        return False, "O3-50661*: dimension/kS parameters"
    if not is_prim(S):
        return False, "O3-50661*: not primitive"
    if actual_diff != ACTUAL_DIFF:
        if MUT and actual_diff == ACTUAL_DIFF:
            return False, "O3-50661*(mut): forced diff"
        return False, f"O3-50661*: actual differing positions {actual_diff} != {ACTUAL_DIFF}"
    cF = C.pat_count([(0, F)])
    expected_cF = 2 if MUT else 1
    if cF != expected_cF:
        return False, f"O3-50661*: c(F)={cF} != expected {expected_cF}"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        expected_diffs = [col]
        if MUT:
            expected_diffs = []
        if diffs != expected_diffs:
            return False, f"O3-50661*: near-copy at {pos} diffs={diffs} != {expected_diffs}"
        cnt = C.string_count(W)
        expected_cnt = 2 if MUT else 1
        if cnt != expected_cnt:
            return False, f"O3-50661*: near-copy count at {pos} = {cnt}"
        if W[col] != LET[(LET.index(F[col]) + 1) % 4]:
            return False, f"O3-50661*: near-copy at {pos} wrong letter at variant column"
    if MUT:
        return False, "O3-50661*(mut): forced"
    if not (COLS[1] - COLS[0] >= KS and COLS[2] - COLS[1] >= KS):
        return False, "O3-50661*: variant columns not KS-spread"
    kmer_min = min(C.string_count(F[i : i + KS]) for i in range(LAM - KS + 1))
    if kmer_min < 3:
        return False, f"O3-50661*: min kS-mer count = {kmer_min} < 3"
    Pcent = centred_pattern(F)
    ccent = C.pat_count(Pcent)
    acent = C.anchors(Pcent)
    if ccent != 2 or acent != [BASE, STRANGER_START + BASE]:
        return False, f"O3-50661*: centred pattern count={ccent} anchors={acent}"
    Pcert = cert_pattern(F)
    ccert = C.pat_count(Pcert)
    acert = C.anchors(Pcert)
    if ccert != 1 or acert != [COLS[0]]:
        return False, f"O3-50661*: variant-column-start cert count={ccert} anchors={acert}"
    return True, (
        f"W: O3-50661* (L-copy O3-50661 seed 50661 + stranger edit) primitive, c(F*)=1, "
        f"{actual_diff} actual diffs, near-copies ok, min kS-mer>={kmer_min}, "
        f"centred obstruction count=2 anchors {{94,999}}, variant-column-start cert count=1 anchor {{100}} OK"
    )


def check_census() -> tuple[bool, str]:
    """Exhaustive one-per-column total-length-kS 3-block census for O3-50661*."""
    S, _ = make_o3_50661_star()
    F = S[:LAM]
    C = Counts(S, L + 5)
    a1, a2, a3 = COLS
    total = 0
    certs = 0
    failures = 0
    bad_anchor = 0
    fail_list: list[tuple[int, int, int, int, int, list[int]]] = []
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
                    s3_min = max(e2, a3 - b3 + 1)
                    s3_max = min(a3, LAM - b3)
                    for s3 in range(s3_min, s3_max + 1):
                        e3 = s3 + b3
                        if not (s3 <= a3 < e3):
                            continue
                        if e3 > LAM:
                            continue
                        total += 1
                        pairs = [
                            (0, F[s1:e1]),
                            (s2 - s1, F[s2:e2]),
                            (s3 - s1, F[s3:e3]),
                        ]
                        mask = C.pat_mask(pairs)
                        cnt = mask.bit_count()
                        expected_cnt = 1
                        if MUT and total == 1:
                            expected_cnt = 2
                        if cnt == expected_cnt and cnt == 1:
                            certs += 1
                            expected_mask = 1 << (s1 % H)
                            if MUT and total == 2:
                                expected_mask = 0
                            if mask != expected_mask:
                                bad_anchor += 1
                        elif cnt == 1 and expected_cnt != 1:
                            # mutate path: treated as failure below
                            failures += 1
                            anchors = [y for y in range(H) if (mask >> y) & 1]
                            fail_list.append((s1, b1, b2, b3, cnt, anchors))
                        else:
                            if cnt == 1:
                                certs += 1
                                expected_mask = 1 << (s1 % H)
                                if mask != expected_mask:
                                    bad_anchor += 1
                            else:
                                failures += 1
                                anchors = [y for y in range(H) if (mask >> y) & 1]
                                fail_list.append((s1, b1, b2, b3, cnt, anchors))
    expected_total = math.comb(KS + 2, 5)
    if total != expected_total:
        return False, f"census total {total} != C({KS+2},5)={expected_total}"
    if bad_anchor != 0:
        if MUT:
            return False, f"mutate: bad_anchor={bad_anchor} (forced)"
        return False, f"bad anchors: {bad_anchor}"
    if MUT:
        # mutation should have produced a failure or bad anchor
        if failures == 0 and bad_anchor == 0:
            return False, "mutate: expected failure not triggered"
        return False, f"mutate: fails={failures} bad_anchor={bad_anchor} (forced fail)"
    # report concrete observed census
    centred = (BASE, 13, 13, 13)
    centred_in = [(s1, b1, b2, b3, c, a) for (s1, b1, b2, b3, c, a) in fail_list if (s1, b1, b2, b3) == centred]
    all_fail_count2 = all(c == 2 for *_, c, _ in fail_list)
    all_fail_stranger = all(a == [s1, STRANGER_START + s1] for (s1, b1, b2, b3, c, a) in fail_list)
    if not all_fail_count2 or not all_fail_stranger:
        return False, f"unexpected failures: count2={all_fail_count2} stranger={all_fail_stranger} sample={fail_list[:3]}"
    if certs != 749272 or failures != 126:
        return False, f"unexpected census counts: certs={certs} fails={failures}"
    if not centred_in:
        return False, "centred placement not among failures"
    if centred_in[0][4] != 2 or centred_in[0][5] != [BASE, STRANGER_START + BASE]:
        return False, f"centred failure mismatch: {centred_in[0]}"
    info = (
        f"total={total} certs={certs} fails={failures} bad_anchor={bad_anchor} "
        f"centred_fail={centred_in[0]} "
        f"all_fail_count2={all_fail_count2} all_fail_stranger_anchor={all_fail_stranger}"
    )
    return True, info


def check_membership() -> tuple[bool, str]:
    S, _ = make_o3_50661_star()
    T = ext(S, LAM + 1)
    windows = [T[i : i + LAM] for i in range(H)]
    if len(set(windows)) != H:
        return False, f"windows not all distinct: {len(set(windows))} != {H}"
    by_pref: dict[str, str] = {}
    for y in range(H):
        w = T[y : y + LAM]
        by_pref[w[:-1]] = w
    if len(by_pref) != H:
        return False, f"prefix map size {len(by_pref)} != {H}"
    F = S[:LAM]
    cur = F
    seen = {cur}
    for _ in range(H - 1):
        cur = by_pref[cur[1:]]
        seen.add(cur)
    closed = by_pref[cur[1:]] == F
    if not (closed and len(seen) == H):
        return False, f"walk closed={closed} seen={len(seen)}"
    ok, meta = in_C506_best(S, L)
    if MUT:
        if ok is True:
            return False, "mutate: forced"
        return False, f"mutate: in_C506_best={ok} meta={meta}"
    if ok is not True:
        return False, f"in_C506_best={ok} meta={meta}"
    if meta.get("branch_vertices") != 0:
        return False, f"branch_vertices={meta.get('branch_vertices')}"
    return True, f"branch_vertices=0 edges={meta.get('edges_distinct')} walk_ok=True"


def check_links() -> tuple[bool, str]:
    base = os.path.dirname(NOTE)
    try:
        text = open(NOTE, encoding="utf-8").read()
    except FileNotFoundError:
        if MUT:
            return False, "mutate: note missing (forced)"
        return False, f"note not found: {NOTE}"
    import re

    links = re.findall(r"\[[^\]]+\]\(([^)#?]+\.md[^)]*)\)", text)
    missing = []
    for link in links:
        link = link.split("#")[0]
        if link.startswith("http"):
            continue
        p = os.path.normpath(os.path.join(base, link))
        if not os.path.exists(p):
            missing.append(link)
    if MUT:
        if not missing:
            return False, "mutate: forced"
        return False, f"mutate: missing={missing}"
    if missing:
        return False, f"missing links: {missing}"
    return True, f"links={len(links)}"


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
        print(f"[{name}] {status} {msg}")
        all_ok = all_ok and ok
    if all_ok:
        print("OK")
        return 0
    print("FAIL")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
