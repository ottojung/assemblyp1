#!/usr/bin/env python3
"""Verifier for o3-three-block-cert51-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert51.py [--mutate]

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
NOTE = "docs/research/o3-three-block-cert51-506.md"

L = 1000
LAM = L - 1
H = 7000
SEED = 50663  # cert37/cert39 L=1000-copy base, seed 50663 (O3-50663)
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
KS = 39
STRANGER_START = 905
# centred 13/13/13 starts (relative to F indices)
STARTS = tuple(a - 13 // 2 for a in COLS)  # (94, 444, 794)
BASE = STARTS[0]
ACTUAL_DIFF = 31  # concrete differing positions O3-50663* vs O3-50663 (39 assignments)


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


def make_o3_50663_lcopy() -> str:
    """Cert37/cert39 L=1000-copy construction, seed 50663 (O3-50663 base).

    This uses random.seed/random.choices and copies Z=S[0:L] (length L=1000).
    It is distinct from the followup/cert40/cert49 lambda-copy O3c (seed 50663,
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


def make_o3_50663_star() -> tuple[str, int]:
    """O3-50663* = O3-50663 with the 39-position stranger-anchor edit at start 905.

    For st in {94,444,794} and i in {0..12}, assign
      S2[905 + st + i] := F[st+i], where F=O3-50663[0:999).
    Returns (string, number_of_positions_that_actually_differ_from_O3-50663).
    """
    base = make_o3_50663_lcopy()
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
    S, actual_diff = make_o3_50663_star()
    F = S[:LAM]
    C = Counts(S, L + 5)
    if not (len(S) == H and kS_of(H, L) == KS):
        return False, "O3-50663*: dimension/kS parameters"
    if not is_prim(S):
        return False, "O3-50663*: not primitive"
    if actual_diff != ACTUAL_DIFF:
        if MUT and actual_diff == ACTUAL_DIFF:
            return False, "O3-50663*(mut): forced diff"
        return False, f"O3-50663*: actual differing positions {actual_diff} != {ACTUAL_DIFF}"
    cF = C.pat_count([(0, F)])
    expected_cF = 2 if MUT else 1
    if cF != expected_cF:
        return False, f"O3-50663*: c(F)={cF} != expected {expected_cF}"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        expected_diffs = [col]
        if MUT:
            expected_diffs = []
        if diffs != expected_diffs:
            return False, f"O3-50663*: near-copy at {pos} diffs={diffs} != {expected_diffs}"
        cnt = C.string_count(W)
        expected_cnt = 2 if MUT else 1
        if cnt != expected_cnt:
            return False, f"O3-50663*: near-copy count at {pos} = {cnt}"
        if W[col] != LET[(LET.index(F[col]) + 1) % 4]:
            return False, f"O3-50663*: near-copy at {pos} wrong letter at variant column"
    if MUT:
        return False, "O3-50663*(mut): forced"
    if not (COLS[1] - COLS[0] >= KS and COLS[2] - COLS[1] >= KS):
        return False, "O3-50663*: variant columns not KS-spread"
    kmer_min = min(C.string_count(F[i : i + KS]) for i in range(LAM - KS + 1))
    if kmer_min < 3:
        return False, f"O3-50663*: min kS-mer count = {kmer_min} < 3"
    Pcent = centred_pattern(F)
    ccent = C.pat_count(Pcent)
    acent = C.anchors(Pcent)
    if ccent != 2 or acent != [BASE, STRANGER_START + BASE]:
        return False, f"O3-50663*: centred pattern count={ccent} anchors={acent}"
    Pcert = cert_pattern(F)
    ccert = C.pat_count(Pcert)
    acert = C.anchors(Pcert)
    if ccert != 1 or acert != [COLS[0]]:
        return False, f"O3-50663*: variant-column-start cert count={ccert} anchors={acert}"
    return True, (
        f"W: O3-50663* (L-copy O3-50663 seed 50663 + stranger edit) primitive, c(F*)=1, "
        f"{actual_diff} actual diffs, near-copies ok, min kS-mer>={kmer_min}, "
        f"centred obstruction count=2 anchors {{94,999}}, variant-column-start cert count=1 anchor {{100}} OK"
    )


def check_census() -> tuple[bool, str]:
    """Exhaustive one-per-column total-length-kS 3-block census for O3-50663*."""
    S, _ = make_o3_50663_star()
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
                        if cnt == 1:
                            certs += 1
                            expected_mask = 1 << (s1 % H)
                            if MUT and total == 2:
                                expected_mask = 0
                            if mask != expected_mask:
                                bad_anchor += 1
                        else:
                            failures += 1
                            anchors = [y for y in range(H) if (mask >> y) & 1]
                            fail_list.append((s1, b1, b2, b3, cnt, anchors))

    expected_total = math.comb(KS + 2, 5)
    if total != expected_total:
        return False, f"C: total {total} != C(kS+2,5)={expected_total}"
    # expected for O3-50663* (finite-checked in this packet)
    exp_certs = 749342
    exp_failures = 56
    if certs != exp_certs:
        if MUT and certs != exp_certs:
            pass
        return False, f"C: certs {certs} != {exp_certs}"
    if failures != exp_failures:
        return False, f"C: failures {failures} != {exp_failures}"
    if bad_anchor != 0:
        return False, f"C: bad_anchor {bad_anchor} != 0"
    # all failures count 2 and stranger-matched
    for s1, b1, b2, b3, cnt, anchors in fail_list:
        if cnt != 2:
            return False, f"C: failure ({s1},{b1},{b2},{b3}) count {cnt} != 2"
        expected_anchors = [s1 % H, (STRANGER_START + s1) % H]
        if anchors != expected_anchors:
            return False, f"C: failure ({s1},{b1},{b2},{b3}) anchors {anchors} != {expected_anchors}"
    # centred placement is among failures
    centred = (BASE, 13, 13, 13)
    if not any((s1, b1, b2, b3) == centred for s1, b1, b2, b3, _, _ in fail_list):
        return False, "C: centred placement (94,13,13,13) not among failures"
    # spot-check centred anchors/count explicitly
    S2, _ = make_o3_50663_star()
    F2 = S2[:LAM]
    C2 = Counts(S2, L + 5)
    Pcent = centred_pattern(F2)
    ccent = C2.pat_count(Pcent)
    acent = C2.anchors(Pcent)
    if ccent != 2 or acent != [BASE, STRANGER_START + BASE]:
        return False, f"C: centred explicit check count={ccent} anchors={acent}"
    return True, (
        f"C: exhaustive census total={total}=C(41,5), certs={certs}, failures={failures}, "
        f"bad_anchor={bad_anchor}; all failures count 2 with anchors {{s1,905+s1}}; "
        f"centred (94,13,13,13) among failures OK"
    )


def check_membership() -> tuple[bool, str]:
    S, _ = make_o3_50663_star()
    ok, meta = in_C506_best(S, L)
    if MUT:
        if ok:
            return False, "M(mut): forced"
        return False, "M(mut): forced fail"
    if not ok:
        return False, f"M: in_C506_best returned {ok} meta={meta}"
    if not meta.get("primitive"):
        return False, "M: not primitive"
    if meta.get("branch_vertices") != 0:
        return False, f"M: branch_vertices={meta.get('branch_vertices')} != 0"
    # distinct windows and successor walk
    T = ext(S, LAM)
    windows = [T[y : y + LAM] for y in range(H)]
    if len(set(windows)) != H:
        return False, "M: 999-windows not all distinct"
    nxt = {}
    for y in range(H):
        w = T[y : y + LAM]
        if w in nxt:
            return False, "M: duplicate window in successor map"
        nxt[w] = T[y + 1 : y + 1 + LAM]
    cur = S[:LAM]
    seen: set[str] = set()
    for _ in range(H):
        if cur in seen:
            return False, "M: successor walk repeated early"
        if cur not in nxt:
            return False, "M: successor walk left window set"
        seen.add(cur)
        cur = nxt[cur]
    if cur != S[:LAM] or len(seen) != H:
        return False, "M: successor walk did not close over all windows"
    return True, (
        f"M: all {H} length-999 windows distinct, branch_vertices=0, successor walk closes/covers, "
        f"in_C506_best=True => O3-50663* in C_506(1000) by Corollary B1 OK"
    )


def check_links() -> tuple[bool, str]:
    base = os.path.dirname(NOTE)
    text = open(NOTE, encoding="utf-8").read()
    # crude relative markdown link check
    import re
    links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    bad = []
    for link in links:
        if link.startswith("http") or link.startswith("#") or link.startswith("mailto:"):
            continue
        path = link.split("#")[0]
        if not path:
            continue
        target = os.path.normpath(os.path.join(base, path))
        if not os.path.exists(target):
            bad.append(link)
    if MUT:
        bad.append("forced")
    if bad:
        return False, f"L: bad/missing links: {bad[:5]}"
    return True, f"L: {len(links)} markdown links resolve locally OK"


def main() -> int:
    blocks = [
        ("W", check_witness),
        ("C", check_census),
        ("M", check_membership),
        ("L", check_links),
    ]
    ok_all = True
    for name, fn in blocks:
        ok, msg = fn()
        status = "OK" if ok else "FAIL"
        print(f"[{name}] {status} {msg}")
        if not ok:
            ok_all = False
    if ok_all:
        print("OK")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
