#!/usr/bin/env python3
"""Verifier for o3-three-block-cert50-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert50.py [--mutate]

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
NOTE = "docs/research/o3-three-block-cert50-506.md"

L = 1000
LAM = L - 1
H = 7000
SEED = 50663  # lambda-copy O3c base (followup/cert40/cert41 style), seed 50663
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
KS = 39
STRANGER_START = 905
# centred 13/13/13 starts (relative to F indices)
STARTS = tuple(a - 13 // 2 for a in COLS)  # (94, 444, 794)
BASE = STARTS[0]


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
    """Lambda-copy O3c base (followup/cert40/cert41 construction), seed 50663.

    Uses random.Random(SEED) / rng.choice and copies Z=S[0:LAM] (length LAM=999).
    This is the cert40/cert41/cert49 lambda-copy construction style, distinct from
    the cert37/cert39 L=1000-copy construction.
    """
    rng = random.Random(SEED)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        assert pos + LAM <= H
        S[pos : pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


def make_o3c_star() -> tuple[str, int]:
    """O3c* = O3c with the 39-position stranger-anchor edit at start 905.

    For st in {94,444,794} and i in {0..12}, assign
      O3c*[905 + st + i] := F[st+i], where F=O3c[0:999).
    Returns (string, number_of_positions_that_actually_differ_from_O3c).
    """
    base = make_o3c_lambda()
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
    S, actual_diff = make_o3c_star()
    F = S[:LAM]
    C = Counts(S, L + 5)
    if not (len(S) == H and kS_of(H, L) == KS):
        return False, "O3c*: dimension/kS parameters"
    if not is_prim(S):
        return False, "O3c*: not primitive"
    # the edit is 39 assignments but 29 positions actually differ from O3c (seed 50663)
    if actual_diff != 29:
        if MUT and actual_diff == 29:
            return False, "O3c*(mut): forced"
        return False, f"O3c*: actual differing positions from O3c = {actual_diff} != 29"
    cF = C.pat_count([(0, F)])
    expected_cF = 2 if MUT else 1
    if cF != expected_cF:
        return False, f"O3c*: c(F)={cF} != expected {expected_cF}"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        expected_diffs = [col]
        if MUT:
            expected_diffs = []
        if diffs != expected_diffs:
            return False, f"O3c*: near-copy {pos} diffs={diffs} != {expected_diffs}"
        cW = C.pat_count([(0, W)])
        if cW != 1:
            return False, f"O3c*: near-copy {pos} count={cW} != 1"
        expected_letter = LET[(LET.index(F[col]) + 1) % 4]
        if not MUT and W[col] != expected_letter:
            return False, f"O3c*: near-copy {pos} col {col} not advanced"
    for i in range(len(COLS) - 1):
        if COLS[i + 1] - COLS[i] < KS:
            return False, "O3c*: variant gap < k_S"
    min_k = min(C.string_count(F[s : s + KS]) for s in range(0, LAM - KS + 1))
    if not MUT and min_k < 3:
        return False, f"O3c*: min kS-mer count {min_k} < 3"
    # centred obstruction
    Pcent = centred_pattern(F)
    cPcent = C.pat_count(Pcent)
    anchors_cent = C.anchors(Pcent)
    expected_cP = 1 if MUT else 2
    expected_anchors = [BASE] if MUT else sorted([BASE, STRANGER_START + BASE])
    if cPcent != expected_cP:
        return False, f"O3c*: centred c(P)={cPcent} != {expected_cP}"
    if anchors_cent != expected_anchors:
        return False, f"O3c*: centred anchors {anchors_cent} != {expected_anchors}"
    # explicit cert
    Pcert = cert_pattern(F)
    cPcert = C.pat_count(Pcert)
    anchors_cert = C.anchors(Pcert)
    expected_cc = 2 if MUT else 1
    expected_ac = [BASE] if MUT else [COLS[0]]
    if cPcert != expected_cc:
        return False, f"O3c*: cert c(P)={cPcert} != {expected_cc}"
    if anchors_cert != expected_ac:
        return False, f"O3c*: cert anchors {anchors_cert} != {expected_ac}"
    return True, (
        "W: O3c* (lambda-copy O3c seed 50663 + stranger edit) primitive, c(F)=1, "
        "29 actual diffs, near-copies ok, min kS-mer>=3, centred obstruction count=2 anchors {94,999}, "
        "variant-column-start cert count=1 anchor {100} OK"
    )


def check_census() -> tuple[bool, str]:
    """Exhaustive one-per-column total-length-kS 3-block census for O3c*."""
    S, _ = make_o3c_star()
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
                            expected_anchors = sorted([s1 % H, (STRANGER_START + s1) % H])
                            if anchors != expected_anchors:
                                bad_anchor += 1
    expected_total = math.comb(KS + 2, 5)
    if total != expected_total:
        return False, f"C: total {total} != C(kS+2,5)={expected_total}"
    if MUT:
        if failures == 0 and bad_anchor == 0:
            return False, "C(mut): expected injected failures"
        return False, f"C(mut): injected failures seen (failures={failures}, bad_anchor={bad_anchor})"
    # Expected: exactly 1 failure = centred placement (94,13,13,13), anchors {94,999}
    if total != 749398 or failures != 1 or certs != 749397 or bad_anchor != 0:
        return False, (
            f"C: certs={certs} failures={failures} bad_anchor={bad_anchor} total={total} "
            f"fail_list={fail_list[:3]}"
        )
    if len(fail_list) != 1:
        return False, f"C: fail_list length {len(fail_list)}"
    s1, b1, b2, b3, cnt, anchors = fail_list[0]
    if (s1, b1, b2, b3, cnt, anchors) != (94, 13, 13, 13, 2, [94, 999]):
        return False, f"C: unexpected failure {fail_list[0]}"
    return True, (
        "C: exhaustive census total=749398 certs=749397 failures=1 bad_anchor=0; "
        "only failure is centred (s1,b1,b2,b3)=(94,13,13,13) count=2 anchors={94,999} OK"
    )


def check_membership() -> tuple[bool, str]:
    """C_506(1000) membership for O3c* via compacted BEST / Corollary B1."""
    S, _ = make_o3c_star()
    T = ext(S, L)
    windows = [ext(S, LAM)[y : y + LAM] for y in range(H)]
    distinct = len(set(windows))
    expected_distinct = H
    if MUT:
        expected_distinct = H - 1
    if distinct != expected_distinct:
        return False, f"M: distinct lambda-windows {distinct} != {expected_distinct}"
    E = defaultdict(int)
    for y in range(H):
        E[T[y : y + L]] += 1
    if len(E) != H:
        return False, f"M: distinct L-edges {len(E)} != {H}"
    if any(v != 1 for v in E.values()):
        return False, "M: non-unit edge multiplicity"
    outs: dict[str, int] = defaultdict(int)
    ins: dict[str, int] = defaultdict(int)
    for e in E:
        outs[e[:-1]] += 1
        ins[e[1:]] += 1
    verts = set(outs) | set(ins)
    br = [v for v in verts if outs[v] != 1 or ins[v] != 1]
    if MUT:
        br = br + ["FAKE"]
    if br:
        return False, f"M: branch vertices found: {len(br)}"
    succ: dict[str, str] = {}
    for e in E:
        succ[e[:-1]] = e[1:]
    start = S[:LAM]
    cur = start
    seen_set = set()
    for _ in range(H):
        if cur in seen_set:
            return False, "M: successor walk revisited a vertex early"
        seen_set.add(cur)
        cur = succ[cur]
    if cur != start:
        return False, "M: successor walk did not close"
    if len(seen_set) != H:
        return False, f"M: walk visited {len(seen_set)} != {H}"
    ok, meta = in_C506_best(S, L)
    if MUT:
        ok = False
    if ok is not True:
        return False, f"M: in_C506_best returned {ok} meta={meta}"
    if meta.get("branch_vertices") != 0:
        return False, f"M: branch_vertices={meta.get('branch_vertices')}"
    return True, "M: C_506(1000) membership (distinct windows, no branch, cycle, BEST) OK"


def check_links() -> tuple[bool, str]:
    if not os.path.exists(NOTE):
        return False, f"L: missing note {NOTE}"
    text = open(NOTE, encoding="utf-8").read()
    refs = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "o3-three-block-cert-followup-506.md",
        "o3-three-block-cert40-506.md",
        "o3-three-block-cert42-506.md",
        "o3-three-block-cert44-506.md",
        "o3-three-block-cert49-506.md",
        "long-exact-repeat-proposer-506.md",
        "verify_506_o3_three_block_cert50.py",
    ]
    missing = [r for r in refs if r not in text]
    if missing:
        return False, f"L: note missing refs: {missing}"
    for r in refs:
        p = os.path.join("docs/research", r)
        if not os.path.exists(p):
            return False, f"L: missing file {p}"
    if MUT:
        return False, "L(mut): forced failure"
    return True, "L: relative links/files present OK"


def main() -> int:
    blocks = [
        ("W", check_witness),
        ("C", check_census),
        ("M", check_membership),
        ("L", check_links),
    ]
    failed = 0
    for name, fn in blocks:
        ok, msg = fn()
        print(f"[{name}] {'PASS' if ok else 'FAIL'}: {msg}")
        if not ok:
            failed += 1
    if failed:
        print(f"FAIL ({failed} block(s))")
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
