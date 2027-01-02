#!/usr/bin/env python3
"""Verifier for o3-three-block-cert40-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert40.py [--mutate]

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
NOTE = "docs/research/o3-three-block-cert40-506.md"

L = 1000
LAM = L - 1
H = 7000
SEED = 50661
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
STRANGER_START = 905
KS = 39
STARTS = tuple(a - 6 for a in COLS)  # 94,444,794 (b=13, floor(b/2)=6)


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

    def string_count(self, u: str) -> int:
        return self.m(u).bit_count()


def make_o3a() -> str:
    """O3a base (followup verifier definition): copy first LAM letters."""
    rng = random.Random(SEED)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        S[pos : pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


def make_o3a_star() -> str:
    """O3a* (followup): 26 deterministic edits to O3a base."""
    S = make_o3a()
    F = S[:LAM]
    S2 = list(S)
    for st in STARTS:
        for i in range(13):
            pos = (STRANGER_START + st + i) % H
            S2[pos] = F[st + i]
    return "".join(S2)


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


def check_witness(name: str, S: str) -> tuple[bool, str]:
    F = S[:LAM]
    C = Counts(S, L + 5)
    if not (len(S) == H and kS_of(H, L) == KS):
        return False, f"{name}: dimension/kS parameters"
    if not is_prim(S):
        return False, f"{name}: not primitive"
    cF = C.pat_count([(0, F)])
    expected_cF = 2 if MUT else 1
    if cF != expected_cF:
        return False, f"{name}: c(F)={cF} != expected {expected_cF}"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        if diffs != [col]:
            return False, f"{name}: named near-copy at {pos} diffs {diffs}"
        if C.pat_count([(0, W)]) != 1:
            return False, f"{name}: named near-copy at {pos} count != 1"
        expected = LET[(LET.index(F[col]) + 1) % 4]
        if S[pos + col] != expected:
            return False, f"{name}: named near-copy at {pos} wrong advanced letter"
    if COLS[1] - COLS[0] < KS or COLS[2] - COLS[1] < KS:
        return False, f"{name}: variant spread < kS"
    min_kmer = min(C.string_count(F[q : q + KS]) for q in range(LAM - KS + 1))
    if min_kmer < 3:
        return False, f"{name}: min kS-mer count {min_kmer} < 3"
    return True, (
        f"{name}: primitive, h={H}, kS={KS}, c(F)=1, three one-column near-copies, "
        f"min kS-mer count={min_kmer}"
    )


def check_membership(name: str, S: str) -> tuple[bool, str]:
    if not is_prim(S):
        return False, f"{name}: not primitive"
    T = ext(S, LAM)
    wins = [T[i : i + LAM] for i in range(H)]
    if len(set(wins)) != H:
        return False, f"{name}: only {len(set(wins))} distinct lambda-windows"
    Te = ext(S, L + 1)
    edges = [Te[i : i + L] for i in range(H)]
    outs: dict[str, list[str]] = {}
    for e in edges:
        outs.setdefault(e[:-1], []).append(e)
    if len(outs) != H or any(len(v) != 1 for v in outs.values()):
        return False, f"{name}: outgoing map not one per vertex"
    ins: dict[str, int] = defaultdict(int)
    for e in edges:
        ins[e[1:]] += 1
    if len(ins) != H or any(v != 1 for v in ins.values()):
        return False, f"{name}: incoming multiplicities not one"
    cur = S[:LAM]
    seen: set[str] = set()
    for _ in range(H):
        if cur in seen:
            return False, f"{name}: successor walk repeats before H steps"
        seen.add(cur)
        edge = outs[cur][0]
        cur = edge[1:]
    if cur != S[:LAM] or len(seen) != H:
        return False, f"{name}: successor walk does not close after H steps"
    best, meta = in_C506_best(S, L)
    member = (best is True) and meta.get("branch_vertices") == 0
    expected = False if MUT else True
    if member != expected:
        return False, f"{name}: C_506 membership={member} != expected {expected}; meta={meta}"
    if meta.get("edges_distinct") != H or meta.get("vertices") != H:
        return False, f"{name}: unexpected de Bruijn graph meta {meta}"
    return True, (
        f"{name}: all {H} cyclic lambda-windows distinct; branch_vertices=0; "
        f"successor walk closes after {H} steps; in_C506_best=True -> "
        f"{name} in C_506({L}) via imported Corollary B1"
    )


def block_witness():
    ok_a, msg_a = check_witness("O3a", make_o3a())
    if not ok_a:
        return False, msg_a
    ok_s, msg_s = check_witness("O3a*", make_o3a_star())
    if not ok_s:
        return False, msg_s
    # confirm O3a* differs from O3a only at the 26 edited positions
    Sa = list(make_o3a())
    Ss = list(make_o3a_star())
    diffs = [i for i in range(H) if Sa[i] != Ss[i]]
    expected_diffs = []
    F = make_o3a()[:LAM]
    for st in STARTS:
        for i in range(13):
            pos = (STRANGER_START + st + i) % H
            if Ss[pos] != Sa[pos]:
                pass
            expected_diffs.append(pos)
    # all edited positions are in the 39-position window; 26 actually change
    if len(diffs) > 39:
        return False, f"O3a*/O3a differ at {len(diffs)} positions (>39)"
    if not set(diffs).issubset(set(expected_diffs)):
        return False, "O3a*/O3a differences outside the declared 39-position edit window"
    return True, "W: " + msg_a + " | " + msg_s + f" | O3a*/O3a edits={len(diffs)}/39 positions"


def block_membership():
    ok_a, msg_a = check_membership("O3a", make_o3a())
    if not ok_a:
        return False, msg_a
    ok_s, msg_s = check_membership("O3a*", make_o3a_star())
    if not ok_s:
        return False, msg_s
    return True, "M: " + msg_a + " | " + msg_s


def block_links():
    # NOTE is relative to repo root in text, but we run from repo root.
    note_path = os.path.join(os.path.dirname(__file__), os.path.basename(NOTE))
    if not os.path.exists(note_path):
        return False, f"missing note {note_path}"
    text = open(note_path, encoding="utf-8").read()
    refs = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "o3-three-block-cert37-506.md",
        "o3-three-block-cert-followup-506.md",
        "o3-three-block-cert39-506.md",
        "long-exact-repeat-proposer-506.md",
        "verify_506_o3_three_block_cert40.py",
    ]
    missing = [r for r in refs if r not in text]
    if MUT:
        missing = missing or ["__MUTATED_REF__"]
    if missing:
        return False, "note missing refs: " + ", ".join(missing)
    for r in refs:
        if r == os.path.basename(NOTE):
            continue
        p = os.path.join(os.path.dirname(note_path), r)
        if not os.path.exists(p):
            return False, f"missing referenced file {r}"
    return True, "L: note refs resolve"


BLOCKS = [
    ("W", block_witness),
    ("M", block_membership),
    ("L", block_links),
]


def main() -> int:
    failed = []
    for name, fn in BLOCKS:
        ok, msg = fn()
        print(("OK " if ok else "FAIL ") + msg)
        if not ok:
            failed.append(name)
    if failed:
        print("FAIL blocks:", ",".join(failed))
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
