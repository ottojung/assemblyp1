#!/usr/bin/env python3
"""Verifier for o3-three-block-cert39-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert39.py [--mutate]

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
NOTE = "docs/research/o3-three-block-cert39-506.md"

L = 1000
LAM = L - 1
H = 7000
SEED = 50662
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
KS = 39
B = 13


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


def make_o3_50662() -> str:
    """Cert37 verifier construction: random.choices seed 50662; copy first L letters."""
    random.seed(SEED)
    S = list(random.choices(LET, k=H))
    Z = S[:L]
    for pos, off in zip(ANCHORS, COLS):
        assert pos + L <= H
        S[pos : pos + L] = Z[:]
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


# ---------------------------------------------------------------------------
# Blocks
# ---------------------------------------------------------------------------

def block_witness():
    S = make_o3_50662()
    F = S[:LAM]
    C = Counts(S, L + 5)
    if not (len(S) == H and kS_of(H, L) == KS and KS // 3 == B):
        return False, "dimension/kS parameters"
    if not is_prim(S):
        return False, "S not primitive"
    cF = C.pat_count([(0, F)])
    expected_cF = 2 if MUT else 1
    if cF != expected_cF:
        return False, f"c(F)={cF} != expected {expected_cF}"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        if diffs != [col]:
            return False, f"named near-copy at {pos} diffs {diffs}"
        if C.pat_count([(0, W)]) != 1:
            return False, f"named near-copy at {pos} count != 1"
        expected = LET[(LET.index(F[col]) + 1) % 4]
        if S[pos + col] != expected:
            return False, f"named near-copy at {pos} wrong advanced letter"
    if COLS[1] - COLS[0] < KS or COLS[2] - COLS[1] < KS:
        return False, "variant spread < kS"
    min_kmer = min(C.string_count(F[q : q + KS]) for q in range(LAM - KS + 1))
    if min_kmer < 3:
        return False, f"min kS-mer count {min_kmer} < 3"
    return True, (
        f"O3-50662 primitive, h={H}, kS={KS}, c(F)=1, three one-column "
        f"near-copies, min kS-mer count={min_kmer}"
    )


def block_membership():
    S = make_o3_50662()
    if not is_prim(S):
        return False, "S not primitive"
    T = ext(S, LAM)
    wins = [T[i : i + LAM] for i in range(H)]
    if len(set(wins)) != H:
        return False, f"only {len(set(wins))} distinct lambda-windows"
    # Explicit successor walk on the order-lambda de Bruijn multigraph.
    Te = ext(S, L + 1)
    edges = [Te[i : i + L] for i in range(H)]
    outs = {}
    for e in edges:
        outs.setdefault(e[:-1], []).append(e)
    if len(outs) != H or any(len(v) != 1 for v in outs.values()):
        return False, "outgoing map not one per vertex"
    ins = defaultdict(int)
    for e in edges:
        ins[e[1:]] += 1
    if len(ins) != H or any(v != 1 for v in ins.values()):
        return False, "incoming multiplicities not one"
    cur = S[:LAM]
    seen = set()
    for _ in range(H):
        if cur in seen:
            return False, "successor walk repeats before H steps"
        seen.add(cur)
        edge = outs[cur][0]
        cur = edge[1:]
    if cur != S[:LAM] or len(seen) != H:
        return False, "successor walk does not close after H steps"
    best, meta = in_C506_best(S, L)
    member = (best is True) and meta.get("branch_vertices") == 0
    expected = False if MUT else True
    if member != expected:
        return False, f"C_506 membership={member} != expected {expected}; meta={meta}"
    if meta.get("edges_distinct") != H or meta.get("vertices") != H:
        return False, f"unexpected de Bruijn graph meta {meta}"
    return True, (
        "M: all 7000 cyclic lambda-windows distinct; branch_vertices=0; "
        "successor walk closes after 7000 steps; in_C506_best=True -> "
        "O3-50662 in C_506(1000) via imported Corollary B1"
    )


def pattern_for_starts(F: str, starts: tuple[int, int, int]):
    base = starts[0]
    pairs = [(st - base, F[st : st + B]) for st in starts]
    return base, pairs


def block_certificates():
    S = make_o3_50662()
    F = S[:LAM]
    C = Counts(S, L + 5)
    specs = [
        ("P_centred39", (94, 444, 794)),
        ("P_vars39", (100, 450, 800)),
    ]
    for name, starts in specs:
        base, pairs = pattern_for_starts(F, starts)
        total_len = sum(len(u) for _, u in pairs)
        offsets = [o for o, _ in pairs]
        blens = [len(u) for _, u in pairs]
        if total_len != KS or offsets != [0, 350, 700] or blens != [B, B, B]:
            return False, f"{name} geometry wrong: len={total_len}, offsets={offsets}, blens={blens}"
        mask = C.pat_mask(pairs)
        cnt = mask.bit_count()
        expected_cnt = 2 if MUT else 1
        if cnt != expected_cnt:
            return False, f"{name} count {cnt} != expected {expected_cnt}"
        if mask != (1 << base):
            return False, f"{name} anchor mask not singleton {base}"
        for pos, col in zip(ANCHORS, COLS):
            W = ext(S, pos + LAM)[pos : pos + LAM]
            # Every variant column is covered by one of the three blocks.
            if W[col] == F[col]:
                return False, f"{name} near-copy at {pos} not excluded at {col}"
    return True, (
        "C: P_centred39 (starts 94,444,794) and P_vars39 (starts 100,450,800) "
        "each length 39 (13/13/13), offsets 0/350/700, count 1, unique anchor s1, "
        "named near-copies excluded"
    )


def all_splits(k: int):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            yield b1, b2, k - b1 - b2


def block_census():
    S = make_o3_50662()
    F = S[:LAM]
    C = Counts(S, L + 5)
    total = 0
    certs = 0
    fails = 0
    bad_anchor = 0
    seen_centred = False
    seen_vars = False
    for b1, b2, b3 in all_splits(KS):
        for s1 in range(max(0, COLS[0] - b1 + 1), min(COLS[0], LAM - b1) + 1):
            e1 = s1 + b1
            for s2 in range(max(e1, COLS[1] - b2 + 1), min(COLS[1], LAM - b2) + 1):
                e2 = s2 + b2
                for s3 in range(max(e2, COLS[2] - b3 + 1), min(COLS[2], LAM - b3) + 1):
                    e3 = s3 + b3
                    pairs = [
                        (0, F[s1:e1]),
                        (s2 - s1, F[s2:e2]),
                        (s3 - s1, F[s3:e3]),
                    ]
                    mask = C.pat_mask(pairs)
                    total += 1
                    if mask.bit_count() == 1 and mask == (1 << s1):
                        certs += 1
                    else:
                        fails += 1
                        if mask != (1 << s1):
                            bad_anchor += 1
                    if (b1, b2, b3, s1, s2, s3) == (13, 13, 13, 94, 444, 794):
                        seen_centred = True
                    if (b1, b2, b3, s1, s2, s3) == (13, 13, 13, 100, 450, 800):
                        seen_vars = True
    expected_total = math.comb(KS + 2, 5)
    expected_fails = 1 if MUT else 0
    if total != expected_total:
        return False, f"total {total} != C(41,5)={expected_total}"
    if fails != expected_fails:
        return False, f"failures {fails} != expected {expected_fails}"
    if certs != expected_total - expected_fails:
        return False, f"certificates {certs} != expected {expected_total - expected_fails}"
    if bad_anchor != 0:
        return False, f"anchor-mask violations {bad_anchor}"
    if not (seen_centred and seen_vars):
        return False, "explicit placements missing from census"
    return True, (
        f"E: total={total}=C(41,5), certificates={certs}, failures={fails}; "
        f"every placement anchor mask is exactly {{s1}}; centred and vars placements seen"
    )


def block_links():
    root = os.path.dirname(os.path.abspath(NOTE))
    text = open(NOTE, encoding="utf-8").read()
    targets = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "long-exact-repeat-proposer-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "o3-three-block-cert37-506.md",
        "o3-three-block-cert-followup-506.md",
        "verify_506_two_block_certificates.py",
        "verify_506_o3_three_block_cert39.py",
    ]
    if MUT:
        targets = targets + ["nonexistent-506-link.md"]
    missing = [t for t in targets if t not in text]
    if missing:
        return False, f"note missing link target names: {missing}"
    for t in targets:
        if not os.path.exists(os.path.join(root, t)):
            return False, f"missing link target file: {t}"
    return True, "L: relative links resolve from docs/research/"


def main() -> int:
    blocks = [
        ("W", block_witness),
        ("M", block_membership),
        ("C", block_certificates),
        ("E", block_census),
        ("L", block_links),
    ]
    failed = []
    for name, fn in blocks:
        ok, msg = fn()
        print(f"[{name}] {'OK' if ok else 'FAIL'}  {msg}")
        if not ok:
            failed.append(name)
    if failed:
        print(f"FAIL: {len(failed)} block(s) failed: {failed}")
        return 1
    print("OK: o3-three-block-cert39-506 verifier passed all blocks")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
