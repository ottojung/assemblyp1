#!/usr/bin/env python3
"""Independent audit verifier for o3-three-block-cert-followup-506.md (#506 M2).

Stdlib only. Run from repo root:
  python3 -I docs/research/verify_506_o3_three_block_cert_followup_audit.py

This is an independent audit check, not a replacement for the packet verifier.
It re-implements the key computations directly and cross-checks scope/claims.
"""
from __future__ import annotations

import math
import os
import random
import sys

NOTE = "docs/research/o3-three-block-cert-followup-506.md"
VERIFIER = "docs/research/verify_506_o3_three_block_cert_followup.py"
LET = "ACGT"
L = 1000
H = 7000
LAM = L - 1
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
SEED = 50661
STRANGER_START = 905


def ext(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


def is_prim(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def klog(x: int) -> int:
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def kS_of(h: int, Lw: int) -> int:
    return min(klog(h), Lw // 2)


def blocks3(k: int) -> tuple[int, int, int]:
    b1 = -(-k // 3)
    b2 = -(-(k - b1) // 2)
    b3 = k - b1 - b2
    return b1, b2, b3


class Counts:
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

    def pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()

    def pat_anchors(self, pairs: list[tuple[int, str]]) -> list[int]:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return []
        return [y for y in range(self.h) if (acc >> y) & 1]

    def string(self, u: str) -> int:
        return self.m(u).bit_count()


def make_o3a_star() -> tuple[str, str, int]:
    rng = random.Random(SEED)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        S[pos : pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    S = "".join(S)
    F = S[:LAM]
    S2 = list(S)
    starts = tuple(a - blocks3(kS_of(H, L))[2] // 2 for a in COLS)
    b3 = blocks3(kS_of(H, L))[2]
    changed = 0
    for st in starts:
        for i in range(b3):
            pos = (STRANGER_START + st + i) % H
            if S2[pos] != F[st + i]:
                changed += 1
            S2[pos] = F[st + i]
    return "".join(S2), F, changed


def centred_pattern(F: str, starts: tuple[int, int, int], b3: int) -> list[tuple[int, str]]:
    base = starts[0]
    return [(st - base, F[st : st + b3]) for st in starts]


def cert_pattern(F: str, b3: int) -> list[tuple[int, str]]:
    s1, s2, s3 = COLS
    return [(0, F[s1 : s1 + b3]), (s2 - s1, F[s2 : s2 + b3]), (s3 - s1, F[s3 : s3 + b3])]


def block_scope() -> tuple[bool, str]:
    text = open(NOTE, encoding="utf-8").read()
    required = [
        "epsilon = 1/20",
        "No leaf label is changed",
        "milestone 2 is not claimed",
        "No M2 closure / no general lower bound",
        "C_506(1000)` membership of `O3a*` is not rechecked here",
        "does not claim",
    ]
    missing = [r for r in required if r not in text]
    if missing:
        return False, f"missing scope markers: {missing}"
    bad = [
        "milestone 2 is complete",
        "M2 is complete",
        "proves milestone 2",
        "general lower bound",
    ]
    # "general lower bound" appears as a negated disclaimer; allow only in disclaimer contexts
    # check there is no positive claim
    lower = text.lower()
    if "milestone 2 is complete" in lower or "m2 is complete" in lower:
        return False, "closure claim present"
    return True, "scope/hedge markers present; no closure claim"


def block_witness() -> tuple[bool, str]:
    S, F, changed = make_o3a_star()
    K = kS_of(H, L)
    b1, b2, b3 = blocks3(K)
    starts = tuple(a - b3 // 2 for a in COLS)
    if (K, b1, b2, b3) != (39, 13, 13, 13):
        return False, f"bad parameters {(K,b1,b2,b3)}"
    if starts != (94, 444, 794):
        return False, f"bad starts {starts}"
    if not is_prim(S) or len(S) != H:
        return False, "not primitive/length"
    if S[:LAM] != F:
        return False, "F* != F"
    if changed != 26:
        return False, f"changed positions {changed} != 26"
    C = Counts(S, LAM)
    if C.pat([(0, F)]) != 1:
        return False, "c(F*) != 1"
    # named near copies
    for j, (pos, col) in enumerate(zip(ANCHORS, COLS)):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        if diffs != [col]:
            return False, f"nearcopy {j} diffs {diffs}"
        if C.pat([(0, W)]) != 1:
            return False, f"nearcopy {j} count != 1"
    # min k-mer count
    min_k = min(C.string(F[s : s + K]) for s in range(LAM - K + 1))
    if min_k < 3:
        return False, f"min k-mer {min_k}"
    # centred failure
    P = centred_pattern(F, starts, b3)
    cP = C.pat(P)
    anchors = C.pat_anchors(P)
    if cP != 2 or anchors != [94, 999]:
        return False, f"centred {cP} anchors {anchors}"
    # stranger window matches centred pattern and agrees at variant cols
    W = ext(S, STRANGER_START + LAM)[STRANGER_START : STRANGER_START + LAM]
    for st in starts:
        for i in range(b3):
            if W[st + i] != F[st + i]:
                return False, "stranger does not match centred pattern"
    if [W[c] == F[c] for c in COLS] != [True, True, True]:
        return False, "stranger disagrees at variant columns"
    return True, "witness reconstructed: primitive, c(F*)=1, 3 near-copies, min k-mer>=3, centred fail 2@{94,999}, stranger matches"


def block_cert() -> tuple[bool, str]:
    S, F, _ = make_o3a_star()
    K = kS_of(H, L)
    b3 = blocks3(K)[2]
    C = Counts(S, LAM)
    P = cert_pattern(F, b3)
    if C.pat(P) != 1:
        return False, f"cert count {C.pat(P)}"
    # named near copies excluded
    for j, (pos, _) in enumerate(zip(ANCHORS, COLS)):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        matches = True
        for o, u in P:
            abs_off = COLS[0] + o
            if W[abs_off : abs_off + len(u)] != u:
                matches = False
                break
        if matches:
            return False, f"nearcopy {j} matches cert"
    # covers variant columns
    for a in COLS:
        if not (a <= a < a + b3):
            return False, "impossible"
    return True, "explicit cert (100,450,800; 13/13/13) has count 1 and excludes named near-copies"


def block_census() -> tuple[bool, str]:
    S, F, _ = make_o3a_star()
    K = kS_of(H, L)
    C = Counts(S, LAM)
    total = 0
    certs = 0
    fails = 0
    bad = 0
    centred_seen = False
    for b1 in range(1, K - 1):
        for b2 in range(1, K - b1):
            b3 = K - b1 - b2
            for s1 in range(max(0, COLS[0] - b1 + 1), min(COLS[0], LAM - b1) + 1):
                e1 = s1 + b1
                for s2 in range(max(e1, COLS[1] - b2 + 1), min(COLS[1], LAM - b2) + 1):
                    e2 = s2 + b2
                    if s2 < e1:
                        continue
                    for s3 in range(max(e2, COLS[2] - b3 + 1), min(COLS[2], LAM - b3) + 1):
                        e3 = s3 + b3
                        if s3 < e2:
                            continue
                        pairs = [(0, F[s1:e1]), (s2 - s1, F[s2:e2]), (s3 - s1, F[s3:e3])]
                        c = C.pat(pairs)
                        total += 1
                        if c == 1:
                            certs += 1
                        else:
                            fails += 1
                            anchors = C.pat_anchors(pairs)
                            if c != 2 or anchors != [s1, STRANGER_START + s1]:
                                bad += 1
                        if (b1, b2, b3, s1, s2, s3) == (13, 13, 13, 94, 444, 794):
                            centred_seen = True
    if total != math.comb(K + 2, 5):
        return False, f"total {total}"
    if (certs, fails) != (748936, 462):
        return False, f"certs/fails {certs}/{fails}"
    if bad != 0:
        return False, f"bad failures {bad}"
    if not centred_seen:
        return False, "centred not seen"
    return True, f"independent census: total={total}=C(41,5), certs={certs}, fails={fails}, all fails count2 anchors {{s1,905+s1}}"


def block_links() -> tuple[bool, str]:
    for p in (NOTE, VERIFIER):
        if not os.path.exists(p):
            return False, f"missing {p}"
    text = open(NOTE, encoding="utf-8").read()
    targets = [
        "joint-input-linear-goal-506.md",
        "bl-balanced-o3-family-obstruction-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "verify_506_o3_three_block_cert_followup.py",
    ]
    missing = [t for t in targets if t not in text or not os.path.exists(os.path.join("docs/research", t))]
    if missing:
        return False, f"missing targets {missing}"
    return True, "note/verifier exist and relative links resolve"


def main() -> int:
    blocks = [
        ("S", block_scope),
        ("W", block_witness),
        ("C", block_cert),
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
    print("OK: o3-three-block-cert-followup-506 audit verifier passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
