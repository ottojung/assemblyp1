#!/usr/bin/env python3
"""Verifier for o3-three-block-cert-followup-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_three_block_cert_followup.py [--mutate]

Prints "OK: ..." and exits 0 on success. --mutate replaces one claim in every
block by a false variant; the run then fails (exit 1) and reports caught blocks.
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"
NOTE = "docs/research/o3-three-block-cert-followup-506.md"

# Fixed parameters (scope-locked to this witness).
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
    """Exact cyclic pattern counts via bit masks (bit y = anchor y in Z_h)."""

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


def make_o3(seed: int = SEED) -> str:
    rng = random.Random(seed)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        S[pos : pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


K = kS_of(H, L)
B1, B2, B3 = blocks3(K)
STARTS = tuple(a - B3 // 2 for a in COLS)  # centred starts 94,444,794
BASE = STARTS[0]


def make_o3a_star() -> str:
    S = make_o3(SEED)
    F = S[:LAM]
    S2 = list(S)
    for st in STARTS:
        for i in range(B3):
            pos = (STRANGER_START + st + i) % H
            S2[pos] = F[st + i]
    return "".join(S2)


def centred_pattern(F: str) -> list[tuple[int, str]]:
    return [(st - BASE, F[st : st + B3]) for st in STARTS]


def cert_pattern(F: str) -> list[tuple[int, str]]:
    # explicit alternative certificate: blocks start at variant columns
    s1, s2, s3 = COLS
    return [(0, F[s1 : s1 + B3]), (s2 - s1, F[s2 : s2 + B3]), (s3 - s1, F[s3 : s3 + B3])]


def all_splits(k: int):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            yield b1, b2, b3


def block_witness() -> tuple[bool, str]:
    S = make_o3a_star()
    F = S[:LAM]
    C = Counts(S, LAM)
    if (K, B1, B2, B3) != (39, 13, 13, 13):
        return False, f"bad parameters K={K} blocks={(B1,B2,B3)}"
    if not is_prim(S):
        return False, "O3a* not primitive"
    cF = C.pat([(0, F)])
    if cF != 1:
        return False, f"c(F)={cF}"
    # min k-mer count
    min_kmer = min(C.string(F[s : s + K]) for s in range(LAM - K + 1))
    if min_kmer < 3:
        return False, f"min k-mer count {min_kmer}"
    # named near-copies
    for j, (pos, col) in enumerate(zip(ANCHORS, COLS)):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        diffs = [i for i in range(LAM) if W[i] != F[i]]
        if diffs != [col]:
            return False, f"near copy {j} diffs {diffs}"
        if C.pat([(0, W)]) != 1:
            return False, f"near copy {j} count {C.pat([(0,W)])}"
        expected = LET[(LET.index(F[col]) + 1) % 4]
        if S[pos + col] != expected:
            return False, f"near copy {j} wrong letter"
    # centred pattern fails
    P = centred_pattern(F)
    cP = C.pat(P)
    anchors = C.pat_anchors(P)
    expected_cP = 1 if MUT else 2
    expected_anchors = [BASE] if MUT else sorted([BASE, STRANGER_START + BASE])
    if cP != expected_cP:
        return False, f"centred c(P)={cP}" + (" (mutated)" if MUT else "")
    if anchors != expected_anchors:
        return False, f"centred anchors {anchors}" + (" (mutated)" if MUT else "")
    return True, "W: O3a* primitive, c(F)=1, 3 named near-copies, min k-mer>=3, centred P count 2 anchors {94,999}"


def block_cert() -> tuple[bool, str]:
    S = make_o3a_star()
    F = S[:LAM]
    C = Counts(S, LAM)
    P = cert_pattern(F)
    cP = C.pat(P)
    expected = 2 if MUT else 1
    if cP != expected:
        return False, f"cert c(P)={cP}" + (" (mutated)" if MUT else "")
    # named near-copies excluded by P (they differ at variant column which P contains)
    for j, (pos, col) in enumerate(zip(ANCHORS, COLS)):
        # check the near-copy window does NOT match P
        W = ext(S, pos + LAM)[pos : pos + LAM]
        matches = True
        for o, u in P:
            # P is relative to s1=COLS[0]=100
            abs_off = COLS[0] + o
            if W[abs_off : abs_off + len(u)] != u:
                matches = False
                break
        if matches:
            return False, f"named near-copy {j} unexpectedly matches P_cert"
    # sanity: P covers variant columns
    for a, st in zip(COLS, COLS):
        if not (st <= a < st + B3):
            return False, f"variant column {a} not covered"
    return True, "C: explicit P_cert (starts 100,450,800; split 13/13/13) has count 1 and excludes named near-copies"


def block_exhaustive() -> tuple[bool, str]:
    S = make_o3a_star()
    F = S[:LAM]
    C = Counts(S, LAM)
    total = 0
    certs = 0
    fails = 0
    bad_fail = 0
    centred_seen = False
    for b1, b2, b3 in all_splits(K):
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
                            bad_fail += 1
                    if (b1, b2, b3, s1, s2, s3) == (13, 13, 13, 94, 444, 794):
                        centred_seen = True
                        if c != 2:
                            return False, "centred placement not a failure in census"
    expected_total = math.comb(K + 2, 5)
    expected_fails = 461 if MUT else 462
    expected_certs = expected_total - expected_fails
    if total != expected_total:
        return False, f"total {total} != C(K+2,5)={expected_total}"
    if fails != expected_fails or certs != expected_certs:
        return False, f"census certs/fails {certs}/{fails}" + (" (mutated)" if MUT else "")
    if bad_fail != 0:
        return False, f"failure characterization violated for {bad_fail} placements"
    if not centred_seen:
        return False, "centred placement not enumerated"
    return True, f"E: exhaustive one-per-column census total={total} certs={certs} fails={fails} (all count 2, anchors {{s1,905+s1}})"


def block_links() -> tuple[bool, str]:
    root = os.path.dirname(os.path.abspath(NOTE))
    text = open(NOTE, encoding="utf-8").read()
    targets = [
        "joint-input-linear-goal-506.md",
        "bl-balanced-o3-family-obstruction-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "verify_506_o3_three_block_cert_followup.py",
    ]
    if MUT:
        targets = targets + ["nonexistent-506-link.md"]
    missing = [t for t in targets if t not in text]
    if missing:
        return False, f"note missing link names: {missing}" + (" (mutated)" if MUT else "")
    for t in targets:
        if not os.path.exists(os.path.join(root, t)):
            return False, f"missing link target: {t}"
    return True, "L: relative links resolve from docs/research/"


def main() -> int:
    blocks = [
        ("W", block_witness),
        ("C", block_cert),
        ("E", block_exhaustive),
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
    print("OK: o3-three-block-cert-followup-506 verifier passed all blocks")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
