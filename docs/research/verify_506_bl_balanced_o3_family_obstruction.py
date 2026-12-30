#!/usr/bin/env python3
"""Verifier for bl-balanced-o3-family-obstruction-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_bl_balanced_o3_family_obstruction.py [--mutate]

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
NOTE = "docs/research/bl-balanced-o3-family-obstruction-506.md"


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


def kS_of(h: int, L: int) -> int:
    return min(klog(h), L // 2)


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


def make_o3(seed: int = 50661, h: int = 7000, L: int = 1000,
            cols: tuple[int, int, int] = (100, 450, 800),
            anchors: tuple[int, int, int] = (2000, 3500, 5000)) -> str:
    rng = random.Random(seed)
    S = list(rng.choice(LET) for _ in range(h))
    Z = S[0 : L - 1]
    for pos, off in zip(anchors, cols):
        S[pos : pos + L - 1] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


# Fixed witness parameters (scope lock: epsilon=1/20).
L = 1000
H = 7000
LAM = L - 1
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
K = kS_of(H, L)  # 39
B1, B2, B3 = blocks3(K)  # 13,13,13
STARTS = tuple(a - B3 // 2 for a in COLS)  # 94,444,794
BASE = STARTS[0]
STRANGER_START = 905  # window start; P-anchor is STRANGER_START + BASE = 999


def centred_pattern(F: str) -> list[tuple[int, str]]:
    return [(st - BASE, F[st : st + B3]) for st in STARTS]


def make_o3a_stranger() -> str:
    """O3a with 26 deterministic edits that create a stranger P-anchor.

    The edits set S[STRANGER_START + st + i] = F[st+i] for the three centred
    blocks (st in STARTS, i in 0..B3-1), where F=S[0:LAM). This makes the window
    starting at STRANGER_START match the centred pattern P while keeping F,
    the three named near-copies, and c(F)=1 intact.
    """
    S = make_o3(50661, H, L, COLS, ANCHORS)
    F = S[:LAM]
    S2 = list(S)
    for st in STARTS:
        for i in range(B3):
            pos = (STRANGER_START + st + i) % H
            S2[pos] = F[st + i]
    return "".join(S2)


def build(name: str, S: str) -> dict:
    F = S[:LAM]
    C = Counts(S, LAM)
    P = centred_pattern(F)
    near = []
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos : pos + LAM]
        near.append({
            "pos": pos,
            "col": col,
            "count": C.string(W),
            "diff_cols": [i for i in range(LAM) if W[i] != F[i]],
            "has_P": all(ext(S, pos + LAM)[pos + BASE + o] == u for o, u in P),
        })
    min_kmer = min(C.string(F[s : s + K]) for s in range(LAM - K + 1))
    return {
        "name": name, "S": S, "F": F, "C": C, "P": P, "near": near,
        "min_kmer": min_kmer, "cF": C.string(F), "cP": C.pat(P),
        "P_anchors": C.pat_anchors(P),
    }


def block_witness() -> tuple[bool, str]:
    o3a = build("O3a", make_o3(50661, H, L, COLS, ANCHORS))
    s2 = build("O3a*", make_o3a_stranger())
    for I in (o3a, s2):
        if K != 39 or (B1, B2, B3) != (13, 13, 13):
            return False, f"{I['name']}: bad parameters"
        if not is_prim(I["S"]):
            return False, f"{I['name']}: not primitive"
        if I["cF"] != 1:
            return False, f"{I['name']}: c(F)={I['cF']}"
        if I["min_kmer"] < 3:
            return False, f"{I['name']}: min k-mer {I['min_kmer']}"
        if STARTS != (94, 444, 794):
            return False, f"{I['name']}: bad starts {STARTS}"
        for j, ninfo in enumerate(I["near"]):
            if ninfo["diff_cols"] != [COLS[j]]:
                return False, f"{I['name']}: near copy {j} diffs {ninfo['diff_cols']}"
            if ninfo["count"] != 1:
                return False, f"{I['name']}: near copy {j} count {ninfo['count']}"
            pos, col = ninfo["pos"], ninfo["col"]
            if I["S"][pos + col] != LET[(LET.index(I["F"][col]) + 1) % 4]:
                return False, f"{I['name']}: near copy {j} not cyclic advance"

    # The centred pattern certifies O3a but not the stranger-modified instance.
    if o3a["cP"] != 1:
        return False, f"O3a: c(P)={o3a['cP']}"
    expected_s2 = 1 if MUT else 2
    if s2["cP"] != expected_s2:
        return False, f"O3a*: c(P)={s2['cP']}" + (" (mutated)" if MUT else "")
    # P anchors: O3a has only the F-anchor; O3a* has F-anchor and stranger.
    if o3a["P_anchors"] != [BASE]:
        return False, f"O3a: P anchors {o3a['P_anchors']}"
    stranger_anchor = STRANGER_START + BASE
    expected_anchors = [BASE] if MUT else sorted([BASE, stranger_anchor])
    if s2["P_anchors"] != expected_anchors:
        return False, f"O3a*: P anchors {s2['P_anchors']}" + (" (mutated)" if MUT else "")
    return True, "W: O3a and O3a* O3-type; c(P)=1 on O3a, c(P)=2 on O3a* (stranger anchor 905)"


def block_obstruction() -> tuple[bool, str]:
    S2 = make_o3a_stranger()
    I = build("O3a*", S2)
    F, C, P = I["F"], I["C"], I["P"]
    # Variant columns are covered by P.
    for a, st in zip(COLS, STARTS):
        if not (st <= a < st + B3):
            return False, f"variant column {a} not covered"
    # Named near-copies are excluded by P (T3-CERT(3) finite check).
    for ninfo in I["near"]:
        if ninfo["has_P"]:
            return False, f"named near-copy at {ninfo['pos']} matches P"
    # Stranger window exists: matches P, differs from F, but agrees at variant columns.
    W = ext(S2, STRANGER_START + LAM)[STRANGER_START : STRANGER_START + LAM]
    # Matches P.
    for o, u in P:
        if W[BASE + o : BASE + o + len(u)] != u:
            return False, "stranger does not match P block"
    # Differs from F somewhere.
    diffs = [i for i in range(LAM) if W[i] != F[i]]
    if len(diffs) == 0:
        return False, "stranger equals F"
    # Agrees at the three variant columns (so it is NOT excluded by T3-CERT(3)).
    bad_variant_agree = any(W[a] != F[a] for a in COLS)
    expected_bad = True if MUT else False
    if bad_variant_agree != expected_bad:
        return False, "stranger variant-column agreement mismatch" + (" (mutated)" if MUT else "")
    # Therefore: named near-copies excluded, but some other window is not.
    # Also confirm stranger is not one of the named near-copies (it differs at many cols).
    if len(diffs) <= 3:
        return False, f"stranger too close: {diffs}"
    # Sanity: count is exactly 2.
    if I["cP"] != 2:
        return False, f"c(P)={I['cP']}"
    return True, "O: named near-copies excluded by P, but stranger window at 905 matches P (agrees at variant cols, differs elsewhere)"


def block_cost() -> tuple[bool, str]:
    if (K, B1, B2, B3) != (39, 13, 13, 13):
        return False, "parameter mismatch"
    lam = LAM
    total3 = math.comb(lam - K + 3, 3)
    per_end3 = math.comb(lam - K + 2, 2)
    d1 = COLS[1] - COLS[0] + B2
    d2 = COLS[2] - COLS[0] + B3
    offsets = lam - d2 + 1
    expected = (148379361, 462241, 363, 713, 287) if not MUT else (148379361, 462241, 363, 713, 286)
    got = (total3, per_end3, d1, d2, offsets)
    if got != expected:
        return False, f"cost/count mismatch {got}" + (" (mutated)" if MUT else "")
    return True, "C: exact parameters/counts (L=1000,h=7000,k=39,b=13,287 adapted offsets)"


def block_links() -> tuple[bool, str]:
    base = os.path.dirname(__file__)
    note_path = os.path.join(base, os.path.basename(NOTE))
    text = open(note_path, encoding="utf-8").read()
    refs = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "three-block-certificates-506.md",
        "two-block-certificates-506.md",
        "verify_506_bl_balanced_o3_family_obstruction.py",
    ]
    if MUT:
        refs = refs + ["NONEXISTENT_REF_506.md"]
    missing_text = [r for r in refs if r not in text]
    if missing_text:
        return False, f"missing refs in note: {missing_text}"
    missing = [r for r in refs if not os.path.exists(os.path.join(base, r))]
    if missing:
        return False, f"missing files: {missing}"
    return True, "L: relative links resolve"


def main() -> int:
    blocks = [
        ("W", block_witness),
        ("O", block_obstruction),
        ("C", block_cost),
        ("L", block_links),
    ]
    failed = []
    for name, fn in blocks:
        ok, msg = fn()
        print(("OK " if ok else "FAIL ") + f"[{name}] {msg}")
        if not ok:
            failed.append(name)
    if MUT:
        if len(failed) == len(blocks):
            print(f"OK: --mutate caught {len(failed)}/{len(blocks)} blocks")
            return 1
        print(f"FAIL: --mutate missed blocks: {[n for n,_ in blocks if n not in failed]}")
        return 1
    if failed:
        print(f"FAIL: {len(failed)} block(s) failed: {failed}")
        return 1
    print("OK: bl-balanced O3 family obstruction verified (O3a certifies, O3a* stranger breaks centred pattern)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
