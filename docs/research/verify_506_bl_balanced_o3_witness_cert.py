#!/usr/bin/env python3
"""Verifier for bl-balanced-o3-witness-cert-506.md (#506, epsilon=1/20).

Stdlib only. Run:
  python3 -I docs/research/verify_506_bl_balanced_o3_witness_cert.py [--mutate]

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
NOTE = "docs/research/bl-balanced-o3-witness-cert-506.md"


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


def two_block_min(C: Counts, F: str, k: int, L: int) -> tuple[int, tuple[int, int] | None]:
    lam = L - 1
    b1 = (k + 1) // 2
    b2 = k // 2
    best = 10 ** 9
    arg = None
    for d in range(k + 1, lam + 1):
        for s in range(0, lam - d + 1):
            m = C.pat([(0, F[s : s + b1]), (d - b2, F[s + d - b2 : s + d])])
            if m < best:
                best = m
                arg = (s, d)
                if best == 0:
                    return best, arg
    return best, arg


def build_instance(seed: int) -> dict:
    L = 1000
    h = 7000
    cols = (100, 450, 800)
    anchors = (2000, 3500, 5000)
    S = make_o3(seed, h, L, cols, anchors)
    lam = L - 1
    k = kS_of(h, L)
    b1, b2, b3 = blocks3(k)
    F = S[:lam]
    C = Counts(S, lam)
    cF = C.string(F)
    # explicit witness (sub-pattern of F at absolute window offsets)
    starts = [a - b3 // 2 for a in cols]
    P = [(st, F[st : st + b3]) for st in starts]
    cP = C.pat(P)
    # near copies
    near = []
    for pos, col in zip(anchors, cols):
        W = ext(S, pos + lam)[pos : pos + lam]
        # check whether anchor pos matches pattern P (P uses absolute window offsets)
        has_P = all(ext(S, pos + lam)[pos + o] == u for o, u in P)
        near.append({
            "pos": pos,
            "col": col,
            "count": C.string(W),
            "diff_cols": [i for i in range(lam) if W[i] != F[i]],
            "has_P": has_P,
        })
    min_kmer = min(C.string(F[s : s + k]) for s in range(lam - k + 1))
    return {
        "seed": seed, "S": S, "L": L, "h": h, "lam": lam, "k": k,
        "b1": b1, "b2": b2, "b3": b3, "F": F, "C": C, "cF": cF,
        "P": P, "cP": cP, "near": near, "min_kmer": min_kmer,
        "cols": cols, "anchors": anchors,
    }


def block_witness() -> tuple[bool, str]:
    # Two explicit instances
    for seed in (50661, 50662):
        I = build_instance(seed)
        S, L, h, k = I["S"], I["L"], I["h"], I["k"]
        b1, b2, b3 = I["b1"], I["b2"], I["b3"]
        if (b1, b2, b3) != (13, 13, 13):
            return False, f"seed {seed}: bad block sizes {(b1,b2,b3)}"
        if k != 39 or h != 7000 or L != 1000:
            return False, f"seed {seed}: bad parameters"
        if not is_prim(S):
            return False, f"seed {seed}: not primitive"
        if I["cF"] != 1:
            return False, f"seed {seed}: c(F)={I['cF']}"
        # one-column differences and named near-copy properties
        for j, ninfo in enumerate(I["near"]):
            if ninfo["diff_cols"] != [I["cols"][j]]:
                return False, f"seed {seed}: near copy {j} diff cols {ninfo['diff_cols']}"
            if ninfo["count"] != 1:
                return False, f"seed {seed}: near copy {j} count {ninfo['count']}"
            # the changed letter is a one-step cyclic advance
            pos, col = ninfo["pos"], ninfo["col"]
            if S[pos + col] != LET[(LET.index(S[col]) + 1) % 4]:
                return False, f"seed {seed}: near copy {j} not cyclic advance"
            # the window string otherwise equals F
            W = ext(S, pos + L - 1)[pos : pos + L - 1]
            if W[col] == I["F"][col]:
                return False, f"seed {seed}: near copy {j} not different at variant column"
        if I["min_kmer"] < 3:
            return False, f"seed {seed}: min k-mer {I['min_kmer']}"
        expected_cP = 2 if MUT else 1
        if I["cP"] != expected_cP:
            return False, f"seed {seed}: c(P)={I['cP']}" + (" (mutated)" if MUT else "")
        # P covers the three variant columns and matches the note's explicit form
        starts = [a - b3 // 2 for a in I["cols"]]
        if starts != [94, 444, 794]:
            return False, f"seed {seed}: unexpected starts {starts}"
        expected = [(94, I["F"][94:107]), (444, I["F"][444:457]), (794, I["F"][794:807])]
        if I["P"] != expected:
            return False, f"seed {seed}: P does not match explicit witness"
        for a, st in zip(I["cols"], starts):
            if not (st <= a < st + b3):
                return False, f"seed {seed}: variant col {a} not in block starting {st}"
        for off, u in I["P"]:
            if I["F"][off : off + len(u)] != u:
                return False, f"seed {seed}: P block not from F"
        # certificate anchor identity (not just count equality)
        extS = ext(S, L - 1)
        Fanchors = [y for y in range(h) if extS[y : y + L - 1] == I["F"]]
        Panchors = []
        full = (1 << h) - 1
        # recompute anchor via mask
        acc = full
        for off, u in I["P"]:
            acc &= I["C"].rot(I["C"].m(u), off)
        Panchors = [y for y in range(h) if (acc >> y) & 1]
        if Fanchors != [0] or Panchors != [0]:
            return False, f"seed {seed}: anchor identity mismatch F={Fanchors} P={Panchors}"
    return True, "W: 2 instances primitive, c(F)=1, one-col near-copies, min k-mer>=3, c(P)=1"


def block_exhaust() -> tuple[bool, str]:
    for seed in (50661, 50662):
        I = build_instance(seed)
        # named near-copies excluded by P
        for ninfo in I["near"]:
            if ninfo["has_P"]:
                return False, f"seed {seed}: near copy at {ninfo['pos']} matches P"
        # exhaustive two-block non-certificate
        min2, arg2 = two_block_min(I["C"], I["F"], I["k"], I["L"])
        expected_min2 = 1 if MUT else 2
        if min2 != expected_min2:
            return False, f"seed {seed}: two-block min count {min2} at {arg2}" + (" (mutated)" if MUT else "")
        # also confirm no 1-block certificate (contiguous k-mer) as a direct check
        # (already implied by min_kmer >=3, but explicit)
        if I["min_kmer"] <= 1:
            return False, f"seed {seed}: unexpected 1-block certificate"
    return True, "X: near-copies excluded by P; exhaustive two-block min count = 2"


def block_cost() -> tuple[bool, str]:
    L = 1000
    lam = L - 1
    k = 39
    b1, b2, b3 = 13, 13, 13
    # combinatorial identities
    total3 = math.comb(lam - k + 3, 3)
    per_end3 = math.comb(lam - k + 2, 2)  # 3-block placements ending at window end
    total2 = math.comb(lam - k + 1, 2)    # D_full, strict gap d >= k+1
    per_end2 = lam - k                      # D_full placements ending at window end
    expected_counts = (148379361, 462241, 461280, 961) if MUT else (148379361, 462241, 461280, 960)
    if (total3, per_end3, total2, per_end2) != expected_counts:
        return False, f"bad counts {(total3, per_end3, total2, per_end2)}" + (" (mutated)" if MUT else "")
    # adapted fixed-span family
    a1, a2, a3 = 100, 450, 800
    d1 = a2 - a1 + b2
    d2 = a3 - a1 + b3
    if (d1, d2) != (363, 713):
        return False, f"bad adapted spans {(d1,d2)}"
    offsets = lam - d2 + 1
    if offsets != 287:
        return False, f"bad offsets {offsets}"
    # sanity: total3 = sum_{end=k}^{lam} C(end-k+2,2)
    s = sum(math.comb(end - k + 2, 2) for end in range(k, lam + 1))
    if s != total3:
        return False, f"sum identity failed {s} != {total3}"
    # per-read fixed-span cost model numbers
    # 3 prefix-sum arrays over L positions, 3 differences per offset
    prefix_arrays = 3
    diffs_per_offset = 3
    if prefix_arrays * L + diffs_per_offset * offsets > 4000:
        # just a sanity upper bound for "O(L)"
        return False, "cost sanity bound failed"
    return True, "C: exact placement counts and fixed-span cost arithmetic verified"


def block_links() -> tuple[bool, str]:
    base = os.path.join(os.path.dirname(__file__))
    text = open(os.path.join(base, os.path.basename(NOTE)), encoding="utf-8").read()
    refs = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "two-block-certificates-506-review.md",
        "verify_506_bl_balanced_o3_witness_cert.py",
    ]
    if MUT:
        refs = refs + ["NONEXISTENT_REF_506.md"]
    missing = [r for r in refs if r not in text]
    if missing:
        return False, f"missing refs in note: {missing}"
    for r in refs:
        if not os.path.exists(os.path.join(base, r)):
            return False, f"missing file: {r}"
    return True, "L: relative links resolve"


def main() -> int:
    blocks = [
        ("W", block_witness),
        ("X", block_exhaust),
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
        # in mutate mode every block must fail
        if len(failed) == len(blocks):
            print(f"OK: --mutate caught {len(failed)}/{len(blocks)} blocks")
            return 1
        print(f"FAIL: --mutate missed blocks: {[n for n,_ in blocks if n not in failed]}")
        return 1
    if failed:
        print(f"FAIL: {len(failed)} block(s) failed: {failed}")
        return 1
    print("OK: bl-balanced O3 witness certificate verified (2 instances, exhaustive two-block, exact counts)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
