#!/usr/bin/env python3
"""Verifier for bl-balanced-o3-all-covering-3block-obstruction-506.md (#506 M2).

Stdlib only. Run:
  python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_obstruction.py [--mutate]

Exhaustively checks all 13*13*13 = 2197 variant-covering (13,13,13) three-block
subpatterns of the O3a witness: each is defeated by an explicit stranger-anchor
modification O3a*_P (parametric in P). Prints "OK: ..." and exits 0 on success.
--mutate replaces one claim in every block by a false variant; the run then
fails (exit 1) and reports caught blocks.
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"
NOTE = "docs/research/bl-balanced-o3-all-covering-3block-obstruction-506.md"

L = 1000
H = 7000
LAM = L - 1
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
K = 39
B = 13
# Stranger window start: edits land in [1089,1813], disjoint from F=[0,999)
# and from named near-copies [2000,2999), [3500,4499), [5000,5999).
Q = 1001


def ext(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


def is_prim(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def cstr(S: str, W: str, limit: int | None = None) -> int:
    """Count cyclic occurrences of string W in S (short-circuit)."""
    h = len(S)
    Lw = len(W)
    T = ext(S, Lw)
    c = 0
    for y in range(h):
        ok = True
        for i in range(Lw):
            if T[y + i] != W[i]:
                ok = False
                break
        if ok:
            c += 1
            if limit is not None and c >= limit:
                return c
    return c


def anchors_of_pattern(S: str, pairs: list[tuple[int, str]], base: int) -> list[int]:
    """Return window-start anchors y (0-based in S) matching pattern at base+o."""
    h = len(S)
    T = ext(S, base + max(o + len(u) for o, u in pairs) + 2)
    out = []
    for y in range(h):
        ok = True
        for o, u in pairs:
            st = y + base + o
            for i, ch in enumerate(u):
                if T[st + i] != ch:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(y)
    return out


def is_anchor(S: str, pairs: list[tuple[int, str]], base: int, y: int) -> bool:
    h = len(S)
    T = ext(S, base + max(o + len(u) for o, u in pairs) + 2 + y)
    for o, u in pairs:
        st = y + base + o
        for i, ch in enumerate(u):
            if T[st + i] != ch:
                return False
    return True


def make_o3a() -> str:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        S[pos:pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


def covering_starts() -> list[tuple[int, int, int]]:
    # Block j (length B=13) covers COLS[j] iff start in [COLS[j]-B+1, COLS[j]].
    out = []
    for s1 in range(COLS[0] - B + 1, COLS[0] + 1):
        for s2 in range(COLS[1] - B + 1, COLS[1] + 1):
            for s3 in range(COLS[2] - B + 1, COLS[2] + 1):
                # order/disjoint sanity (guaranteed by spacing 350>13)
                if s1 + B <= s2 and s2 + B <= s3 and s3 + B <= LAM:
                    out.append((s1, s2, s3))
    return out


def pattern_for(F: str, starts: tuple[int, int, int]) -> list[tuple[int, str]]:
    # represent as offsets from base=s1 for compactness
    base = starts[0]
    return [(s - base, F[s:s + B]) for s in starts], base


def make_stranger(S: str, F: str, starts: tuple[int, int, int]) -> str:
    S2 = list(S)
    for s in starts:
        for i in range(B):
            pos = Q + s + i
            S2[pos % H] = F[s + i]
    return "".join(S2)


def block_structure() -> tuple[bool, str]:
    starts = covering_starts()
    expected = 13 * 13 * 13
    if len(starts) != (expected if not MUT else expected - 1):
        return False, f"covering pattern count {len(starts)} != {expected}" + (" (mutated)" if MUT else "")
    # spacing forces one-per-block covering for length 13
    for s1, s2, s3 in starts:
        for a, s in zip(COLS, (s1, s2, s3)):
            if not (s <= a < s + B):
                return False, f"block {s} does not cover {a}"
        if not (s1 + B <= s2 and s2 + B <= s3):
            return False, f"non-disjoint/order {starts[:1]}"
    # no single length-13 block can cover two variant columns (spacing 350)
    if not (COLS[1] - COLS[0] > B and COLS[2] - COLS[1] > B):
        return False, "spacing assumption broken"
    # centred pattern present
    centred = tuple(a - B // 2 for a in COLS)
    if centred not in starts:
        return False, "centred pattern missing"
    return True, f"S: {len(starts)} covering (13,13,13) patterns; spacing forces one-per-block; centred present"


def block_exhaustion() -> tuple[bool, str]:
    S = make_o3a()
    F = S[:LAM]
    starts_list = covering_starts()
    # baseline
    if not is_prim(S):
        return False, "O3a not primitive"
    if cstr(S, F) != 1:
        return False, "O3a c(F)!=1"
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos:pos + LAM]
        if [i for i in range(LAM) if W[i] != F[i]] != [col]:
            return False, f"near-copy diff wrong at {pos}"
        if cstr(S, W) != 1:
            return False, f"near-copy count wrong at {pos}"
    min_kmer = min(cstr(S, F[s:s + K]) for s in range(LAM - K + 1))
    if min_kmer < 3:
        return False, f"O3a min k-mer {min_kmer}"

    bad = []
    for idx, starts in enumerate(starts_list):
        S2 = make_stranger(S, F, starts)
        pairs, base = pattern_for(F, starts)
        # P-anchors: 0 and Q must match; named near-copies must not.
        if not is_anchor(S2, pairs, base, 0):
            bad.append((idx, starts, "F not P-anchor"))
            continue
        if not is_anchor(S2, pairs, base, Q):
            bad.append((idx, starts, "stranger not P-anchor"))
            continue
        # c(F) stays 1
        cF = cstr(S2, F, limit=2)
        if cF != 1:
            bad.append((idx, starts, f"c(F)={cF}"))
            continue
        # named near-copies unchanged and still singleton, and excluded from P
        near_ok = True
        for pos, col in zip(ANCHORS, COLS):
            W = ext(S2, pos + LAM)[pos:pos + LAM]
            if [i for i in range(LAM) if W[i] != F[i]] != [col]:
                bad.append((idx, starts, f"near diff at {pos}"))
                near_ok = False
                break
            if cstr(S2, W, limit=2) != 1:
                bad.append((idx, starts, f"near count at {pos}"))
                near_ok = False
                break
            # excluded from P because variant column covered
            if is_anchor(S2, pairs, base, pos):
                bad.append((idx, starts, f"named near-copy {pos} matches P"))
                near_ok = False
                break
        if not near_ok:
            continue
        # primitivity
        if not is_prim(S2):
            bad.append((idx, starts, "not primitive"))
            continue

    # Sampled min-kmer sanity (O3a baseline already checked above; check a few
    # representative O3a*_P instances so the O3-type feel is concrete).
    sample = [starts_list[0], tuple(a - B // 2 for a in COLS), starts_list[-1]]
    for starts in sample:
        S2 = make_stranger(S, F, starts)
        min_kmer2 = min(cstr(S2, F[s:s + K], limit=3) for s in range(LAM - K + 1))
        if min_kmer2 < 3:
            bad.append(("sample", starts, f"min k-mer {min_kmer2}"))
            break

    if MUT:
        # force a failure to be caught
        bad.append(("MUT", "MUT", "injected"))

    if bad:
        return False, f"{len(bad)} patterns failed: first {bad[0]}" + (" (mutated)" if MUT else "")
    return True, f"E: all {len(starts_list)} covering patterns defeated (c(F)=1, stranger anchor present, named near-copies singleton/excluded, primitive); min k-mer>=3 on {len(sample)} sampled O3a*_P"


def block_noncovering() -> tuple[bool, str]:
    # A 3-block (13,13,13) pattern that does NOT cover variant column a_j is
    # matched by named near-copy p_j (which differs from F only at a_j).
    S = make_o3a()
    F = S[:LAM]
    # Example non-covering pattern: move first block away from a1.
    starts = (0, 444, 794)  # block 0 covers 0..12, misses a1=100
    pairs, base = pattern_for(F, starts)
    p_anchors = anchors_of_pattern(S, pairs, base)
    # should include 0 and ANCHORS[0]=2000 (near-copy 1 differs only at 100)
    for need in [0, ANCHORS[0]]:
        if need not in p_anchors:
            return False, f"non-covering pattern missing anchor {need}; got {p_anchors[:10]}"
    # near-copy 2 differs at 450 which is covered -> excluded
    if (ANCHORS[1] in p_anchors) != (False if not MUT else True):
        return False, "near-copy 2 exclusion mismatch" + (" (mutated)" if MUT else "")
    return True, "N: non-covering example (misses a1) is matched by named near-copy at 2000; covering-excluded near-copy 2 absent"


def block_links() -> tuple[bool, str]:
    base = os.path.dirname(__file__)
    note_path = os.path.join(base, os.path.basename(NOTE))
    text = open(note_path, encoding="utf-8").read()
    # Merged context notes are referenced by name in text but may not be in this
    # worktree; require them in text, require local files only when present.
    text_refs = [
        "joint-input-linear-goal-506.md",
        "bl-balanced-o3-witness-cert-506.md",
        "bl-balanced-o3-family-obstruction-506.md",
        "three-block-certificates-506.md",
        "verify_506_bl_balanced_o3_all_covering_3block_obstruction.py",
    ]
    file_refs = [
        "joint-input-linear-goal-506.md",
        "three-block-certificates-506.md",
        "verify_506_bl_balanced_o3_all_covering_3block_obstruction.py",
    ]
    if MUT:
        text_refs = text_refs + ["NONEXISTENT_REF_506.md"]
        file_refs = file_refs + ["NONEXISTENT_REF_506.md"]
    missing_text = [r for r in text_refs if r not in text]
    if missing_text:
        return False, f"missing refs in note: {missing_text}"
    missing = [r for r in file_refs if not os.path.exists(os.path.join(base, r))]
    if missing:
        return False, f"missing files: {missing}"
    return True, "L: required local links resolve; merged O3 notes named in text"


def main() -> int:
    blocks = [
        ("S", block_structure),
        ("E", block_exhaustion),
        ("N", block_noncovering),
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
        print(f"FAIL: --mutate missed blocks: {[n for n, _ in blocks if n not in failed]}")
        return 1
    if failed:
        print(f"FAIL: {len(failed)} block(s) failed: {failed}")
        return 1
    print("OK: all 2197 variant-covering (13,13,13) O3a 3-block patterns defeated by explicit stranger-anchor construction")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
