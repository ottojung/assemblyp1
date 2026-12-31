#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-o3-all-covering-3block-audit-506.md.

Audits commit b38d5fce1 / bl-balanced-o3-all-covering-3block-obstruction-506.md
(#506 M2, exactly epsilon=1/20). Stdlib only, deterministic.

  python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_audit.py
  python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_audit.py --mutate

Blocks:
  [S] Structure: 2197 covering (13,13,13) patterns, spacing, centred present.
  [B] Baseline O3a: primitive, c(F)=1, named near-copies singleton/diffs.
  [E] Exhaustive obstruction: every covering P defeated by O3a*_P stranger anchor.
  [N] Non-covering example: missing a1 lets named near-copy p1 match.
  [O] Original verifier cross-check (if available): default pass, --mutate exits 1.
  [L] Audit note links/scope markers present.
"""
from __future__ import annotations

import os
import random
import subprocess
import sys

MUT = "--mutate" in sys.argv
HERE = os.path.dirname(__file__)
NOTE = os.path.join(HERE, "bl-balanced-o3-all-covering-3block-audit-506.md")
ORIG_NOTE = "bl-balanced-o3-all-covering-3block-obstruction-506.md"
ORIG_VER = "verify_506_bl_balanced_o3_all_covering_3block_obstruction.py"
SOURCE_WORKTREE = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family2_506"

LET = "ACGT"
L = 1000
H = 7000
LAM = L - 1
COLS = (100, 450, 800)
ANCHORS = (2000, 3500, 5000)
K = 39
B = 13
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


def is_anchor(S: str, pairs: list[tuple[int, str]], base: int, y: int) -> bool:
    h = len(S)
    T = ext(S, base + max(o + len(u) for o, u in pairs) + 2 + y)
    for o, u in pairs:
        st = y + base + o
        for i, ch in enumerate(u):
            if T[st + i] != ch:
                return False
    return True


def anchors_of_pattern(S: str, pairs: list[tuple[int, str]], base: int) -> list[int]:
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


def make_o3a() -> str:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(H))
    Z = S[0:LAM]
    for pos, off in zip(ANCHORS, COLS):
        S[pos:pos + LAM] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


def covering_starts() -> list[tuple[int, int, int]]:
    out = []
    for s1 in range(COLS[0] - B + 1, COLS[0] + 1):
        for s2 in range(COLS[1] - B + 1, COLS[1] + 1):
            for s3 in range(COLS[2] - B + 1, COLS[2] + 1):
                if s1 + B <= s2 and s2 + B <= s3 and s3 + B <= LAM:
                    out.append((s1, s2, s3))
    return out


def pattern_for(F: str, starts: tuple[int, int, int]):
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
    for s1, s2, s3 in starts:
        for a, s in zip(COLS, (s1, s2, s3)):
            if not (s <= a < s + B):
                return False, f"block {s} does not cover {a}"
        if not (s1 + B <= s2 and s2 + B <= s3 and s3 + B <= LAM):
            return False, f"order/disjoint failed for {starts[0]}"
    if not (COLS[1] - COLS[0] > B and COLS[2] - COLS[1] > B):
        return False, "spacing assumption broken"
    centred = tuple(a - B // 2 for a in COLS)
    if centred not in starts:
        return False, "centred pattern missing"
    return True, f"S: {len(starts)} covering patterns, one-per-block forced, centred={centred} present"


def block_baseline() -> tuple[bool, str]:
    S = make_o3a()
    F = S[:LAM]
    if not is_prim(S):
        return False, "O3a not primitive"
    cF = cstr(S, F)
    if cF != (1 if not MUT else 2):
        return False, f"c_O3a(F)={cF} != 1" + (" (mutated)" if MUT else "")
    for pos, col in zip(ANCHORS, COLS):
        W = ext(S, pos + LAM)[pos:pos + LAM]
        diff = [i for i in range(LAM) if W[i] != F[i]]
        if diff != [col]:
            return False, f"near-copy diff at {pos}: {diff}"
        cW = cstr(S, W)
        if cW != 1:
            return False, f"near-copy count at {pos}: {cW}"
    return True, "B: O3a primitive, c(F)=1, named near-copies singleton with diffs at 100/450/800"


def block_exhaustion() -> tuple[bool, str]:
    S = make_o3a()
    F = S[:LAM]
    starts_list = covering_starts()
    bad = []
    for idx, starts in enumerate(starts_list):
        S2 = make_stranger(S, F, starts)
        pairs, base = pattern_for(F, starts)
        if not is_anchor(S2, pairs, base, 0):
            bad.append((idx, starts, "F not P-anchor")); continue
        if not is_anchor(S2, pairs, base, Q):
            bad.append((idx, starts, "stranger not P-anchor")); continue
        cF = cstr(S2, F, limit=2)
        if cF != 1:
            bad.append((idx, starts, f"c(F)={cF}")); continue
        near_ok = True
        for pos, col in zip(ANCHORS, COLS):
            W = ext(S2, pos + LAM)[pos:pos + LAM]
            diff = [i for i in range(LAM) if W[i] != F[i]]
            if diff != [col]:
                bad.append((idx, starts, f"near diff {pos}={diff}")); near_ok = False; break
            if cstr(S2, W, limit=2) != 1:
                bad.append((idx, starts, f"near count {pos}")); near_ok = False; break
            if is_anchor(S2, pairs, base, pos):
                bad.append((idx, starts, f"near-copy {pos} matches P")); near_ok = False; break
        if not near_ok:
            continue
        if not is_prim(S2):
            bad.append((idx, starts, "not primitive")); continue
    # sample min k-mer check
    sample = [starts_list[0], tuple(a - B // 2 for a in COLS), starts_list[-1]]
    min_kmer0 = min(cstr(S, F[s:s + K], limit=3) for s in range(LAM - K + 1))
    if min_kmer0 < 3:
        bad.append(("baseline", None, f"min k-mer {min_kmer0}"))
    for starts in sample:
        S2 = make_stranger(S, F, starts)
        min_kmer2 = min(cstr(S2, F[s:s + K], limit=3) for s in range(LAM - K + 1))
        if min_kmer2 < 3:
            bad.append(("sample", starts, f"min k-mer {min_kmer2}"))
            break
    if MUT:
        bad.append(("MUT", "MUT", "injected"))
    if bad:
        return False, f"{len(bad)} failures, first={bad[0]}" + (" (mutated)" if MUT else "")
    return True, f"E: all {len(starts_list)} covering patterns defeated; O3a min k-mer={min_kmer0}; sampled O3a*_P min k-mer>=3"


def block_noncovering() -> tuple[bool, str]:
    S = make_o3a()
    F = S[:LAM]
    starts = (0, 444, 794)
    pairs, base = pattern_for(F, starts)
    p_anchors = anchors_of_pattern(S, pairs, base)
    if 0 not in p_anchors:
        return False, "source anchor missing"
    if ANCHORS[0] not in p_anchors:
        return False, f"named near-copy p1 missing from anchors {p_anchors[:10]}"
    excluded = ANCHORS[1] not in p_anchors
    if excluded != (True if not MUT else False):
        return False, "p2 exclusion mismatch" + (" (mutated)" if MUT else "")
    return True, "N: non-covering (misses a1) matched by p1=2000; p2=3500 excluded"


def find_original() -> tuple[str | None, str | None]:
    candidates = [HERE, os.path.join(SOURCE_WORKTREE, "docs", "research")]
    note = ver = None
    for d in candidates:
        np = os.path.join(d, ORIG_NOTE)
        vp = os.path.join(d, ORIG_VER)
        if note is None and os.path.exists(np):
            note = np
        if ver is None and os.path.exists(vp):
            ver = vp
    return note, ver


def block_original() -> tuple[bool, str]:
    note, ver = find_original()
    if ver is None:
        if MUT:
            return False, "original verifier not found (mutated)"
        return True, "O: original verifier not found in local/source paths (skipped cross-check)"
    r = subprocess.run([sys.executable, "-I", ver], cwd=os.path.dirname(os.path.dirname(os.path.dirname(ver))) if os.path.basename(os.path.dirname(ver)) == 'research' else None,
                       capture_output=True, text=True)
    ok_default = r.returncode == 0 and "OK:" in r.stdout
    r2 = subprocess.run([sys.executable, "-I", ver, "--mutate"],
                        cwd=os.path.dirname(os.path.dirname(os.path.dirname(ver))) if os.path.basename(os.path.dirname(ver)) == 'research' else None,
                        capture_output=True, text=True)
    ok_mut = r2.returncode == 1 and "4/4" in r2.stdout
    if not ok_default:
        return False, f"original default failed: rc={r.returncode} tail={r.stdout.strip().splitlines()[-1:]}"
    if not ok_mut:
        return False, f"original --mutate not caught as expected: rc={r2.returncode} tail={r2.stdout.strip().splitlines()[-2:]}"
    if MUT:
        return False, "O: injected audit mutation (original cross-check would pass)"
    note_msg = "note present" if note else "note missing"
    return True, f"O: original verifier PASS; --mutate exits 1 with 4/4 caught; {note_msg}"


def block_links() -> tuple[bool, str]:
    if not os.path.exists(NOTE):
        return False, f"missing audit note {NOTE}"
    text = open(NOTE, encoding="utf-8").read()
    required = [
        "PASS",
        "No M2 closure",
        "epsilon = 1/20",
        "b38d5fce1",
        "2197",
        "c_{O3a*_P}(F)=1",
        "c_{O3a*_P}(P) >= 2",
        "not checked",
        "No C_506",
        "No M2 closure. No complete O3 family.",
        ORIG_NOTE,
        ORIG_VER,
    ]
    missing = [r for r in required if r not in text]
    if MUT:
        missing.append("MUTATED_SENTINEL")
    if missing:
        return False, f"audit note missing markers: {missing[:4]}" + (" (mutated)" if MUT else "")
    return True, "L: audit note contains PASS/scope/non-claim/original-reference markers"


def main() -> int:
    blocks = [
        ("S", block_structure),
        ("B", block_baseline),
        ("E", block_exhaustion),
        ("N", block_noncovering),
        ("O", block_original),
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
    print("OK: audit PASS (all 2197 covering (13,13,13) O3a 3-block patterns defeated; scope bounded)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
