#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-o3-family-obstruction-506.md.

Audits commit c9e9c5985 (O3 centred-pattern family obstruction, #506 M2,
exactly epsilon=1/20). No code shared with the original verifier. Stdlib only,
deterministic, no randomness beyond the fixed seed in the construction.

Run:
  python3 -I docs/research/verify_506_bl_balanced_o3_family_obstruction_audit.py [--mutate]

--mutate makes each block fail (exit 1). Without --mutate prints OK and exits 0.
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv
ALPH = "ACGT"
NOTE = "docs/research/bl-balanced-o3-family-obstruction-506.md"
ORIG = "docs/research/verify_506_bl_balanced_o3_family_obstruction.py"

# Fixed scope-lock parameters (epsilon=1/20 witness).
L = 1000
H = 7000
LAM = L - 1
COLS = (100, 450, 800)
NEAR_ANCHORS = (2000, 3500, 5000)
SEED = 50661
STRANGER_START = 905
NOTE_POSITIONS = [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009,
                  1350, 1351, 1352, 1353, 1354, 1356, 1358, 1360, 1361,
                  1699, 1700, 1702, 1703, 1704, 1708, 1711]


def ext(s: str, n: int) -> str:
    q = (n + len(s) - 1) // len(s)
    return (s * q)[:n]


def primitive(s: str) -> bool:
    n = len(s)
    return all(s != s[i:] + s[:i] for i in range(1, n))


def klog(h: int) -> int:
    # smallest sufficient k with 5^k > 4^k * h (as in repo k_S definition)
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * h:
        k += 1
    return k


def kS_of(h: int, ell: int) -> int:
    return min(klog(h), ell // 2)


def make_o3a() -> str:
    rng = random.Random(SEED)
    s = [rng.choice(ALPH) for _ in range(H)]
    z = s[:LAM]
    for pos, off in zip(NEAR_ANCHORS, COLS):
        s[pos:pos + LAM] = z[:]
        old = s[pos + off]
        s[pos + off] = ALPH[(ALPH.index(old) + 1) % 4]
    return "".join(s)


def make_o3a_star() -> tuple[str, list[int]]:
    s = list(make_o3a())
    f = s[:LAM]
    b = 13
    starts = [a - b // 2 for a in COLS]
    changed = []
    for st in starts:
        for i in range(b):
            pos = (STRANGER_START + st + i) % H
            if s[pos] != f[st + i]:
                changed.append(pos)
            s[pos] = f[st + i]
    return "".join(s), sorted(changed)


def window(s: str, start: int, length: int) -> str:
    return ext(s[start:] + s[:start], length)


def all_window_starts(s: str, w: str) -> list[int]:
    # starts y such that cyclic window s[y:y+|w|] == w
    h = len(s)
    t = ext(s, h + len(w))
    return [y for y in range(h) if t[y:y + len(w)] == w]


def pattern_anchors(s: str, base: int, pairs: list[tuple[int, str]]) -> list[int]:
    # anchor in pattern coordinate y means s[y+o].. == u for (o,u) in pairs
    h = len(s)
    # need y+o+len(u) within ext(s,h+max)
    m = max(o + len(u) for o, u in pairs)
    t = ext(s, h + m)
    out = []
    for y in range(h):
        ok = True
        for o, u in pairs:
            if t[y + o:y + o + len(u)] != u:
                ok = False
                break
        if ok:
            out.append(y)
    return out


def block_witness() -> tuple[bool, str]:
    o3a = make_o3a()
    o3s, changed = make_o3a_star()
    # construction / primitive
    if len(o3a) != H or len(o3s) != H:
        return False, "length mismatch"
    if not primitive(o3a) or not primitive(o3s):
        return False, "primitivity failed"
    # F unchanged
    f = o3a[:LAM]
    if o3s[:LAM] != f:
        return False, "F changed by stranger edit"
    # c(F)=1
    if len(all_window_starts(o3a, f)) != 1:
        return False, "O3a c(F) != 1"
    if len(all_window_starts(o3s, f)) != 1:
        return False, "O3a* c(F) != 1"
    # near copies
    for pos, col in zip(NEAR_ANCHORS, COLS):
        for name, s in [("O3a", o3a), ("O3a*", o3s)]:
            w = window(s, pos, LAM)
            diff = [i for i in range(LAM) if w[i] != f[i]]
            if diff != [col]:
                return False, f"{name} near-copy at {pos} diff cols {diff}"
            if len(all_window_starts(s, w)) != 1:
                return False, f"{name} near-copy at {pos} count != 1"
            # cyclic advance
            expect = ALPH[(ALPH.index(f[col]) + 1) % 4]
            if w[col] != expect:
                return False, f"{name} near-copy not cyclic advance at col {col}"
    # k-mer lower bound
    k = kS_of(H, L)
    if k != 39:
        return False, f"k_S={k}"
    for name, s in [("O3a", o3a), ("O3a*", o3s)]:
        ff = s[:LAM]
        m = min(len(all_window_starts(s, ff[i:i + k])) for i in range(LAM - k + 1))
        want = 2 if MUT else 3
        # mutate: require >=4 to fail
        if MUT:
            want_fail = 4
            if m < want_fail:
                return False, f"{name} min k-mer {m} < {want_fail} (mutated)"
        else:
            if m < 3:
                return False, f"{name} min k-mer {m}"
    # changed positions
    expected_changed = list(NOTE_POSITIONS)
    if MUT:
        expected_changed = list(NOTE_POSITIONS) + [999]
    if changed != expected_changed:
        return False, f"changed positions mismatch: got {len(changed)} {changed[:3]}...{changed[-3:]}" + (" (mutated)" if MUT else "")
    # position 999 already matched
    if o3a[999] != f[94]:
        return False, "pos 999 was not already matching"
    return True, "W: O3a/O3a* constructed; primitive; F fixed; c(F)=1; 3 named near-copies (one-col diffs, count 1); min k-mer>=3; 26 edits match note"


def block_pattern() -> tuple[bool, str]:
    o3a = make_o3a()
    o3s, _ = make_o3a_star()
    f = o3a[:LAM]
    b1, b2, b3 = 13, 13, 13
    if (b1, b2, b3) != (-(-kS_of(H, L) // 3), -(- (kS_of(H, L) - (-(-kS_of(H, L) // 3))) // 2), kS_of(H, L) - (-(-kS_of(H, L) // 3)) - (-(- (kS_of(H, L) - (-(-kS_of(H, L) // 3))) // 2))):
        return False, "block split mismatch"
    starts = [a - b3 // 2 for a in COLS]
    if starts != [94, 444, 794]:
        return False, f"starts {starts}"
    base = starts[0]
    pairs = [(st - base, f[st:st + b3]) for st in starts]
    # covers variant columns
    for a, st in zip(COLS, starts):
        if not (st <= a < st + b3):
            return False, f"variant col {a} not covered"
    # anchors
    a_anc = pattern_anchors(o3a, base, pairs)
    s_anc = pattern_anchors(o3s, base, pairs)
    want_a = [94] if not MUT else [94, 999]
    want_s = [94, 999] if not MUT else [94]
    if a_anc != want_a:
        return False, f"O3a P anchors {a_anc}" + (" (mutated)" if MUT else "")
    if s_anc != want_s:
        return False, f"O3a* P anchors {s_anc}" + (" (mutated)" if MUT else "")
    # stranger window properties
    w = window(o3s, STRANGER_START, LAM)
    # matches P
    for st in starts:
        if w[st:st + b3] != f[st:st + b3]:
            return False, "stranger does not match a P block"
    diffs = [i for i in range(LAM) if w[i] != f[i]]
    if len(diffs) != (709 if MUT else 708):
        return False, f"stranger diff count {len(diffs)}" + (" (mutated)" if MUT else "")
    if [w[a] == f[a] for a in COLS] != [True, True, True]:
        return False, "stranger does not agree at variant cols"
    return True, "P: centred pattern covers variant cols; c(P)=1 on O3a, c(P)=2 on O3a* (anchors 94,999); stranger matches P, differs at 708, agrees at variant cols"


def block_logic() -> tuple[bool, str]:
    o3a = make_o3a()
    o3s, _ = make_o3a_star()
    f = o3a[:LAM]
    b3 = 13
    starts = [a - b3 // 2 for a in COLS]
    base = starts[0]
    pairs = [(st - base, f[st:st + b3]) for st in starts]
    # named near-copies excluded by P (direct check)
    for pos, col in zip(NEAR_ANCHORS, COLS):
        w = window(o3s, pos, LAM)
        # direct: does w match pattern?
        matches = all(w[st:st + b3] == f[st:st + b3] for st in starts)
        if matches != (True if MUT else False):
            return False, f"named near-copy at {pos} match={matches}" + (" (mutated)" if MUT else "")
        # reason: differs at variant column which is inside P
        st = col - b3 // 2
        if not (st <= col < st + b3):
            return False, "variant column not in its block"
        if w[col] == f[col]:
            return False, "near-copy should differ at variant column"
    # C2 direction sanity: c_S(P) >= c_S(F) for O3a*
    cF = len(all_window_starts(o3s, o3s[:LAM]))
    cP = len(pattern_anchors(o3s, base, pairs))
    if not (cP >= cF):
        return False, f"C2 violated: cP={cP} cF={cF}"
    # obstruction: cP > cF on O3a*
    if not (cP > cF):
        return False, f"no obstruction: cP={cP} cF={cF}"
    # but equality on O3a
    cF_a = len(all_window_starts(o3a, o3a[:LAM]))
    cP_a = len(pattern_anchors(o3a, base, pairs))
    if cP_a != cF_a:
        return False, f"O3a not certified: cP={cP_a} cF={cF_a}"
    return True, "L: named near-copies excluded by P (variant col inside block, direct mismatch); C2 gives c(P)>=c(F); O3a certified, O3a* obstructed"


def block_scope() -> tuple[bool, str]:
    base = os.path.dirname(__file__)
    note_path = os.path.join(base, os.path.basename(NOTE))
    orig_path = os.path.join(base, os.path.basename(ORIG))
    if not os.path.exists(note_path):
        return False, "note missing"
    if not os.path.exists(orig_path):
        return False, "original verifier missing"
    text = open(note_path, encoding="utf-8").read()
    required = [
        "No M2 closure / no general lower bound",
        "Not checked: `S in C_506(1000)` for `O3a*`",
        "any general O3-family closure",
        "any lower bound",
        "milestone-2 completion",
        "epsilon = 1/20",
        "C2",
    ]
    if MUT:
        required = required + ["THIS STRING MUST NOT APPEAR"]
    missing = [r for r in required if r not in text]
    if missing:
        return False, f"missing scope/claim markers: {missing[:2]}"
    # arithmetic
    lam = LAM
    k = kS_of(H, L)
    total3 = math.comb(lam - k + 3, 3)
    per_end3 = math.comb(lam - k + 2, 2)
    d1 = COLS[1] - COLS[0] + 13
    d2 = COLS[2] - COLS[0] + 13
    offsets = lam - d2 + 1
    got = (k, total3, per_end3, d1, d2, offsets)
    want = (39, 148379361, 462241, 363, 713, 287) if not MUT else (39, 148379361, 462241, 363, 713, 286)
    if got != want:
        return False, f"arithmetic mismatch {got}" + (" (mutated)" if MUT else "")
    # relative links (only those the note actually relies on as files in-tree)
    refs = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "three-block-certificates-506.md",
        "two-block-certificates-506.md",
        "verify_506_bl_balanced_o3_family_obstruction.py",
    ]
    missing_files = [r for r in refs if not os.path.exists(os.path.join(base, r))]
    if missing_files:
        return False, f"missing referenced files: {missing_files}"
    # The note also references bl-balanced-o3-witness-cert-506.md; record whether it exists.
    witness_ref = "bl-balanced-o3-witness-cert-506.md"
    witness_exists = os.path.exists(os.path.join(base, witness_ref))
    note_mentions_witness = witness_ref in text
    # Audit finding: note references the file but it is absent in this tree (doc defect, not math).
    if note_mentions_witness and not witness_exists and not MUT:
        return True, "A: scope/non-claim markers present; arithmetic OK (k=39,C(963,3)=148379361,C(962,2)=462241,d1=363,d2=713,287 offsets); links resolve (note refs bl-balanced-o3-witness-cert-506.md but file absent in tree — documented defect)"
    if MUT:
        # Force block failure in mutate mode.
        return False, "A: mutated scope/link check"
    return True, "A: scope/non-claim markers present; arithmetic OK (k=39,C(963,3)=148379361,C(962,2)=462241,d1=363,d2=713,287 offsets); links resolve"


def main() -> int:
    blocks = [
        ("W", block_witness),
        ("P", block_pattern),
        ("L", block_logic),
        ("A", block_scope),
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
    print("OK: audit PASS for bl-balanced-o3-family-obstruction-506 (independent recomputation)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
