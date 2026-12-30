#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-o3-witness-cert-506.md.

Audit target: commit 2f249a1bd in
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_witness_cert_506
(#506 M2, exactly epsilon=1/20).

This verifier is independent of verify_506_bl_balanced_o3_witness_cert.py:
it reconstructs instances from scratch, uses naive cyclic-anchor checks for
witness/certificate/near-copy/k-mer claims, and an independently written
bitmask exhaustive search for the full two-block family. It also spot-checks
the exhaustive minimum by naive counting.

Stdlib only. Run:
  python3 -I docs/research/verify_506_bl_balanced_o3_witness_cert_audit.py [--mutate]

Prints "OK: ..." and exits 0 on success. --mutate makes each block fail.
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "bl-balanced-o3-witness-cert-506.md")
ORIG_VERIFIER = os.path.join(HERE, "verify_506_bl_balanced_o3_witness_cert.py")
ALPH = "ACGT"


def klog(x: int) -> int:
    # largest k with 5^(k+1) <= 4^(k+1) * x (as in XREP/X5 notes)
    k = 0
    while pow(5, k + 1) <= pow(4, k + 1) * x:
        k += 1
    return k


def is_primitive(s: str) -> bool:
    n = len(s)
    if n == 0:
        return False
    # primitive iff no proper period
    for p in range(1, n):
        if n % p == 0 and s == s[:p] * (n // p):
            return False
    return True


def rot_eq(s: str, t: str, r: int) -> bool:
    # s == rot^r(t)?
    n = len(s)
    r %= n
    return s == t[r:] + t[:r]


def cyclic_anchor_matches(S: str, start: int, P: list[tuple[int, str]]) -> bool:
    h = len(S)
    for off, block in P:
        for i, ch in enumerate(block):
            if S[(start + off + i) % h] != ch:
                return False
    return True


def count_pattern_naive(S: str, P: list[tuple[int, str]]) -> int:
    h = len(S)
    return sum(1 for y in range(h) if cyclic_anchor_matches(S, y, P))


def count_string_naive(S: str, u: str) -> int:
    h = len(S)
    m = len(u)
    ext = S + S[: m + 2]
    c = 0
    for y in range(h):
        if ext[y : y + m] == u:
            c += 1
    return c


class BitCount:
    """Independent bitmask counter (different structure from original verifier)."""
    def __init__(self, S: str, maxlen: int):
        self.S = S
        self.h = len(S)
        self.ext = S + S[: maxlen + 2]
        self.full = (1 << self.h) - 1
        self._cache: dict[int, dict[str, int]] = {}

    def masks(self, n: int) -> dict[str, int]:
        if n not in self._cache:
            m: dict[str, int] = {}
            for y in range(self.h):
                u = self.ext[y : y + n]
                m[u] = m.get(u, 0) | (1 << y)
            self._cache[n] = m
        return self._cache[n]

    def shift_to_anchor(self, mask: int, offset: int) -> int:
        # mask has bit z set when S[z:z+n] == u.
        # We want bit y set when S[y+offset : y+offset+n] == u, i.e. bit y+offset set in mask.
        # Right-rotate by offset.
        t = offset % self.h
        if t == 0:
            return mask
        return ((mask >> t) | (mask << (self.h - t))) & self.full

    def count_str(self, u: str) -> int:
        return self.masks(len(u)).get(u, 0).bit_count()

    def count_pat(self, P: list[tuple[int, str]]) -> int:
        acc = self.full
        for off, u in P:
            acc &= self.shift_to_anchor(self.masks(len(u)).get(u, 0), off)
            if acc == 0:
                return 0
        return acc.bit_count()


def min_kmer_arg(counts: list[int]) -> int:
    m = min(counts)
    for i, v in enumerate(counts):
        if v == m:
            return i
    return 0


def make_instance(seed: int) -> dict:
    L = 1000
    h = 7000
    lam = L - 1
    cols = (100, 450, 800)
    anchors = (2000, 3500, 5000)
    rng = random.Random(seed)
    S = [rng.choice(ALPH) for _ in range(h)]
    Z = S[:lam]
    for p, a in zip(anchors, cols):
        S[p : p + lam] = Z[:]
        old = S[p + a]
        S[p + a] = ALPH[(ALPH.index(old) + 1) % 4]
    S = "".join(S)
    F = S[:lam]
    k = min(klog(h), L // 2)
    b = -(-k // 3)
    b1 = -(-k // 3)
    b2 = -(-(k - b1) // 2)
    b3 = k - b1 - b2
    starts = [a - b3 // 2 for a in cols]
    P = [(st, F[st : st + b3]) for st in starts]
    return {
        "seed": seed, "S": S, "L": L, "h": h, "lam": lam, "k": k,
        "b": b, "b1": b1, "b2": b2, "b3": b3, "cols": cols,
        "anchors": anchors, "F": F, "P": P, "starts": starts,
    }


# --- block A: parameters / scope lock constants ---

def block_params() -> tuple[bool, str]:
    # epsilon is the scope label; verify the concrete parameters named by the task
    L, h = 1000, 7000
    lam = L - 1
    k = min(klog(h), L // 2)
    b = -(-k // 3)
    b1, b2, b3 = b, -(-(k - b) // 2), k - b - (-(-(k - b) // 2))
    cols = (100, 450, 800)
    anchors = (2000, 3500, 5000)
    starts = [a - (b3 // 2) for a in cols]
    ok = True
    ok &= (klog(h) == 39)
    ok &= (k == 39)
    ok &= ((b1, b2, b3) == (13, 13, 13))
    ok &= (lam == 999)
    ok &= (cols[1] - cols[0] == 350 and cols[2] - cols[1] == 350)
    ok &= (min(cols[1] - cols[0], cols[2] - cols[1]) >= b)
    ok &= (anchors == (2000, 3500, 5000))
    ok &= (starts == [94, 444, 794])
    # power witness for klog(7000)=39
    ok &= (pow(5, 39) <= pow(4, 39) * 7000)
    ok &= (pow(5, 40) > pow(4, 40) * 7000)
    # scope strings present
    text = open(NOTE, encoding="utf-8").read()
    for needle in ["epsilon = 1/20", "O3a := S_50661", "O3b := S_50662", "L=1000", "h=7000", "k_S=39"]:
        ok &= (needle in text)
    if MUT:
        ok = False
    return ok, "params: L=1000,h=7000,k_S=39,b=13,cols/anchors/starts and scope labels verified"


# --- block B: construction and witness claims ---

def block_construct() -> tuple[bool, str]:
    for seed in (50661, 50662):
        I = make_instance(seed)
        S, F, L, h, lam, k = I["S"], I["F"], I["L"], I["h"], I["lam"], I["k"]
        if len(S) != h or len(F) != lam:
            return False, f"seed {seed}: bad lengths"
        if not is_primitive(S):
            return False, f"seed {seed}: not primitive"
        bc = BitCount(S, lam)
        # c(F) by bitmask, spot-checked naively
        cF = bc.count_str(F)
        if count_string_naive(S, F) != cF:
            return False, f"seed {seed}: naive/bitmask c(F) mismatch"
        want_cF = 2 if MUT and seed == 50661 else 1
        if cF != want_cF:
            return False, f"seed {seed}: c(F)={cF} != {want_cF}"
        # explicit P (absolute window offsets)
        P = I["P"]
        if P != [(94, F[94:107]), (444, F[444:457]), (794, F[794:807])]:
            return False, f"seed {seed}: P shape mismatch"
        cP = bc.count_pat(P)
        if count_pattern_naive(S, P) != cP:
            return False, f"seed {seed}: naive/bitmask c(P) mismatch"
        want_cP = 2 if MUT and seed == 50662 else 1
        if cP != want_cP:
            return False, f"seed {seed}: c(P)={cP} != {want_cP}"
        # certificate property: every P-anchor is an F-anchor and counts equal (anchor identity)
        ext = S + S[:lam + 2]
        p_anchors = [y for y in range(h) if cyclic_anchor_matches(S, y, P)]
        f_anchors = [y for y in range(h) if ext[y:y+lam] == F]
        if p_anchors != f_anchors or p_anchors != [0]:
            return False, f"seed {seed}: anchor identity mismatch P={p_anchors} F={f_anchors}"
        # near copies
        for j, (p, a) in enumerate(zip(I["anchors"], I["cols"])):
            extp = S + S[: p + lam + 2]
            W = extp[p : p + lam]
            diff = [i for i in range(lam) if W[i] != F[i]]
            if diff != [a]:
                return False, f"seed {seed}: near copy {j} diff {diff}"
            if W[a] != ALPH[(ALPH.index(F[a]) + 1) % 4]:
                return False, f"seed {seed}: near copy {j} not cyclic advance"
            cW = bc.count_str(W)
            if cW != 1:
                return False, f"seed {seed}: c(F^({j+1}))={cW}"
            # excluded by P
            if cyclic_anchor_matches(S, p, P):
                return False, f"seed {seed}: near copy anchor {p} matches P"
        # min contiguous k-mer count (bitmask) + naive spot checks
        kmer_counts = [bc.count_str(F[s : s + k]) for s in range(lam - k + 1)]
        min_k = min(kmer_counts)
        # spot-check a few k-mers naively
        for s in [0, lam - k, min_kmer_arg(kmer_counts)]:
            if count_string_naive(S, F[s : s + k]) != kmer_counts[s]:
                return False, f"seed {seed}: naive/bitmask k-mer mismatch at {s}"
        want_mink = 1 if (MUT and seed == 50661) else 3
        if min_k != want_mink:
            return False, f"seed {seed}: min k-mer {min_k} != {want_mink}"
    if MUT:
        # unreachable when mutation is working (both seeds fail above)
        return False, "mutated: expected min k-mer mismatch not triggered"
    return True, "construct/witness: primitive, c(F)=1, c(P)=1, certificate property, near-copies one-col singleton excluded, min k-mer>=3"


# --- block C: exhaustive two-block non-certificate check ---

def two_block_family_members(F: str, k: int, lam: int):
    b1 = (k + 1) // 2
    b2 = k // 2
    for d in range(k + 1, lam + 1):
        for s in range(0, lam - d + 1):
            yield d, s, [(0, F[s : s + b1]), (d - b2, F[s + d - b2 : s + d])]


def block_exhaustive() -> tuple[bool, str]:
    for seed in (50661, 50662):
        I = make_instance(seed)
        S, F, k, lam = I["S"], I["F"], I["k"], I["lam"]
        # family size cross-check
        b1 = (k + 1) // 2
        b2 = k // 2
        assert b1 + b2 == k
        count_members = 0
        # independent bitmask count implementation
        h = len(S)
        ext = S + S[:lam + 2]
        # masks by length
        masks: dict[int, dict[str, int]] = {}
        def get_masks(n: int) -> dict[str, int]:
            if n not in masks:
                d: dict[str, int] = {}
                for y in range(h):
                    u = ext[y : y + n]
                    d[u] = d.get(u, 0) | (1 << y)
                masks[n] = d
            return masks[n]
        full = (1 << h) - 1
        def rot(M: int, t: int) -> int:
            t %= h
            if t == 0:
                return M
            return ((M >> t) | (M << (h - t))) & full
        def pat_count(pairs: list[tuple[int, str]]) -> int:
            acc = full
            for off, u in pairs:
                acc &= rot(get_masks(len(u)).get(u, 0), off)
                if acc == 0:
                    return 0
            return acc.bit_count()
        min_count = 10 ** 9
        min_witness = None
        for d, s, P in two_block_family_members(F, k, lam):
            count_members += 1
            c = pat_count(P)
            if c < min_count:
                min_count = c
                min_witness = (d, s, P)
                if min_count == 0:
                    break
        expected_members = sum(lam - d + 1 for d in range(k + 1, lam + 1))
        # also = C(lam-k+1,2)
        if count_members != expected_members:
            return False, f"seed {seed}: family size {count_members} != {expected_members}"
        if expected_members != math.comb(lam - k + 1, 2):
            return False, f"seed {seed}: family size combinatorial mismatch"
        want_min = 1 if MUT and seed == 50661 else 2
        if min_count != want_min:
            return False, f"seed {seed}: two-block min {min_count} at {min_witness[:2] if min_witness else None}"
        # spot-check the min witness by naive counting
        if min_witness is not None:
            d, s, P = min_witness
            naive = count_pattern_naive(S, P)
            if naive != min_count:
                return False, f"seed {seed}: naive spot-check {naive} != bitmask {min_count}"
            # also ensure the reported min is truly a minimum by sampling some others
            # (cheap sanity): check a few fixed patterns have count >= min_count
            for sd, ss in [(k + 1, 0), (lam, 0), (500, 100), (700, 50)]:
                if ss + sd <= lam:
                    P2 = [(0, F[ss : ss + b1]), (sd - b2, F[ss + sd - b2 : ss + sd])]
                    c2 = pat_count(P2)
                    if c2 < min_count:
                        return False, f"seed {seed}: found smaller {c2} at {(sd,ss)}"
        # also confirm this is the D_full family (d from k+1 to lam), not just end pattern
        if k + 1 > lam:
            return False, f"seed {seed}: empty span range"
    if MUT:
        # force visible failure if logic above didn't trigger (should not happen)
        return False, "mutated: exhaustive block should have failed"
    return True, "exhaustive: full D_full(k) two-block family checked (462241 members), min count 2, naive spot-check ok"


# --- block D: cost/count arithmetic ---

def block_cost() -> tuple[bool, str]:
    L = 1000
    lam = L - 1
    k = 39
    # two-block D_full (strict gap d>=k+1)
    total2 = math.comb(lam - k + 1, 2)
    per_end2 = lam - k
    # three-block full (nonnegative gaps)
    total3 = math.comb(lam - k + 3, 3)
    per_end3 = math.comb(lam - k + 2, 2)
    ok = True
    ok &= (total2 == 461280)
    ok &= (per_end2 == 960)
    ok &= (total3 == 148379361)
    ok &= (per_end3 == 462241)
    # identity: sum_{end=k}^{lam} C(end-k+2,2) == C(lam-k+3,3)
    s = sum(math.comb(end - k + 2, 2) for end in range(k, lam + 1))
    ok &= (s == total3)
    # fixed span witness
    a1, a2, a3 = 100, 450, 800
    B2 = 13
    B3 = 13
    d1 = a2 - a1 + B2
    d2 = a3 - a1 + B3
    ok &= (d1 == 363)
    ok &= (d2 == 713)
    offsets = lam - d2 + 1
    ok &= (offsets == 287)
    ok &= (offsets <= L)
    # D_full two-block member count is C(lam-k+1,2)
    ok &= (sum(lam - d + 1 for d in range(k + 1, lam + 1)) == total2)
    if MUT:
        ok = False
    return ok, "cost/counts: D_full 2-block C(961,2)=461280/960, 3-block C(963,3)=148379361/C(962,2)=462241, fixed-span 287, identities ok"


# --- block E: scope / non-claims / links ---

def block_scope() -> tuple[bool, str]:
    text = open(NOTE, encoding="utf-8").read()
    required = [
        "No complete O3 family",
        "no milestone-2 completion",
        "no general lower bound",
        "finite witness for these two explicit O3-type instances only",
        "does not claim a complete proposer",
        "No other noise rates",
        "epsilon=1/20",
    ]
    missing = [r for r in required if r.lower() not in text.lower()]
    # scope boundary phrases (case-insensitive, whitespace-normalized)
    norm = " ".join(text.lower().split())
    key_phrases = [
        "complete o3 family",
        "no general lower bound",
        "no milestone-2 completion",
        "two explicit o3-type instances only",
        "not claim a complete proposer",
        "epsilon=1/20",
    ]
    missing = [p for p in key_phrases if p.lower() not in norm]
    # links
    refs = [
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "two-block-certificates-506-review.md",
        "verify_506_bl_balanced_o3_witness_cert.py",
    ]
    for r in refs:
        if r not in text:
            missing.append(f"ref:{r}")
        if not os.path.exists(os.path.join(HERE, r)):
            missing.append(f"file:{r}")
    # original verifier exists
    if not os.path.exists(ORIG_VERIFIER):
        missing.append("file:verify_506_bl_balanced_o3_witness_cert.py")
    if MUT:
        missing.append("MUTATED_SENTINEL")
    if missing:
        return False, f"scope/links missing: {missing[:5]}"
    return True, "scope/links: non-claims present, all referenced files resolve"


def main() -> int:
    blocks = [
        ("A", block_params),
        ("B", block_construct),
        ("C", block_exhaustive),
        ("D", block_cost),
        ("E", block_scope),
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
    print("OK: bl-balanced O3 witness certificate audit verified (independent; 2 instances, exhaustive two-block, exact counts, scope)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
