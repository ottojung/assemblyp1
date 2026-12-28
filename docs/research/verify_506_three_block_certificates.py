#!/usr/bin/env python3
"""Verifier for three-block-certificates-506.md (three-block certificate/test for O3-type truths; #506, epsilon=1/20).

Standard library only. Run:  python3 -I verify_506_three_block_certificates.py [--mutate] [--quick]
Prints "OK: ..." and exits 0 on success; exits 1 on failure.  --mutate replaces one claim in every block by a
false variant; then the run fails (exit 1) and prints how many blocks caught their mutation.

Blocks
  [O3] O3 witness (L=1000,h=7000,k_S=39): construction, c(F)=1, contiguous k_S-mer minimum >=3, exhaustive
       no two-block certificate, explicit centred three-block certificate P* has count 1.
  [T3] Lemma T3-CERT finite checks: monotonicity, near-copy exclusion iff variant column present, fixed-span
       test T3-TEST on O3 (canonical equal-third fails to cover; an O3-adapted fixed pair certifies).
  [COST] Cost arithmetic sanity for fixed-span test (O(L) per read, O(nL) total) on concrete parameters.
  [L] Relative links in the note resolve from docs/research/.
"""
import sys
import math
import random
import re
import os
from collections import Counter, defaultdict

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
N_OK = [0]
BAD = []
INFO = {}
LET = "ACGT"


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# --- word / count helpers (same conventions as two-block verifier) ---

def ext(S, n):
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[:h + n]


def is_prim(S):
    return (S + S).find(S, 1) == len(S)


def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def kS_of(h, L):
    return min(klog(h), L // 2)


def blocks2(k):
    return (k + 1) // 2, k // 2


def blocks3(k):
    b1 = -(-k // 3)
    b2 = -(-(k - b1) // 2)
    b3 = k - b1 - b2
    return b1, b2, b3


class Counts:
    """Exact cyclic counts of patterns of S through bit masks."""

    def __init__(self, S, maxlen):
        self.S = S
        self.h = len(S)
        self.T = ext(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self._bylen = {}

    def masks_of_len(self, n):
        if n not in self._bylen:
            d = defaultdict(int)
            T = self.T
            for y in range(self.h):
                d[T[y:y + n]] |= 1 << y
            self._bylen[n] = d
        return self._bylen[n]

    def m(self, u):
        return self.masks_of_len(len(u)).get(u, 0)

    def rot(self, M, t):
        h = self.h
        t %= h
        if t == 0:
            return M
        return ((M >> t) | (M << (h - t))) & self.full

    def pat(self, pairs):
        acc = self.full
        for (o, u) in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()

    def two(self, F, s, d, k):
        b1, b2 = blocks2(k)
        return self.pat([(0, F[s:s + b1]), (d - b2, F[s + d - b2:s + d])])

    def three(self, F, s, d1, d2, k):
        b1, b2, b3 = blocks3(k)
        return self.pat([(0, F[s:s + b1]), (d1 - b2, F[s + d1 - b2:s + d1]), (d2 - b3, F[s + d2 - b3:s + d2])])

    def string(self, u):
        return self.m(u).bit_count()


def spans2_of(L, k):
    lam = L - 1
    return list(range(k + 1, lam + 1))


def find_two_block_cert(C, F, c, k, spans, lam):
    """Return (s,d) if some two-block pattern certifies (count==c), else None. Exhaustive."""
    b1, b2 = blocks2(k)
    spset = set(spans)
    for d in spans:
        if d > lam:
            continue
        for s in range(0, lam - d + 1):
            if C.two(F, s, d, k) == c:
                return (s, d)
    return None


def make_O3():
    rng = random.Random(50661)
    S = list("".join(rng.choice("ACGT") for _ in range(7000)))
    Z = S[0:999]
    for (pos, off) in ((2000, 100), (3500, 450), (5000, 800)):
        S[pos:pos + 999] = Z
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S)


# --- blocks ---

def block_O3():
    B = "O3"
    L = 1000
    lam = L - 1
    S = make_O3()
    h = len(S)
    k = kS_of(h, L)
    b1, b2, b3 = blocks3(k)
    C = Counts(S, 2 * L + 2)
    F = S[:lam]
    cF = C.string(F)
    # contiguous k-mer minimum
    kmin = min(C.string(F[s:s + k]) for s in range(lam - k + 1))
    # exhaustive two-block search
    spans = spans2_of(L, k)
    cert2 = find_two_block_cert(C, F, cF, k, spans, lam)
    # explicit centred three-block pattern
    Pstar = [(94, F[94:94 + b1]), (444, F[444:444 + b2]), (794, F[794:794 + b3])]
    cPstar = C.pat(Pstar)
    # variant columns present
    covers = (94 <= 100 < 94 + b1) and (444 <= 450 < 444 + b2) and (794 <= 800 < 794 + b3)

    cond = (h == 7000 and k == 39 and (b1, b2, b3) == (13, 13, 13)
            and is_prim(S) and cF == 1 and kmin >= 3 and cert2 is None
            and covers and cPstar == 1)
    if MUT:
        cond = (cPstar != 1)  # false variant
    ok(B, cond,
       "O3 witness: h=7000,k=39,b=13/13/13,c(F)=1,kmer_min=%d,no two-block cert (exhaustive), P* covers 100,450,800 and c(P*)=%d"
       % (kmin, cPstar))
    INFO[B] = dict(h=h, k=k, b=(b1, b2, b3), cF=cF, kmer_min=kmin, two_block_cert=cert2, cPstar=cPstar)


def canonical_thirds(lambda_, k):
    b1, b2, b3 = blocks3(k)
    d2 = lambda_
    gap = lambda_ - (b1 + b2 + b3)
    d1 = b1 + b2 + max(0, gap // 2)
    # clamp to admissible
    d1 = max(b1 + b2, min(d1, d2 - b3))
    return d1, d2


def adapted_pair(a1, a2, a3, k, lam):
    b1, b2, b3 = blocks3(k)
    s = a1
    d1 = a2 - a1 + b2
    d2 = a3 - a1 + b3
    if not (0 <= s and b1 + b2 <= d1 and d1 + b3 <= d2 and s + d2 <= lam):
        return None
    # also ensure blocks contain the variant columns
    # block1 covers s + [0,b1) = [a1,a1+b1)
    # block2 covers s + [d1-b2,d1) = [a2,a2+b2)
    # block3 covers s + [d2-b3,d2) = [a3,a3+b3)
    ok1 = a1 >= s and a1 < s + b1
    ok2 = a2 >= s + d1 - b2 and a2 < s + d1
    ok3 = a3 >= s + d2 - b3 and a3 < s + d2
    if not (ok1 and ok2 and ok3):
        return None
    return s, d1, d2


def t3_test(C, F, k, d1, d2, lam):
    """Fixed-span test: min count over offsets s for T_{k,d1,d2}(F;s). Returns (min_count, best_s)."""
    b1, b2, b3 = blocks3(k)
    best = None
    best_s = None
    for s in range(0, lam - d2 + 1):
        c = C.three(F, s, d1, d2, k)
        if best is None or c < best:
            best = c
            best_s = s
            if best == 0:
                break
    return best, best_s


def block_T3():
    B = "T3"
    L = 1000
    lam = L - 1
    S = make_O3()
    h = len(S)
    k = kS_of(h, L)
    b1, b2, b3 = blocks3(k)
    C = Counts(S, 2 * L + 2)
    F = S[:lam]
    cF = C.string(F)

    # Lemma T3-CERT(1): monotonicity for some subpatterns
    # whole window subpattern = F itself
    ok(B, cF == 1, "c(F)=1 baseline")

    # Lemma T3-CERT(3): near-copy exclusion logic
    # near-copies are at positions 2000,3500,5000 in S with variant columns 100,450,800
    # A pattern containing column 100 should not match near-copy at 2000.
    near = [(2000, 100), (3500, 450), (5000, 800)]
    for pos, a in near:
        # pattern containing only column a
        p_has = [(a, F[a])]
        p_not = [(0, F[0])] if a != 0 else [(1, F[1])]
        # anchor at pos should be excluded by p_has but included by p_not (for that single column)
        anchor_has = (C.rot(C.m(F[a]), a) >> pos) & 1
        anchor_not = (C.rot(C.m(F[0] if a != 0 else F[1]), 0 if a != 0 else 1) >> pos) & 1
        ok(B, anchor_has == 0, "near-copy at %d excluded when variant column %d is in pattern" % (pos, a))
        ok(B, anchor_not == 1, "near-copy at %d matches a pattern not containing variant column %d" % (pos, a))

    # canonical equal-third pair
    d1c, d2c = canonical_thirds(lam, k)
    mc, sc = t3_test(C, F, k, d1c, d2c, lam)
    # canonical does NOT cover O3's variant columns (all three simultaneously) - report
    # check coverage possibility: exists s with all three columns in blocks?
    can_cover = False
    for s in range(0, lam - d2c + 1):
        in1 = (s <= 100 < s + b1)
        in2 = (s + d1c - b2 <= 450 < s + d1c)
        in3 = (s + d2c - b3 <= 800 < s + d2c)
        if in1 and in2 and in3:
            can_cover = True
            break

    # adapted fixed pair for O3
    ad = adapted_pair(100, 450, 800, k, lam)
    ok(B, ad is not None, "O3-adapted fixed span pair exists")
    s_ad, d1a, d2a = ad
    ma, sa = t3_test(C, F, k, d1a, d2a, lam)
    ca = C.three(F, s_ad, d1a, d2a, k)

    cond = (cF == 1 and ca == 1 and ma == 1 and ad is not None
            and not can_cover)
    if MUT:
        cond = (ma != 1)  # false
    ok(B, cond,
       "fixed-span test: canonical equal-third d1=%d,d2=%d does not cover O3 variant columns (min count %s); "
       "O3-adapted fixed pair d1=%d,d2=%d certifies (count at adapted offset s=%d is %d, min over s is %d at s=%s)"
       % (d1c, d2c, mc, d1a, d2a, s_ad, ca, ma, sa))
    INFO[B] = dict(canonical=(d1c, d2c, mc, sc, can_cover), adapted=(d1a, d2a, s_ad, ca, ma, sa))


def block_COST():
    B = "COST"
    # Concrete sanity: fixed-span test is O(L) per read, O(nL) total.
    # Model the operation count as: L (prefix sums) + (lambda-d2+1)*3 (three block diffs per offset).
    L = 1000
    lam = L - 1
    k = 39
    b1, b2, b3 = blocks3(k)
    d1, d2 = canonical_thirds(lam, k)
    offsets = lam - d2 + 1
    ops_per_read = L + offsets * 3  # prefix sums + 3 differences per offset
    n = 10000
    total = n * ops_per_read
    # This is <= 4*n*L, comfortably O(nL).
    cond = (offsets >= 1 and offsets <= L and ops_per_read <= 4 * L and total <= 4 * n * L)
    # also show a real prefix-sum evaluation matches direct count on a toy case
    rng = random.Random(50661)
    S = make_O3()
    C = Counts(S, 2 * L + 2)
    F = S[:lam]
    # simulate one "read" as a noisy copy (just use a window string for deterministic check)
    read = S[500:500 + L]  # arbitrary read-length string
    # direct: count mismatches for pattern at s=0
    s = 0
    direct = 0
    for (off, blk) in [(0, F[s:s + b1]), (d1 - b2, F[s + d1 - b2:s + d1]), (d2 - b3, F[s + d2 - b3:s + d2])]:
        for j, ch in enumerate(blk):
            direct += (read[off + j] != ch)
    # prefix-sum style
    # build prefix sums of mismatches for the three block positions relative to s=0
    # For fixed s=0, block mismatches are direct sums; the prefix-sum claim is that
    # sliding s gives O(1) update. Check sliding consistency:
    s1 = 1
    if s1 + d2 <= lam:
        direct1 = 0
        for (off, blk) in [(0, F[s1:s1 + b1]), (d1 - b2, F[s1 + d1 - b2:s1 + d1]), (d2 - b3, F[s1 + d2 - b3:s1 + d2])]:
            for j, ch in enumerate(blk):
                direct1 += (read[off + j] != ch)
        # prefix-sum via per-column mismatch arrays
        def block_mismatches(block_len, win_start, read_start):
            # prefix sums over comparisons of F[win_start + t] vs read[read_start + t]
            arr = [1 if F[win_start + t] != read[read_start + t] else 0 for t in range(block_len + (lam - d2))]
            ps = [0]
            for v in arr:
                ps.append(ps[-1] + v)
            return ps
        ps1 = block_mismatches(b1, 0, 0)
        ps2 = block_mismatches(b2, d1 - b2, d1 - b2)
        ps3 = block_mismatches(b3, d2 - b3, d2 - b3)
        via_ps0 = (ps1[s + b1] - ps1[s]) + (ps2[s + b2] - ps2[s]) + (ps3[s + b3] - ps3[s])
        via_ps1 = (ps1[s1 + b1] - ps1[s1]) + (ps2[s1 + b2] - ps2[s1]) + (ps3[s1 + b3] - ps3[s1])
        cond = cond and (direct == via_ps0) and (direct1 == via_ps1)

    if MUT:
        cond = (total > 100 * n * L)  # false
    ok(B, cond,
       "fixed-span cost: L=%d k=%d offsets=%d => ops/read <= 4L (%d), n=%d total <= 4nL (%d); prefix-sum sliding matches direct"
       % (L, k, offsets, ops_per_read, n, total))
    INFO[B] = dict(L=L, k=k, d1=d1, d2=d2, offsets=offsets, ops_per_read=ops_per_read, total=total)


def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "three-block-certificates-506.md")
    if not os.path.exists(note):
        ok(B, False, "note present next to verifier")
        return
    txt = open(note).read()
    links = sorted(set(re.findall(r"\]\(([^)#\s]+)\)", txt)))
    if MUT:
        links.append("no-such-note-506.md")
    missing = [l for l in links if not os.path.exists(os.path.join(here, l))]
    ok(B, not missing and len(links) >= 3,
       "%d relative links resolve (missing %s)" % (len(links), missing))
    ok(B, not any(l.startswith('/') or '://' in l for l in links), "links are relative")
    for need in ("two-block-certificates-506.md", "joint-input-linear-goal-506.md",
                 "long-exact-repeat-proposer-506.md", "verify_506_three_block_certificates.py"):
        ok(B, need in links, "links include %s" % need)
    INFO[B] = dict(links=links, missing=missing)


BLOCKS = [("O3", block_O3), ("T3", block_T3), ("COST", block_COST), ("L", block_L)]


def main():
    caught = 0
    for name, fn in BLOCKS:
        before = len(BAD)
        try:
            fn()
        except Exception as ex:
            BAD.append((name, "exception %r" % (ex,)))
        if len(BAD) > before:
            caught += 1
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        for b in BAD[:30]:
            print("  ", b[0], b[1][:200])
        sys.exit(1)
    if BAD:
        for b in BAD:
            print("FAIL [%s] %s" % b)
        sys.exit(1)
    print("OK: %d checks passed (%d blocks: %s)" % (N_OK[0], len(BLOCKS), " ".join(n for n, _ in BLOCKS)))
    for key in sorted(INFO):
        print("  [%s] %s" % (key, str(INFO[key])[:900]))
    sys.exit(0)


if __name__ == "__main__":
    main()
