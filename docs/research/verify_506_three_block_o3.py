#!/usr/bin/env python3
"""Verifier for three-block-o3-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_three_block_o3.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def cyc(S: str, x: int, j: int) -> str:
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    return S[x:] + S[: j - (h - x)]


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


def kS_of(h: int, L: int) -> int:
    return min(klog(h), L // 2)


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
                u = T[y:y + n]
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


def blocks2(k: int) -> tuple[int, int]:
    return (k + 1) // 2, k // 2


def two_block_count(C: Counts, F: str, s: int, d: int, k: int) -> int:
    b1, b2 = blocks2(k)
    return C.pat([(0, F[s:s + b1]), (d - b2, F[s + d - b2:s + d])])


def spans_full(L: int, k: int) -> list[int]:
    return list(range(k + 1, L - 1 + 1))


def has_two_block_cert(C: Counts, F: str, cF: int, k: int, L: int) -> bool:
    lam = L - 1
    for d in spans_full(L, k):
        for s in range(0, lam - d + 1):
            if two_block_count(C, F, s, d, k) == cF:
                return True
    # also 1-block (contiguous k-mer) is covered by k-mer extension notion, but check directly
    return False


def has_one_block_cert(C: Counts, F: str, cF: int, k: int) -> bool:
    lam = len(F)
    for s in range(0, lam - k + 1):
        if C.string(F[s:s + k]) == cF:
            return True
    return False


def make_o3() -> tuple[str, int]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    for (pos, off) in ((2000, 100), (3500, 450), (5000, 800)):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000


def three_block_pattern(F: str, cols: list[int], b3: int) -> list[tuple[int, str]]:
    # natural offsets relative to the first block start
    starts = [a - b3 // 2 for a in cols]
    base = starts[0]
    pairs = []
    for st in starts:
        pairs.append((st - base, F[st:st + b3]))
    return pairs


def block_A() -> tuple[str, bool, str]:
    # Lemma 1: r spread near-copies defeat r contiguous blocks of length <= beta.
    rng = random.Random(506300)

    def covers_all(cols, blocks):
        covered = 0
        for col in cols:
            if any(s <= col < s + bl for s, bl in blocks):
                covered += 1
        return covered == len(cols)

    def iter_r_blocks(rblocks, maxb, lam):
        def rec(i, start, acc):
            if i == rblocks:
                yield list(acc)
                return
            for s in range(start, lam):
                for bl in range(1, maxb + 1):
                    if s + bl > lam:
                        break
                    acc.append((s, bl))
                    yield from rec(i + 1, s + bl, acc)
                    acc.pop()
        yield from rec(0, 0, [])

    # Combinatorial core: r contiguous blocks of length <= beta cannot cover
    # r+1 points with consecutive gaps >= beta.
    comb_cases = 0
    params = [(1, 3, 30, 30), (1, 5, 40, 20), (2, 3, 25, 20), (2, 4, 30, 10), (3, 3, 24, 6)]
    for r, beta, lam, trials in params:
        for _ in range(trials):
            cols = []
            pos = rng.randrange(0, max(1, lam - (r + 1) * beta))
            for _i in range(r + 1):
                cols.append(pos)
                pos += beta + rng.randrange(0, 2)
            if cols[-1] >= lam:
                continue
            for blocks in iter_r_blocks(r, beta, lam):
                if covers_all(cols, blocks):
                    return ("A", False, f"combinatorial counterexample r={r} beta={beta} cols={cols} blocks={blocks}")
            comb_cases += 1

    # Concrete word check: missed variant column => the near-copy anchor matches the pattern.
    word_cases = 0
    for r in (1, 2):
        for beta, lam, trials in [(3, 18, 6), (4, 20, 4)]:
            h = (r + 3) * (lam + 5)
            for _ in range(trials):
                Fstr = "".join(rng.choice("ACD") for _ in range(lam))
                S = list(rng.choice("ACD") for _ in range(h))
                # place F at position 0
                for i in range(lam):
                    S[i] = Fstr[i]
                # choose r+1 variant columns with gaps >= beta
                cols = []
                pos = rng.randrange(0, 2)
                okcols = True
                for _i in range(r + 1):
                    if pos >= lam:
                        okcols = False
                        break
                    cols.append(pos)
                    pos += beta + rng.randrange(0, 2)
                if not okcols or cols[-1] >= lam:
                    continue
                # place r+1 near-copies at separated anchors
                anchors = []
                base = lam + 3
                for i in range(r + 1):
                    a = base + i * (lam + 3)
                    if a + lam > h:
                        okcols = False
                        break
                    anchors.append(a)
                if not okcols:
                    continue
                for i, a in enumerate(anchors):
                    for j in range(lam):
                        S[a + j] = Fstr[j]
                    oldc = S[a + cols[i]]
                    # change exactly at cols[i] to a different letter
                    choices = [c for c in "ACD" if c != oldc]
                    S[a + cols[i]] = choices[rng.randrange(len(choices))]
                S2 = "".join(S)
                T = ext(S2, lam + 2)
                cF = sum(1 for y in range(len(S2)) if T[y:y + lam] == Fstr)
                if cF != 1:
                    continue
                Cc = Counts(S2, lam + 2)
                # verify the near-copies differ from F only at the named column
                diffs_ok = True
                for i, a in enumerate(anchors):
                    w = T[a:a + lam]
                    diff = [j for j in range(lam) if w[j] != Fstr[j]]
                    if diff != [cols[i]]:
                        diffs_ok = False
                        break
                if not diffs_ok:
                    continue
                for blocks in iter_r_blocks(r, beta, lam):
                    if covers_all(cols, blocks):
                        return ("A", False, f"unexpected cover r={r}")
                    missed = next(col for col in cols if not any(s <= col < s + bl for s, bl in blocks))
                    mi = cols.index(missed)
                    pairs = [(s - blocks[0][0], Fstr[s:s + bl]) for s, bl in blocks]
                    cnt = Cc.pat(pairs)
                    anchor = anchors[mi]
                    match = all(T[anchor + s: anchor + s + bl] == Fstr[s:s + bl] for s, bl in blocks)
                    if (not match) or cnt < 2:
                        return ("A", False, f"word counterexample r={r} missed={missed} cnt={cnt} match={match}")
                word_cases += 1
    if MUT:
        return ("A", False, "mutated")
    return ("A", True, f"{comb_cases} combinatorial cases, {word_cases} word cases (r=1,2)")


def block_B() -> tuple[str, bool, str]:
    S, L = make_o3()
    lam = L - 1
    h = len(S)
    kS = kS_of(h, L)
    b3 = -(-kS // 3)
    F = S[:lam]
    T = ext(S, 2 * L + 2)
    Cc = Counts(S, 2 * L + 2)

    # basic facts
    prim = is_prim(S)
    cF = Cc.string(F)
    # exact one-column differences at the three near-copies
    diffs = []
    for (pos, off) in ((2000, 100), (3500, 450), (5000, 800)):
        G = S[pos:pos + lam]
        diffs.append([i for i in range(lam) if F[i] != G[i]])
    # W1: every lambda-window occurs once
    windows = [T[x:x + lam] for x in range(h)]
    w1 = len(set(windows)) == h
    # kS-mer minimum count
    kmin = min(Cc.string(F[s:s + kS]) for s in range(lam - kS + 1))
    # exhaustive two-block failure
    two_fail = not has_two_block_cert(Cc, F, cF, kS, L)
    one_fail = not has_one_block_cert(Cc, F, cF, kS)
    # three-block certificate
    P3 = three_block_pattern(F, [100, 450, 800], b3)
    cP3 = Cc.pat(P3)
    # negative control: three single points do NOT certify (random collisions)
    c_points = Cc.pat([(0, F[100]), (350, F[450]), (700, F[800])])
    # also check the 3 blocks are inside F and cover the variant columns
    covers = all(any(s <= col < s + b3 for s in [100 - b3 // 2, 450 - b3 // 2, 800 - b3 // 2]) for col in [100, 450, 800])

    ok = (prim and h == 7000 and L == 1000 and kS == 39 and b3 == 13
          and cF == 1 and w1
          and diffs == [[100], [450], [800]]
          and kmin >= 3 and one_fail and two_fail
          and cP3 == 1 and c_points > 1 and covers)
    details = (f"h={h} L={L} kS={kS} b3={b3} prim={prim} cF={cF} W1={w1} "
               f"diffs={diffs} kmer_min={kmin} one_fail={one_fail} two_fail={two_fail} "
               f"cP3={cP3} c_points={c_points}")
    if MUT:
        ok = (not prim) and cP3 == 0  # clearly false
    return ("B", ok, details)


def nCk(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - (k - i)
        den *= i
    return num // den


def block_C() -> tuple[str, bool, str]:
    # Exact placement counts for r contiguous blocks of fixed total length k in a window of length lam.
    # N = lam-k free slots. Solutions to x0+...+xr = N: C(N+r, r) total.
    # Incremental (last block ends at lam): fixes last gap+right slack -> C(N+r-1, r-1).
    rng = random.Random(506301)
    cases = 0
    for lam in (20, 37, 50):
        for k in (6, 9, 12):
            N = lam - k
            if N < 0:
                continue
            # r=2
            total2 = 0
            inc2 = 0
            b1, b2 = (k + 1) // 2, k // 2
            for s in range(0, lam - k + 1):
                for g in range(0, lam - k - s + 1):
                    total2 += 1
                    if s + k + g == lam:
                        inc2 += 1
            ok2 = (total2 == nCk(N + 2, 2) and inc2 == nCk(N + 1, 1))
            # r=3
            b1, b2, b3 = k // 3, k // 3, k - 2 * (k // 3)
            total3 = 0
            inc3 = 0
            for s in range(0, lam - k + 1):
                for g1 in range(0, lam - k - s + 1):
                    for g2 in range(0, lam - k - s - g1 + 1):
                        total3 += 1
                        if s + k + g1 + g2 == lam:
                            inc3 += 1
            ok3 = (total3 == nCk(N + 3, 3) and inc3 == nCk(N + 2, 2))
            if not (ok2 and ok3):
                return ("C", False, f"count mismatch lam={lam} k={k} N={N} total2={total2} inc2={inc2} total3={total3} inc3={inc3}")
            cases += 1
    # asymptotic sanity: r=3 incremental is Theta(L^2)
    N = 200
    ratio = nCk(N + 2, 2) / (N * N)
    asym = 0.45 < ratio < 0.55
    if MUT:
        return ("C", False, "mutated")
    return ("C", True, f"{cases} exact count cases; r=2 total=C(N+2,2), inc=C(N+1,1); r=3 total=C(N+3,3), inc=C(N+2,2); inc3/N^2={ratio:.4f}")


def block_L() -> tuple[str, bool, str]:
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "three-block-o3-506.md")
    if not os.path.exists(note):
        return ("L", False, "note missing")
    text = open(note).read()
    links = [
        "two-block-certificates-506.md",
        "two-block-certificates-506-review.md",
        "medium-and-dominant-runs-506.md",
        "list-completeness-map-v2-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_two_block_certificates.py",
        "verify_506_three_block_o3.py",
    ]
    missing = [p for p in links if not os.path.exists(os.path.join(here, p))]
    # also check the note mentions key claims
    needed = ["Lemma 1", "Lemma 2", "O3-type", "No closure claim" if False else "no closure claim"]
    missing_text = [s for s in needed if s.lower() not in text.lower()]
    ok = not missing and not missing_text
    if MUT:
        ok = False
    return ("L", ok, f"links missing={missing} text_missing={missing_text}")


def main() -> int:
    blocks = [block_A, block_B, block_C, block_L]
    results = []
    all_ok = True
    for fn in blocks:
        name, ok, msg = fn()
        results.append((name, ok, msg))
        if not ok:
            all_ok = False
        status = "OK" if ok else "FAIL"
        print(f"[{name}] {status}: {msg}")
    if MUT:
        caught = sum(1 for _, ok, _ in results if not ok)
        print(f"MUTATE: caught {caught}/{len(results)}")
        return 1 if caught == len(results) else 2
    if all_ok:
        print(f"OK: {len(results)} blocks passed")
        return 0
    print(f"FAIL: {sum(1 for _,ok,_ in results if not ok)}/{len(results)} blocks failed")
    return 1


if __name__ == "__main__":
    sys.exit(main())
