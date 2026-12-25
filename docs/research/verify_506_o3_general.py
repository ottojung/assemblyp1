#!/usr/bin/env python3
"""Verifier for o3-general-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_general.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACD"  # ternary keeps constructions simple (avoid accidental equalities less constrained but fine)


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


def ext(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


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


def covers_all(cols: list[int], blocks: list[tuple[int, int]]) -> bool:
    covered = 0
    for col in cols:
        if any(s <= col < s + bl for s, bl in blocks):
            covered += 1
    return covered == len(cols)


def iter_r_blocks(rblocks: int, maxb: int, lam: int):
    def rec(i: int, start: int, acc: list[tuple[int, int]]):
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


def block_A() -> tuple[str, bool, str]:
    # Lemma 1: r contiguous blocks of length <= beta cannot cover r+1
    # variant columns with consecutive gaps >= beta; in a constructed
    # (r,beta)-spread near-copy word the missed near-copy anchor matches.
    rng = random.Random(506400)
    comb_cases = 0
    word_cases = 0
    params = [
        (1, 3, 28, 20),
        (2, 3, 24, 12),
        (2, 4, 30, 8),
        (3, 3, 24, 5),
        (3, 4, 30, 2),
        (4, 2, 22, 2),
    ]
    for r, beta, lam, trials in params:
        for _ in range(trials):
            cols: list[int] = []
            pos = rng.randrange(0, max(1, lam - (r + 1) * beta))
            for _i in range(r + 1):
                cols.append(pos)
                pos += beta + rng.randrange(0, 2)
            if cols[-1] >= lam:
                continue
            for blocks in iter_r_blocks(r, beta, lam):
                if covers_all(cols, blocks):
                    return ("A", False, f"combinatorial cover r={r} beta={beta} cols={cols} blocks={blocks}")
            comb_cases += 1

            # Word-level check: build explicit spread near-copy window.
            Fstr = "".join(rng.choice(LET) for _ in range(lam))
            h = (r + 3) * (lam + 5)
            S = list(rng.choice(LET) for _ in range(h))
            for i in range(lam):
                S[i] = Fstr[i]
            anchors = []
            base = lam + 3
            ok = True
            for i in range(r + 1):
                a = base + i * (lam + 3)
                if a + lam > h:
                    ok = False
                    break
                anchors.append(a)
            if not ok:
                continue
            for i, a in enumerate(anchors):
                for j in range(lam):
                    S[a + j] = Fstr[j]
                oldc = S[a + cols[i]]
                choices = [c for c in "ACGT" if c != oldc]
                S[a + cols[i]] = choices[rng.randrange(len(choices))]
            S2 = "".join(S)
            T = ext(S2, lam + 2)
            cF = sum(1 for y in range(len(S2)) if T[y:y + lam] == Fstr)
            if cF != 1:
                continue
            # confirm exact one-column differences
            diffs_ok = True
            for i, a in enumerate(anchors):
                w = T[a:a + lam]
                diff = [j for j in range(lam) if w[j] != Fstr[j]]
                if diff != [cols[i]]:
                    diffs_ok = False
                    break
            if not diffs_ok:
                continue
            Cc = Counts(S2, lam + 2)
            for blocks in iter_r_blocks(r, beta, lam):
                if covers_all(cols, blocks):
                    return ("A", False, f"unexpected cover in word r={r}")
                missed = next(col for col in cols if not any(s <= col < s + bl for s, bl in blocks))
                mi = cols.index(missed)
                pairs = [(s - blocks[0][0], Fstr[s:s + bl]) for s, bl in blocks]
                cnt = Cc.pat(pairs)
                anchor = anchors[mi]
                match = all(T[anchor + s:anchor + s + bl] == Fstr[s:s + bl] for s, bl in blocks)
                if (not match) or cnt < 2:
                    return ("A", False, f"word counterexample r={r} cnt={cnt} match={match}")
            word_cases += 1

    if MUT:
        return ("A", False, "mutated")
    return ("A", True, f"{comb_cases} combinatorial cases, {word_cases} word cases (r=1..4)")


def count_placements(lam: int, blocks: list[int]) -> tuple[int, int]:
    # blocks = [b1,...,br] fixed lengths, contiguous in order.
    # Placement = (s, g_1,...,g_{r-1}) with s+k+sum g_i <= lam.
    # Trailing slack t = lam-(s+k+sum g_i) is determined (not a free choice).
    r = len(blocks)
    k = sum(blocks)
    N = lam - k
    total = 0
    inc = 0

    def rec(i: int, pos: int):
        nonlocal total, inc
        if i == r - 1:
            end = pos + blocks[i]
            if end > lam:
                return
            total += 1
            if end == lam:
                inc += 1
            return
        gmax = lam - (pos + blocks[i] + sum(blocks[i + 1:]))
        for g in range(0, gmax + 1):
            rec(i + 1, pos + blocks[i] + g)

    for s in range(0, N + 1):
        rec(0, s)
    return total, inc


def block_B() -> tuple[str, bool, str]:
    # Lemma 2: P_r(lambda,k)=C(N+r,r), I_r(lambda,k)=C(N+r-1,r-1).
    rng = random.Random(506401)
    cases = 0
    for r in range(1, 6):
        for _ in range(8):
            lam = rng.randint(10, 28)
            # choose block lengths
            min_k = r
            max_k = min(lam, r * 5)
            if min_k > max_k:
                continue
            k = rng.randint(min_k, max_k)
            # random composition into r positive parts summing to k
            cuts = sorted(rng.sample(range(1, k), r - 1)) if r > 1 else []
            parts = []
            prev = 0
            for c in cuts + [k]:
                parts.append(c - prev)
                prev = c
            assert len(parts) == r and sum(parts) == k and all(p >= 1 for p in parts)
            N = lam - k
            total, inc = count_placements(lam, parts)
            want_total = nCk(N + r, r)
            want_inc = nCk(N + r - 1, r - 1)
            if total != want_total or inc != want_inc:
                return ("B", False, f"mismatch r={r} lam={lam} k={k} parts={parts} N={N} total={total}!={want_total} inc={inc}!={want_inc}")
            cases += 1
    # fixed sanity cases matching notes
    for lam, k, r, wt, wi in [(20, 6, 2, nCk(16, 2), nCk(15, 1)), (20, 6, 3, nCk(17, 3), nCk(16, 2))]:
        # use equal-ish blocks
        base = k // r
        parts = [base] * r
        parts[-1] += k - sum(parts)
        total, inc = count_placements(lam, parts)
        if (total, inc) != (wt, wi):
            return ("B", False, f"sanity mismatch r={r}")
        cases += 1
    if MUT:
        return ("B", False, "mutated")
    return ("B", True, f"{cases} exact count cases (r=1..5), including r=2/r=3 note-matching cases")


def block_C() -> tuple[str, bool, str]:
    # Proposition 3 sanity: r=2 linear, r>=3 grows as Theta(L^{r-2}) times r=2.
    cases = 0
    for L in (200, 400, 800):
        lam = L - 1
        k = 20
        N = lam - k
        i2 = nCk(N + 1, 1)
        if i2 != N + 1:
            return ("C", False, "r=2 mismatch")
        i3 = nCk(N + 2, 2)
        i4 = nCk(N + 3, 3)
        # Exact ratios: I_r/I_2 = C(N+r-1,r-1)/(N+1).
        # r=3: (N+2)/2, r=4: (N+2)(N+3)/6.
        if i3 * 2 != i2 * (N + 2):
            return ("C", False, f"r=3 ratio identity off L={L}")
        if i4 * 6 != i2 * (N + 2) * (N + 3):
            return ("C", False, f"r=4 ratio identity off L={L}")
        cases += 1
    # explicit monotone growth in N for fixed r>=3
    for r in (3, 4, 5):
        vals = [nCk(N + r - 1, r - 1) for N in (50, 100, 200)]
        if not (vals[0] < vals[1] < vals[2]):
            return ("C", False, f"not monotone r={r}")
        cases += 1
    # asymptotic sanity: I_r / N^(r-1) -> 1/(r-1)!
    Nbig = 1000
    for r in (2, 3, 4, 5):
        val = nCk(Nbig + r - 1, r - 1)
        # val / Nbig^(r-1) should be close to 1/(r-1)!
        import math
        ratio = val / (Nbig ** (r - 1))
        target = 1.0 / math.factorial(r - 1)
        if abs(ratio - target) > 0.02 * target:
            return ("C", False, f"asymptotic off r={r} ratio={ratio} target={target}")
        cases += 1
    if MUT:
        return ("C", False, "mutated")
    return ("C", True, f"{cases} ratio/monotonicity/asymptotic cases; r=3 gives (N+2)/2, r=4 gives (N+2)(N+3)/6 over two-block")


def block_L() -> tuple[str, bool, str]:
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "o3-general-506.md")
    if not os.path.exists(note):
        return ("L", False, "note missing")
    text = open(note).read()
    links = [
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "medium-and-dominant-runs-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_o3_general.py",
    ]
    missing = [p for p in links if not os.path.exists(os.path.join(here, p))]
    needed = [
        "Lemma 1",
        "Lemma 2",
        "Proposition 3",
        "no closure claim",
        "r > 2",
        "C(N + r, r)",
        "C(N + r - 1, r - 1)",
    ]
    lower = text.lower()
    missing_text = [s for s in needed if s.lower() not in lower]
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
