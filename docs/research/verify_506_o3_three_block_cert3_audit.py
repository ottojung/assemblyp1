#!/usr/bin/env python3
"""Independent audit verifier for o3-three-block-cert3-506.md (#506 M2).

Stdlib only. Independent of the candidate verifier (own implementation).
Run: python3 -I docs/research/verify_506_o3_three_block_cert3_audit.py [--mutate]

Checks:
  [A] Witness W1 reproduction: construction, primitivity, c(F)=1, O3 diffs/gaps, k_S.
  [B] One-end-hit-left geometry + Lemma D coverage (fixed DA blocks cover only a1).
  [C] DA exhaustive obstruction: all 961 middle positions give count>=2 and leave a variant uncovered.
  [D] LMR certificate: explicit covering member, admissibility, c(P*)==1, family size M<=L.
  [E] Lemma A arithmetic (6HL union bound, 3L+3M <= 6L).
  [F] Scope/overclaim/link audit of the candidate note (static).
  [L] Relative links of this audit note resolve.

Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import re
import subprocess
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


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


class Counts:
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
        return acc


def count_pat(C: Counts, pairs: list[tuple[int, str]]) -> int:
    return C.pat(pairs).bit_count()


def make_witness() -> tuple[str, int, tuple[int, int, int]]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (10, 450, 700)
    for (pos, off) in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def covered(cols: list[int], blocks: list[tuple[int, int]]) -> list[int]:
    out = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            out.append(c)
    return out


def block_A() -> None:
    S, L, cols = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    C = Counts(S, L + 5)
    cF = count_pat(C, [(0, F)])
    prim = is_prim(S)
    diffs = []
    for pos in (2000, 3500, 5000):
        d = [i for i in range(lam) if S[pos + i] != S[i]]
        diffs.append(d)
    gaps = [cols[1] - cols[0], cols[2] - cols[1]]
    ok = (
        h == 7000 and L == 1000 and lam == 999 and kS == 39 and prim
        and cF == 1 and cols == (10, 450, 700)
        and diffs == [[10], [450], [700]]
        and gaps == [440, 250] and min(gaps) >= kS
    )
    if MUT:
        ok = (cF == 2)
    if not ok:
        raise SystemExit(f"[A] FAIL h={h} L={L} kS={kS} prim={prim} cF={cF} diffs={diffs} gaps={gaps}")


def block_B() -> None:
    S, L, cols = make_witness()
    lam = L - 1
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    # one-end-hit-left
    ok = (a1 < b1) and (a3 < lam - b3)
    # DA fixed blocks
    left = (0, b1)
    right = (lam - b3, b3)  # [993,999)
    miss = covered(list(cols), [left, right])
    ok = ok and (miss == [a2, a3])
    # Lemma D structural inequalities (the proof's conditions)
    beta = min(a2 - a1, a3 - a2)
    k = b1 + b2 + b3
    ok = ok and (beta >= k)
    ok = ok and (a2 >= a1 + beta and beta > b1)  # a2 not in left
    ok = ok and (a2 <= a3 - beta and a3 - beta < lam - b3)  # a2 not in right
    if MUT:
        ok = (miss == [a2])
    if not ok:
        raise SystemExit(f"[B] FAIL miss={miss} a={cols} b={(b1,b2,b3)}")


def block_C() -> None:
    S, L, cols = make_witness()
    lam = L - 1
    F = S[0:lam]
    C = Counts(S, L + 5)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    left = (0, b1)
    right = (lam - b3, b3)
    d_min = b1 + b2
    d_max = lam - b3
    checked = 0
    all_ge2 = True
    all_leave_uncovered = True
    for d in range(d_min, d_max + 1):
        mid = (d - b2, b2)
        blocks = [left, mid, right]
        miss = covered(list(cols), blocks)
        pairs = [(s, F[s:s + bl]) for s, bl in blocks]
        c = count_pat(C, pairs)
        checked += 1
        all_ge2 = all_ge2 and (c >= 2)
        all_leave_uncovered = all_leave_uncovered and (len(miss) >= 1)
    ok = (checked == 961 and checked == (d_max - d_min + 1) and all_ge2 and all_leave_uncovered)
    if MUT:
        ok = (all_leave_uncovered and not all_ge2)
    if not ok:
        raise SystemExit(f"[C] FAIL checked={checked} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered}")


def block_D() -> None:
    S, L, cols = make_witness()
    lam = L - 1
    F = S[0:lam]
    C = Counts(S, L + 5)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    k = b1 + b2 + b3
    kS = min(klog(len(S)), L // 2)
    left = (0, b1)
    mid = (444, b2)
    # coverage
    ok = (k == 39 == kS)
    ok = ok and (left[0] <= a1 < left[0] + b1)
    ok = ok and (mid[0] <= a2 < mid[0] + b2)
    # admissibility of middle
    ok = ok and (b1 <= mid[0]) and (mid[0] + b2 <= lam - b3)
    # right slide
    mid_end = mid[0] + b2
    d_min = mid_end + b3
    d_max = lam
    d_cover = a3 + (b3 - b3 // 2)  # 703
    right_cover = (d_cover - b3, b3)
    ok = ok and (d_cover == 703)
    ok = ok and (d_min <= d_cover <= d_max)
    ok = ok and (right_cover == (697, 6))
    ok = ok and (right_cover[0] <= a3 < right_cover[0] + b3)
    # order/disjoint
    ok = ok and (left[0] + b1 <= mid[0]) and (mid[0] + b2 <= right_cover[0]) and (right_cover[0] + b3 <= lam)
    # explicit admissibility inequalities from proof
    ok = ok and (d_cover >= a3 + 1)
    ok = ok and (a3 >= a2 + min(a2 - a1, a3 - a2))
    ok = ok and (a2 + k + 1 >= mid[0] + b2 + b3 + 1)
    ok = ok and (d_cover <= a3 + b3 <= lam)
    # certificate
    p_cert = [(left[0], F[left[0]:left[0] + b1]), (mid[0], F[mid[0]:mid[0] + b2]), (right_cover[0], F[right_cover[0]:right_cover[0] + b3])]
    cP = count_pat(C, p_cert)
    M = d_max - d_min + 1
    ok = ok and (cP == 1) and (M == 537) and (M <= L)
    if MUT:
        ok = (cP == 2)
    if not ok:
        raise SystemExit(f"[D] FAIL cP={cP} M={M} d_cover={d_cover} right={right_cover}")


def block_E() -> None:
    cases = [(400, 2**10), (1000, 8000), (1000, 2**20), (5000, 2**20)]
    ok = True
    for Lc, Hc in cases:
        M = Lc
        V = 2 * Hc
        family = 3 * V * M
        bound_num = family * 2 * (2 ** 12)
        bound_den = 8192 * Hc * Lc * Lc
        ok = ok and (M <= Lc) and (family <= 6 * Hc * Lc) and (bound_num <= bound_den)
        ok = ok and (3 * Lc + 3 * M <= 6 * Lc)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[E] FAIL")


def block_F() -> None:
    # Static audit of candidate note: scope/overclaim/link markers.
    note = None
    try:
        r = subprocess.run(
            ["git", "show", "5e18303b8:docs/research/o3-three-block-cert3-506.md"],
            capture_output=True, text=True, check=True,
        )
        note = r.stdout
    except Exception:
        p = os.path.join(os.path.dirname(__file__), "o3-three-block-cert3-506.md")
        if os.path.exists(p):
            note = open(p, encoding="utf-8").read()
    if note is None:
        raise SystemExit("[F] FAIL cannot read candidate note")

    ok = True
    # Scope lock present
    ok = ok and ("epsilon = 1/20" in note or "epsilon=1/20" in note)
    ok = ok and ("joint-input-linear-goal-506.md" in note)
    ok = ok and ("milestone 2 is not claimed" in note.lower())
    ok = ok and ("not independently audited" in note.lower())
    # No closure claims
    lower = note.lower()
    ok = ok and ("does **not** claim" in lower or "does not claim" in lower)
    ok = ok and ("not claimed" in lower)
    ok = ok and ("any lower bound" in lower)
    bad = ["milestone 2 is complete", "closes milestone 2", "proves milestone 2",
           "resolves #506", "closes #506"]
    for b in bad:
        ok = ok and (b not in lower)

    # Dependency markdown links must resolve on origin/optimal-noisy.
    links = re.findall(r'\[[^\]]+\]\(([^)#:]+)(?:#[^)]+)?\)', note)
    dep_links = ["three-block-o3-506.md", "three-block-next-506.md",
                 "o3-three-block-affordable-obstruction-506.md",
                 "joint-input-linear-goal-506.md"]
    for dep in dep_links:
        ok = ok and (dep in links)
        r = subprocess.run(
            ["git", "cat-file", "-e", f"origin/optimal-noisy:docs/research/{dep}"],
            capture_output=True,
        )
        ok = ok and (r.returncode == 0)

    # Self-link exists in the candidate commit.
    rself = subprocess.run(
        ["git", "cat-file", "-e", "5e18303b8:docs/research/verify_506_o3_three_block_cert3.py"],
        capture_output=True,
    )
    ok = ok and (rself.returncode == 0)
    # Candidate note exists in commit.
    rnote = subprocess.run(
        ["git", "cat-file", "-e", "5e18303b8:docs/research/o3-three-block-cert3-506.md"],
        capture_output=True,
    )
    ok = ok and (rnote.returncode == 0)

    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[F] FAIL scope/overclaim/link check")


def block_L() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert3-audit-506.md")
    if not os.path.exists(note):
        raise SystemExit("[L] FAIL audit note missing")
    text = open(note, encoding="utf-8").read()
    links = re.findall(r'\[[^\]]+\]\(([^)#:]+)(?:#[^)]+)?\)', text)
    missing = []
    for link in links:
        if link.startswith("http") or link.startswith("mailto:"):
            continue
        p = os.path.normpath(os.path.join(base, link))
        if not os.path.exists(p):
            missing.append(link)
    ok = (len(missing) == 0)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[L] FAIL missing={missing}")


def main() -> None:
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", block_C),
        ("D", block_D),
        ("E", block_E),
        ("F", block_F),
        ("L", block_L),
    ]
    failed = []
    for name, fn in blocks:
        try:
            fn()
            print(f"[{name}] OK")
        except SystemExit as e:
            print(str(e))
            failed.append(name)
    if failed:
        if MUT:
            print(f"MUTATE: FAIL ({len(failed)}/{len(blocks)} blocks failed as expected)")
            raise SystemExit(1)
        raise SystemExit(1)
    if MUT:
        print("MUTATE: unexpected PASS")
        raise SystemExit(1)
    print("OK")


if __name__ == "__main__":
    main()
