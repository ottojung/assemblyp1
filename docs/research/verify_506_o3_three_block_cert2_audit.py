#!/usr/bin/env python3
"""Independent audit verifier for o3-three-block-cert2-506.md (#506 M2).

Stdlib only. Run from worktree root:
  python3 -I docs/research/verify_506_o3_three_block_cert2_audit.py [--mutate]

Checks the mathematical claims of commit 03343c979 (audited packet) without
importing the target verifier. Prints AUDIT: PASS and exits 0 on success.
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def cyc(S: str, x: int, j: int) -> str:
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x : x + j]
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

    def count_pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()


def make_witness() -> tuple[str, int, tuple[int, int, int]]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (10, 450, 990)
    for pos, off in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos : pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def check_lemma_c_arithmetic() -> bool:
    # General arithmetic conditions from Lemma C proof, checked symbolically by cases.
    # For b1,b2,b3>=1, k=b1+b2+b3<=beta, a1<b1, a3>=lam-b3, a2-a1>=beta, a3-a2>=beta:
    # a2 >= a1+beta >= beta >= k >= b1 so a2 not in [0,b1).
    # a2 <= a3-beta <= lam-1-beta <= lam-1-k < lam-b3 so a2 not in [lam-b3,lam).
    # d=a2+(b2-floor(b2/2)) has A2 containing a2 and is admissible.
    ok = True
    cases = [
        # (a1,a2,a3,lam,b1,b2,b3,beta)
        (10, 450, 990, 999, 20, 6, 13, 350),
        (0, 5, 10, 11, 1, 1, 1, 5),
        (3, 20, 37, 40, 4, 3, 5, 17),
        (99, 500, 901, 1000, 100, 50, 100, 401),
    ]
    for a1, a2, a3, lam, b1, b2, b3, beta in cases:
        k = b1 + b2 + b3
        assert a1 < b1 and a3 >= lam - b3 and k <= beta
        assert a2 - a1 >= beta and a3 - a2 >= beta
        # (1)
        ok = ok and (a2 >= b1)
        ok = ok and (a2 < lam - b3)
        # (2)
        d = a2 + (b2 - (b2 // 2))
        left = d - b2
        ok = ok and (left <= a2 < d)
        ok = ok and (b1 + b2 <= d <= lam - b3)
        # also the proof's inequalities
        ok = ok and (d >= a2 + 1)
        ok = ok and (a2 + 1 >= a1 + beta + 1)
        ok = ok and (beta + 1 >= k + 1 >= b1 + b2 + 1)
        ok = ok and (d <= a2 + b2)
        ok = ok and (a2 + b2 <= a3 - beta + b2)
        ok = ok and (a3 - beta + b2 <= lam - 1 - beta + b2)
        ok = ok and (lam - 1 - beta + b2 <= lam - 1 - k + b2)
        ok = ok and (lam - 1 - k + b2 == lam - 1 - b1 - b3)
        ok = ok and (lam - 1 - b1 - b3 <= lam - b3 - 1)
    if MUT:
        ok = False
    return ok


def main() -> int:
    S, L, cols = make_witness()
    h = len(S)
    lam = L - 1
    a1, a2, a3 = cols
    F = S[:lam]
    b1, b2, b3 = 20, 6, 13
    k = b1 + b2 + b3
    beta = 350

    # A: witness
    prim = is_prim(S)
    cF = sum(1 for y in range(h) if cyc(S, y, lam) == F)
    def differs_only(pos: int, off: int) -> bool:
        G = cyc(S, pos, lam)
        return [i for i in range(lam) if G[i] != F[i]] == [off]
    nc = [differs_only(2000, a1), differs_only(3500, a2), differs_only(5000, a3)]
    spacing = (a2 - a1 >= beta and a3 - a2 >= beta)
    actual_gaps = (a2 - a1, a3 - a2)
    kS = klog(h)
    okA = prim and cF == 1 and all(nc) and spacing and kS == 39 and k == 39 and L == 1000 and h == 7000

    # B: end-hit and certificate
    end_hit = (a1 < b1) and (a3 >= lam - b3)
    d = a2 + (b2 - (b2 // 2))
    blocks = [(0, b1), (d - b2, b2), (lam - b3, b3)]
    admissible = (b1 + b2 <= d <= lam - b3)
    covers = (
        blocks[0][0] <= a1 < blocks[0][0] + blocks[0][1]
        and blocks[1][0] <= a2 < blocks[1][0] + blocks[1][1]
        and blocks[2][0] <= a3 < blocks[2][0] + blocks[2][1]
    )
    # fixed end blocks miss a2
    fixed_miss_a2 = not (blocks[0][0] <= a2 < blocks[0][0] + blocks[0][1]) and not (
        blocks[2][0] <= a2 < blocks[2][0] + blocks[2][1]
    )
    C = Counts(S, L + 5)
    pairs = [(s, F[s : s + bl]) for s, bl in blocks]
    cP = C.count_pat(pairs)
    okB = end_hit and admissible and covers and fixed_miss_a2 and cP == 1 and d == 453

    # B2: control
    bad_d = b1 + b2
    bad_blocks = [(0, b1), (bad_d - b2, b2), (lam - b3, b3)]
    bad_pairs = [(s, F[s : s + bl]) for s, bl in bad_blocks]
    cP_bad = C.count_pat(bad_pairs)
    bad_misses_a2 = not (bad_blocks[1][0] <= a2 < bad_blocks[1][0] + bad_blocks[1][1])
    okB2 = bad_misses_a2 and cP_bad == 2 and bad_blocks[1] == (20, 6)

    # C: Lemma C arithmetic
    okC = check_lemma_c_arithmetic()

    # D: accounting arithmetic as stated
    H = 8000
    V = 2 * H
    e2 = 1.0 / (5 * H)
    Dbound = 8192 * H * L * L
    m2 = math.ceil((6.0 / (e2 * e2)) * (k * math.log(4) + math.log(Dbound)))
    union_fail = (6 * H * L) * 2.0 / Dbound
    okD = (abs(e2 - 1.0 / 40000.0) < 1e-18) and (Dbound == 8192 * H * L * L) and union_fail <= 2 ** -12 and m2 == 824439367772

    # E: scope/links in audit context
    base = os.path.dirname(__file__)
    required = [
        "o3-three-block-cert2-audit-506.md",
        "joint-input-linear-goal-506.md",
        "three-block-o3-506.md",
        "three-block-next-506.md",
        "o3-three-block-affordable-obstruction-506.md",
    ]
    missing = [p for p in required if not os.path.exists(os.path.join(base, p))]
    okE = missing == []

    # S: scope sanity (no overclaim strings in audit note)
    audit_path = os.path.join(base, "o3-three-block-cert2-audit-506.md")
    okS = False
    if os.path.exists(audit_path):
        txt = open(audit_path, encoding="utf-8").read().lower()
        has_pass = "verdict: pass" in txt
        no_bad = "milestone 2 is closed" not in txt and "closes milestone 2" not in txt
        mentions_scope = "epsilon = 1/20" in txt or "epsilon=1/20" in txt
        no_c506_claim = "witness e1 is in c_506" not in txt
        okS = has_pass and no_bad and mentions_scope and no_c506_claim
    if MUT:
        okS = False

    if MUT:
        okA = False
        okB = False
        okB2 = False
        okC = False
        okD = False
        okE = False

    all_ok = okA and okB and okB2 and okC and okD and okE and okS
    if not all_ok:
        print("AUDIT: FAIL")
        print(f" okA={okA} prim={prim} cF={cF} nc={nc} spacing={spacing} gaps={actual_gaps} kS={kS}")
        print(f" okB={okB} end_hit={end_hit} admissible={admissible} covers={covers} fixed_miss_a2={fixed_miss_a2} cP={cP} d={d} blocks={blocks}")
        print(f" okB2={okB2} bad_misses_a2={bad_misses_a2} cP_bad={cP_bad} bad_blocks={bad_blocks}")
        print(f" okC={okC}")
        print(f" okD={okD} union_fail={union_fail} m2={m2}")
        print(f" okE={okE} missing={missing}")
        print(f" okS={okS}")
        return 1

    print("AUDIT: PASS (7 checks: A B B2 C D E S)")
    print(f" witness: h={h} L={L} cols={cols} gaps={actual_gaps} cF={cF} prim={prim} kS={kS}")
    print(f" certificate: d={d} blocks={blocks} cP={cP}; control bad_mid={bad_blocks[1]} c_bad={cP_bad}")
    print(f" accounting: union_fail={union_fail:.6g} m2={m2}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
