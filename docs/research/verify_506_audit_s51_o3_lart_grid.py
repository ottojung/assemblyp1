#!/usr/bin/env python3
"""Independent audit verifier for commit 2aaff7bad (O3 LART finite-gap grid, #506 M2).

Stdlib only. Run: python3 -I docs/research/verify_506_audit_s51_o3_lart_grid.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import subprocess
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"
SRC = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family6_506"
COMMIT = "2aaff7badbec7fd87c4e325e942a2202afd4666b"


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

    def pat_count(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()


def make_o3(cols: tuple[int, int, int] = (100, 450, 800)) -> tuple[str, int]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    for (pos, off) in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000


def lart_patterns(F: str, b1: int, b2: int, b3: int, g: int) -> list[tuple[int, list[tuple[int, str]]]]:
    lam = len(F)
    out = []
    for d in range(b1 + b2, lam - g + 1):
        out.append((d, [
            (0, F[0:b1]),
            (d - b2, F[d - b2:d]),
            (d + g - b3, F[d + g - b3:d + g]),
        ]))
    return out


def covers(blocks: list[tuple[int, int]], c: int) -> bool:
    return any(s <= c < s + bl for s, bl in blocks)


def I_interval(a2: int, a3: int, b1: int, b2: int, b3: int, g: int, lam: int) -> list[int]:
    lo = max(a2 + 1, a3 + 1 - g, b1 + b2)
    hi = min(a2 + b2, a3 + b3 - g, lam - g)
    return list(range(lo, hi + 1))


def note_feasible(g: int, b1: int, b2: int, b3: int, lam: int) -> bool:
    # definition as written in note/verifier
    return b3 <= g <= lam - b3 - (b1 + b2)


def actual_nonempty_d(g: int, b1: int, b2: int, b3: int, lam: int) -> bool:
    # actual LART nonempty admissible-d condition
    return g >= b3 and (b1 + b2) <= (lam - g)


def check_A_commit_and_scope() -> None:
    r = subprocess.run(["git", "-C", SRC, "show", "--name-only", COMMIT], capture_output=True, text=True)
    ok = r.returncode == 0
    names = set(r.stdout.strip().splitlines())
    ok = ok and {"docs/research/o3-lart-grid-506.md", "docs/research/verify_506_o3_lart_grid.py"}.issubset(names)
    note = open(os.path.join(SRC, "docs/research/o3-lart-grid-506.md")).read()
    for marker in [
        "epsilon = 1/20",
        "not independently audited",
        "not Lean-checked",
        "[proved]",
        "[numerical]",
        "O(|G|*L)",
        "milestone 2 is not claimed",
    ]:
        ok = ok and (marker in note)
    ok = ok and ("not milestone 2 closure" in note.lower())
    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("A: commit/scope markers failed")


def check_B_arithmetic() -> None:
    # Independent Lemma 1(c),(d) arithmetic
    cases = [
        (5, 450, 800, 13, 13, 13, 999, 100, 11),
        (5, 450, 520, 13, 13, 13, 999, 58, 3),
        (2, 100, 300, 5, 10, 7, 999, 180, 4),
        (7, 333, 777, 9, 11, 12, 1200, 400, 5),
    ]
    ok = True
    for (a1, a2, a3, b1, b2, b3, lam, g0, m) in cases:
        D32 = a3 - a2
        s = b2 + b3 - 1
        G = [g0 + j * s for j in range(m)]
        for g in G:
            arith = (D32 - b2 + 1 <= g <= D32 + b3 - 1)
            eq = (g - b3 + 1 <= D32 <= g + b2 - 1)
            ok = ok and (arith == eq)
            inter = [d for d in range(max(a2 + 1, a3 + 1 - g), min(a2 + b2, a3 + b3 - g) + 1)]
            ok = ok and ((len(inter) > 0) == arith)
            I = I_interval(a2, a3, b1, b2, b3, g, lam)
            if a2 >= b1 + b2 - 1 and a3 + b3 <= lam and arith:
                ok = ok and len(I) > 0
            # I is subset of arithmetic intersection and admissible range
            for d in I:
                ok = ok and (a2 + 1 <= d <= a2 + b2)
                ok = ok and (a3 + 1 - g <= d <= a3 + b3 - g)
                ok = ok and (b1 + b2 <= d <= lam - g)
        # contiguous coverage
        J = list(range(g0 - b3 + 1, g0 - b3 + 1 + m * s))
        covered = []
        for j, g in enumerate(G):
            w = list(range(g - b3 + 1, g + b2 - 1 + 1))
            ok = ok and len(w) == s
            covered.extend(w)
            if j + 1 < len(G):
                ok = ok and (w[-1] + 1 == (G[j + 1] - b3 + 1))
        ok = ok and covered == J
        # pigeonhole
        total = 0
        seen = set()
        for g in G:
            for x in range(g - b3 + 1, g + b2 - 1 + 1):
                seen.add(x)
                total += 1
        ok = ok and len(seen) <= len(G) * s
    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("B: arithmetic/grid checks failed")


def check_C_feasibility_caveat() -> None:
    # Conservative definition caveat is real but non-blocking.
    lam, b1, b2, b3 = 999, 13, 13, 13
    diff = [g for g in range(-10, lam + 10) if actual_nonempty_d(g, b1, b2, b3, lam) != note_feasible(g, b1, b2, b3, lam)]
    # note-feasible implies actual-nonempty
    ok = all(actual_nonempty_d(g, b1, b2, b3, lam) for g in range(-10, lam + 10) if note_feasible(g, b1, b2, b3, lam))
    # and there is a small conservative gap
    ok = ok and len(diff) == 13 and min(diff) == 961 and max(diff) == 973
    # witnesses are inside note-feasible
    for g in [100, 125, 350, 70, 58]:
        ok = ok and note_feasible(g, b1, b2, b3, lam)
    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("C: feasibility caveat check failed")


def check_D_witnesses() -> None:
    b1, b2, b3 = 13, 13, 13
    s = b2 + b3 - 1
    ok = (s == 25)

    # Witness 1: D32=350
    S, L = make_o3((5, 450, 800))
    lam = L - 1
    F = S[:lam]
    cols = (5, 450, 800)
    D32 = cols[2] - cols[1]
    ok = ok and D32 == 350 and len(S) == 7000 and L == 1000 and is_prim(S)
    C = Counts(S, 1205)
    ok = ok and C.pat_count([(0, F)]) == 1
    # near-copies differ only at variant columns
    for (off, col) in ((2000, 5), (3500, 450), (5000, 800)):
        Gc = cyc(S, off, lam)
        diffs = [i for i in range(lam) if F[i] != Gc[i]]
        ok = ok and Gc != F and diffs == [col]
    ok = ok and cols[0] < b1 and cols[2] < lam - b3
    ok = ok and cols[1] >= b1 + b2 - 1 and cols[2] + b3 <= lam

    # g=100 obstructed
    g_bad = 100
    ok = ok and len(I_interval(cols[1], cols[2], b1, b2, b3, g_bad, lam)) == 0
    bad = [C.pat_count(p) for _, p in lart_patterns(F, b1, b2, b3, g_bad)]
    ok = ok and len(bad) > 0 and min(bad) >= 2

    # G_2(100) still obstructed
    G2 = [100, 125]
    cov2 = set()
    for g in G2:
        cov2.update(range(g - b3 + 1, g + b2 - 1 + 1))
    ok = ok and D32 not in cov2
    G2_counts = []
    for g in G2:
        for _, p in lart_patterns(F, b1, b2, b3, g):
            G2_counts.append(C.pat_count(p))
    ok = ok and len(G2_counts) > 0 and min(G2_counts) >= 2

    # G_11(100) certifies
    G11 = [100 + 25 * j for j in range(11)]
    ok = ok and G11[-1] == 350
    cov11 = set()
    for g in G11:
        cov11.update(range(g - b3 + 1, g + b2 - 1 + 1))
    ok = ok and D32 in cov11
    certs = []
    for g in G11:
        I = I_interval(cols[1], cols[2], b1, b2, b3, g, lam)
        for d, p in lart_patterns(F, b1, b2, b3, g):
            c = C.pat_count(p)
            if c == 1:
                ok = ok and d in I
                blocks = [(0, b1), (d - b2, b2), (d + g - b3, b3)]
                ok = ok and all(covers(blocks, col) for col in cols)
                certs.append((g, d))
    ok = ok and len(certs) >= 1
    ok = ok and any(g - b3 + 1 <= D32 <= g + b2 - 1 for g, _ in certs)

    # Witness 2: D32=70
    S2, L2 = make_o3((5, 450, 520))
    lam2 = L2 - 1
    F2 = S2[:lam2]
    cols2 = (5, 450, 520)
    D32_2 = 70
    C2 = Counts(S2, 1205)
    ok = ok and C2.pat_count([(0, F2)]) == 1
    ok = ok and cols2[0] < b1 and cols2[2] < lam2 - b3
    ok = ok and len(I_interval(cols2[1], cols2[2], b1, b2, b3, 100, lam2)) == 0
    ok = ok and min(C2.pat_count(p) for _, p in lart_patterns(F2, b1, b2, b3, 100)) >= 2
    ok = ok and len(I_interval(cols2[1], cols2[2], b1, b2, b3, 70, lam2)) > 0
    certs2 = [(d, C2.pat_count(p)) for d, p in lart_patterns(F2, b1, b2, b3, 70) if C2.pat_count(p) == 1]
    ok = ok and len(certs2) >= 1
    # outside grid obstruction
    G2b = [100, 125]
    cov2b = set()
    for g in G2b:
        cov2b.update(range(g - b3 + 1, g + b2 - 1 + 1))
    ok = ok and D32_2 not in cov2b
    outside = []
    for g in G2b:
        for _, p in lart_patterns(F2, b1, b2, b3, g):
            outside.append(C2.pat_count(p))
    ok = ok and min(outside) >= 2

    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("D: witness checks failed")


def check_E_source_verifier() -> None:
    # Run the audited verifier and its --mutate mode.
    r = subprocess.run(["python3", "-I", "docs/research/verify_506_o3_lart_grid.py"],
                       cwd=SRC, capture_output=True, text=True)
    ok = (r.returncode == 0 and r.stdout.strip() == "OK")
    r2 = subprocess.run(["python3", "-I", "docs/research/verify_506_o3_lart_grid.py", "--mutate"],
                        cwd=SRC, capture_output=True, text=True)
    ok = ok and (r2.returncode == 1)
    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("E: source verifier / mutate check failed")


def main() -> None:
    check_A_commit_and_scope()
    check_B_arithmetic()
    check_C_feasibility_caveat()
    check_D_witnesses()
    check_E_source_verifier()
    if MUT:
        raise SystemExit("MUTATION: checks unexpectedly passed")
    print("OK")


if __name__ == "__main__":
    main()
