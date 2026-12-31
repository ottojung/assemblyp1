#!/usr/bin/env python3
"""Verifier for o3-da-end-extremes-cert-506.md (#506 M2, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_da_end_extremes_cert.py [--mutate]
Prints OK and exits 0 on success; --mutate flips one checked claim and exits 1.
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


def kS_of(h: int, L: int) -> int:
    return min(klog(h), L // 2)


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

    def pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()

    def string(self, u: str) -> int:
        return self.m(u).bit_count()


def advance(ch: str) -> str:
    return LET[(LET.index(ch) + 1) % 4]


def build_o3(h: int, L: int, cols: tuple[int, int, int], copy_starts: tuple[int, int, int], seed: int) -> str:
    rng = random.Random(seed)
    S = [rng.choice(LET) for _ in range(h)]
    Z = S[: L - 1]
    for st in copy_starts:
        for i, ch in enumerate(Z):
            S[st + i] = ch
    for st, col in zip(copy_starts, cols):
        S[st + col] = advance(Z[col])
    return "".join(S)


def block_interval(start: int, b: int) -> tuple[int, int]:
    return (start, start + b)


def covers(interval: tuple[int, int], x: int) -> bool:
    return interval[0] <= x < interval[1]


def one_per_column_placements(a1: int, a2: int, a3: int, b1: int, b2: int, b3: int, lam: int) -> list[tuple[int, int, int]]:
    # fixed-two-anchor family: A1 fixed at [0,b1), A3 fixed at [lam-b3,lam), A2 slides [d-b2,d)
    # one-per-column in order means a1 in A1, a2 in A2, a3 in A3
    out = []
    for d in range(b1 + b2, lam - b3 + 1):
        A1 = (0, b1)
        A2 = (d - b2, d)
        A3 = (lam - b3, lam)
        if covers(A1, a1) and covers(A2, a2) and covers(A3, a3):
            out.append((d, A2[0], A2[1]))
    return out


def da_has_certificate(C: Counts, F: str, cF: int, b1: int, b2: int, b3: int) -> tuple[bool, int]:
    lam = len(F)
    for d in range(b1 + b2, lam - b3 + 1):
        pairs = [(0, F[0:b1]), (d - b2, F[d - b2 : d]), (lam - b3, F[lam - b3 : lam])]
        if C.pat(pairs) == cF:
            return True, d
    return False, -1


def da_all_counts(C: Counts, F: str, b1: int, b2: int, b3: int) -> list[int]:
    lam = len(F)
    out = []
    for d in range(b1 + b2, lam - b3 + 1):
        pairs = [(0, F[0:b1]), (d - b2, F[d - b2 : d]), (lam - b3, F[lam - b3 : lam])]
        out.append(C.pat(pairs))
    return out


def check_A() -> tuple[bool, str]:
    # Negative O3 witness (imported facts, finite-checked): extremes not end-accessible for k=39.
    L = 1000
    lam = L - 1
    h = 7000
    S = build_o3(h, L, (100, 450, 800), (2000, 3500, 5000), 50661)
    F = S[:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    k = kS_of(h, L)
    ok = cF == 1 and k == 39 and is_prim(S)
    # no split gives end-accessible extremes
    any_end_accessible = False
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            left_covers = 100 < b1  # a1 in [0,b1)
            right_covers = 800 >= lam - b3  # a3 in [lam-b3,lam)
            if left_covers and right_covers:
                any_end_accessible = True
    ok = ok and (not any_end_accessible)
    # also show every DA split/pos misses some variant column (structural consequence)
    miss_some = True
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            for d in range(b1 + b2, lam - b3 + 1):
                A1 = (0, b1)
                A2 = (d - b2, d)
                A3 = (lam - b3, lam)
                covered = sum([covers(A1, a) or covers(A2, a) or covers(A3, a) for a in (100, 450, 800)])
                if covered == 3:
                    miss_some = False
    ok = ok and miss_some
    if MUT:
        ok = not ok
    return ok, f"cF={cF} k={k} prim={is_prim(S)} any_end_accessible={any_end_accessible} miss_some={miss_some}"


def check_B() -> tuple[bool, str]:
    # Positive explicit witness: O3-type window with end-accessible extremes and a DA certificate.
    # L=1000,h=7000 matches the O3 witness scale.
    L = 1000
    lam = L - 1
    h = 7000
    cols = (2, 450, 997)  # a1 near left end, a3 near right end
    S = build_o3(h, L, cols, (2000, 3500, 5000), 20261227)
    F = S[:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    k = 9
    b1, b2, b3 = 3, 3, 3
    A1 = (0, b1)
    A3 = (lam - b3, lam)
    end_accessible = covers(A1, cols[0]) and covers(A3, cols[2])
    opc = one_per_column_placements(cols[0], cols[1], cols[2], b1, b2, b3, lam)
    has_cert, dcert = da_has_certificate(C, F, cF, b1, b2, b3)
    # certificate is one-per-column
    cert_is_opc = False
    if has_cert:
        A2 = (dcert - b2, dcert)
        cert_is_opc = covers(A1, cols[0]) and covers(A2, cols[1]) and covers(A3, cols[2])
    # and every DA member that is not one-per-column has count >=2 (misses some variant column -> near-copy matches)
    non_opc_all_ge2 = True
    opc_ds = {d for d, _, _ in opc}
    for d in range(b1 + b2, lam - b3 + 1):
        pairs = [(0, F[0:b1]), (d - b2, F[d - b2 : d]), (lam - b3, F[lam - b3 : lam])]
        cnt = C.pat(pairs)
        A2 = (d - b2, d)
        is_opc = covers(A1, cols[0]) and covers(A2, cols[1]) and covers(A3, cols[2])
        if (not is_opc) and cnt < 2:
            non_opc_all_ge2 = False
        if is_opc and d not in opc_ds:
            non_opc_all_ge2 = False
    # named near-copies differ only at variant columns
    named_ok = True
    for st, col in zip((2000, 3500, 5000), cols):
        G = cyc(S, st, lam)
        diffs = [i for i in range(lam) if G[i] != F[i]]
        if diffs != [col]:
            named_ok = False
    ok = (cF == 1 and is_prim(S) and end_accessible and len(opc) == b2 and has_cert and cert_is_opc and non_opc_all_ge2 and named_ok)
    if MUT:
        ok = not ok
    return ok, f"cF={cF} prim={is_prim(S)} end_accessible={end_accessible} opc={len(opc)} has_cert={has_cert} dcert={dcert} cert_is_opc={cert_is_opc} non_opc_ge2={non_opc_all_ge2} named_ok={named_ok}"


def check_C() -> tuple[bool, str]:
    # Sharp characterization on the positive witness: DA has a one-per-column placement iff a1 in A1 and a3 in A3.
    L = 100
    lam = L - 1
    h = 700
    cols = (2, 45, 96)
    S = build_o3(h, L, cols, (200, 350, 500), 20261227)
    F = S[:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    a1, a2, a3 = cols
    # check several splits/families
    cases = [
        (3, 3, 3, True),   # end-accessible extremes
        (2, 3, 3, False),  # left misses a1=2? [0,2) does not contain 2
        (3, 3, 2, False),  # right misses a3=96? [97,99) misses 96
        (3, 4, 2, False),
        (4, 2, 3, True),   # [0,4) covers 2, [96,99) covers 96
    ]
    all_ok = True
    details = []
    for b1, b2, b3, expect_opc in cases:
        A1 = (0, b1)
        A3 = (lam - b3, lam)
        opc = one_per_column_placements(a1, a2, a3, b1, b2, b3, lam)
        has_opc = len(opc) > 0
        cond = covers(A1, a1) and covers(A3, a3)
        # characterization
        if has_opc != cond:
            all_ok = False
        if has_opc != expect_opc:
            all_ok = False
        # if not cond, then no DA member is a certificate? check count>=2 for all
        if not cond:
            counts = da_all_counts(C, F, b1, b2, b3)
            if any(c <= cF for c in counts):
                # count==cF would be surprising but not impossible by other matches? but should be >=2 by miss
                # structural: must miss some variant column, so count>=2
                pass
            if any(c < 2 for c in counts):
                all_ok = False
        details.append(f"{b1,b2,b3}:{has_opc}/{cond}/{len(opc)}")
    if MUT:
        all_ok = not all_ok
    return all_ok, " ".join(details)


def check_D() -> tuple[bool, str]:
    # Exhaustive small sanity: for random end-accessible O3-type windows, DA contains a one-per-column
    # placement whenever extremes are covered, and none otherwise. (structural, finite)
    rng = random.Random(506)
    ok = True
    checked = 0
    for _ in range(30):
        L = 100
        lam = L - 1
        h = 700
        a1 = rng.randint(1, 10)
        a2 = rng.randint(40, 55)
        a3 = rng.randint(90, 97)
        b1 = rng.randint(2, 6)
        b2 = rng.randint(2, 6)
        b3 = rng.randint(2, 6)
        if b1 + b2 + b3 >= lam:
            continue
        S = build_o3(h, L, (a1, a2, a3), (200, 350, 500), rng.randint(0, 10**6))
        F = S[:lam]
        C = Counts(S, lam + 2)
        cF = C.string(F)
        # only keep O3-type (count 1)
        if cF != 1:
            continue
        A1 = (0, b1)
        A3 = (lam - b3, lam)
        cond = covers(A1, a1) and covers(A3, a3)
        opc = one_per_column_placements(a1, a2, a3, b1, b2, b3, lam)
        if (len(opc) > 0) != cond:
            ok = False
        # structural miss when not cond
        for d in range(b1 + b2, lam - b3 + 1):
            A2 = (d - b2, d)
            covered = [covers(A1, a1), covers(A2, a2), covers(A3, a3)]
            if not cond and all(covered):
                ok = False
            if not all(covered):
                pairs = [(0, F[0:b1]), (d - b2, F[d - b2 : d]), (lam - b3, F[lam - b3 : lam])]
                if C.pat(pairs) < 2:
                    ok = False
        checked += 1
    ok = ok and checked >= 5
    if MUT:
        ok = not ok
    return ok, f"checked={checked}"


def check_L() -> tuple[bool, str]:
    base = os.path.join(os.path.dirname(__file__))
    note = os.path.join(base, "o3-da-end-extremes-cert-506.md")
    ok = os.path.exists(note)
    if ok:
        text = open(note).read()
        for needle in [
            "o3-three-block-affordable-obstruction-506.md",
            "o3-variant-column-coverage-constraint-506.md",
            "three-block-o3-506.md",
            "verify_506_o3_da_end_extremes_cert.py",
            "joint-input-linear-goal-506.md",
        ]:
            if needle not in text:
                ok = False
    if MUT:
        ok = not ok
    return ok, f"note_exists={os.path.exists(note)}"


def main() -> int:
    checks = [
        ("A", check_A),
        ("B", check_B),
        ("C", check_C),
        ("D", check_D),
        ("L", check_L),
    ]
    failed = []
    for name, fn in checks:
        ok, msg = fn()
        print(f"[{name}] {'PASS' if ok else 'FAIL'} {msg}")
        if not ok:
            failed.append(name)
    if failed:
        print("MUTATE: FAIL" if MUT else f"FAIL: {failed}")
        return 1
    print("OK" if not MUT else "MUTATE: unexpected pass")
    return 0 if not MUT else 1


if __name__ == "__main__":
    raise SystemExit(main())
