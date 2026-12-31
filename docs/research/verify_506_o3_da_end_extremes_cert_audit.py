#!/usr/bin/env python3
"""Independent audit verifier for o3-da-end-extremes-cert-506.md (#506 M2).

No code shared with verify_506_o3_da_end_extremes_cert.py. Stdlib only,
exact integers, deterministic. Run:
  python3 -I docs/research/verify_506_o3_da_end_extremes_cert_audit.py [--mutate]

Prints OK and exits 0 on success; --mutate flips one checked claim and exits 1.
"""
from __future__ import annotations

import os
import random
import sys

MUT = "--mutate" in sys.argv
DNA = "ACGT"


def cyclic_window(S: str, x: int, L: int) -> str:
    h = len(S)
    x %= h
    if x + L <= h:
        return S[x : x + L]
    return S[x:] + S[: L - (h - x)]


def extend(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


def primitive(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def klog(h: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * h:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


class CCounter:
    def __init__(self, S: str, maxlen: int):
        self.S = S
        self.h = len(S)
        self.T = extend(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self._cache: dict[int, dict[str, int]] = {}

    def masks(self, n: int) -> dict[str, int]:
        if n not in self._cache:
            d: dict[str, int] = {}
            for y in range(self.h):
                u = self.T[y : y + n]
                d[u] = d.get(u, 0) | (1 << y)
            self._cache[n] = d
        return self._cache[n]

    def mask(self, u: str) -> int:
        return self.masks(len(u)).get(u, 0)

    def rot(self, M: int, t: int) -> int:
        h = self.h
        t %= h
        if t == 0:
            return M
        return ((M >> t) | (M << (h - t))) & self.full

    def count_pattern(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for off, u in pairs:
            acc &= self.rot(self.mask(u), off)
            if acc == 0:
                return 0
        return acc.bit_count()

    def count_string(self, u: str) -> int:
        return self.mask(u).bit_count()


def advance(ch: str) -> str:
    return DNA[(DNA.index(ch) + 1) % 4]


def build_o3(h: int, L: int, cols: tuple[int, int, int], copy_starts: tuple[int, int, int], seed: int) -> str:
    rng = random.Random(seed)
    S = [rng.choice(DNA) for _ in range(h)]
    Z = S[: L - 1]
    for st in copy_starts:
        for i, ch in enumerate(Z):
            S[st + i] = ch
    for st, col in zip(copy_starts, cols):
        S[st + col] = advance(Z[col])
    return "".join(S)


def da_pattern(F: str, b1: int, b2: int, b3: int, d: int) -> list[tuple[int, str]]:
    lam = len(F)
    return [(0, F[0:b1]), (d - b2, F[d - b2 : d]), (lam - b3, F[lam - b3 : lam])]


def covers(lo: int, hi: int, x: int) -> bool:
    return lo <= x < hi


def one_per_column_ds(a1: int, a2: int, a3: int, b1: int, b2: int, b3: int, lam: int) -> list[int]:
    out = []
    for d in range(b1 + b2, lam - b3 + 1):
        if covers(0, b1, a1) and covers(d - b2, d, a2) and covers(lam - b3, lam, a3):
            out.append(d)
    return out


def check_A_negative_o3() -> tuple[bool, str]:
    # Imported O3 negative witness parameters.
    L = 1000
    lam = L - 1
    h = 7000
    S = build_o3(h, L, (100, 450, 800), (2000, 3500, 5000), 50661)
    F = S[:lam]
    C = CCounter(S, lam + 2)
    cF = C.count_string(F)
    kS = min(klog(h), L // 2)
    ok = (cF == 1 and kS == 39 and primitive(S))
    # No split makes extremes end-accessible.
    no_end = True
    for b1 in range(1, kS - 1):
        for b2 in range(1, kS - b1):
            b3 = kS - b1 - b2
            left = 100 < b1           # a1 in [0,b1)
            right = 800 >= lam - b3   # a3 in [lam-b3,lam)
            if left and right:
                no_end = False
    # And no DA placement covers all three variant columns (structural consequence).
    no_cover_all = True
    for b1 in range(1, kS - 1):
        for b2 in range(1, kS - b1):
            b3 = kS - b1 - b2
            for d in range(b1 + b2, lam - b3 + 1):
                cov = [covers(0, b1, a) or covers(d - b2, d, a) or covers(lam - b3, lam, a)
                       for a in (100, 450, 800)]
                if all(cov):
                    no_cover_all = False
    ok = ok and no_end and no_cover_all
    if MUT:
        ok = (cF != 1) and ok  # impossible
    return ok, f"cF={cF} kS={kS} prim={primitive(S)} no_end={no_end} no_cover_all={no_cover_all}"


def check_B_positive_witness() -> tuple[bool, str]:
    L = 1000
    lam = L - 1
    h = 7000
    cols = (2, 450, 997)
    copy_starts = (2000, 3500, 5000)
    S = build_o3(h, L, cols, copy_starts, 20261227)
    F = S[:lam]
    C = CCounter(S, lam + 2)
    cF = C.count_string(F)
    b1, b2, b3 = 3, 3, 3
    a1, a2, a3 = cols
    end_accessible = covers(0, b1, a1) and covers(lam - b3, lam, a3)
    opc_ds = one_per_column_ds(a1, a2, a3, b1, b2, b3, lam)
    # exact formula: d in [a2+1,a2+b2] intersect admissible
    formula = [d for d in range(a2 + 1, a2 + b2 + 1) if b1 + b2 <= d <= lam - b3]
    # named near-copy differences
    named_ok = True
    for st, col in zip(copy_starts, cols):
        G = cyclic_window(S, st, lam)
        diffs = [i for i in range(lam) if G[i] != F[i]]
        if diffs != [col]:
            named_ok = False
    # certificate d=451 (as stated) is one-per-column and count 1
    d451 = 451
    cert_count = C.count_pattern(da_pattern(F, b1, b2, b3, d451))
    cert_opc = d451 in opc_ds
    # every non-opc has count >=2
    non_opc_ge2 = True
    opc_set = set(opc_ds)
    for d in range(b1 + b2, lam - b3 + 1):
        if d in opc_set:
            continue
        cnt = C.count_pattern(da_pattern(F, b1, b2, b3, d))
        if cnt < 2:
            non_opc_ge2 = False
    ok = (cF == 1 and primitive(S) and end_accessible and opc_ds == formula
          and opc_ds == [451, 452, 453] and named_ok and cert_count == 1
          and cert_opc and non_opc_ge2)
    if MUT:
        ok = ok and (cert_count == 2)  # false
    return ok, (f"cF={cF} prim={primitive(S)} end_acc={end_accessible} opc={opc_ds} "
                f"formula={formula} named={named_ok} d451_count={cert_count} non_opc_ge2={non_opc_ge2}")


def check_C_characterization() -> tuple[bool, str]:
    # Independent structural check of Lemma 1 argument.
    # A1 cannot cover a2/a3; A3 cannot cover a1/a2; middle covers <=1 variant col.
    L = 1000
    lam = L - 1
    h = 7000
    cols = (2, 450, 997)
    S = build_o3(h, L, cols, (2000, 3500, 5000), 20261227)
    F = S[:lam]
    C = CCounter(S, lam + 2)
    a1, a2, a3 = cols
    beta = min(a2 - a1, a3 - a2)
    ok = C.count_string(F) == 1
    # fixed-end exclusivity and middle-range nonemptiness under hypotheses
    for b1, b2, b3 in [(3, 3, 3), (2, 5, 2), (10, 5, 10), (1, 6, 2)]:
        k = b1 + b2 + b3
        if k > beta:
            continue
        A1 = (0, b1)
        A3 = (lam - b3, lam)
        # A1 cannot cover a2/a3
        ok = ok and (not covers(*A1, a2)) and (not covers(*A1, a3))
        # A3 cannot cover a1/a2
        ok = ok and (not covers(*A3, a1)) and (not covers(*A3, a2))
        # if end-accessible, d=a2+1 is admissible and gives one-per-column
        if covers(*A1, a1) and covers(*A3, a3):
            d0 = a2 + 1
            ok = ok and (b1 + b2 <= d0 <= lam - b3)
            ok = ok and covers(d0 - b2, d0, a2)
            # all one-per-column are exactly formula
            opc = one_per_column_ds(a1, a2, a3, b1, b2, b3, lam)
            formula = [d for d in range(a2 + 1, a2 + b2 + 1) if b1 + b2 <= d <= lam - b3]
            ok = ok and (opc == formula)
            # every opc excludes named near-copies structurally? check counts are cert-like or >=1
            # and every non-opc misses some column => count >=2
            for d in range(b1 + b2, lam - b3 + 1):
                cnt = C.count_pattern(da_pattern(F, b1, b2, b3, d))
                cov = [covers(*A1, a1), covers(d - b2, d, a2), covers(*A3, a3)]
                if not all(cov):
                    ok = ok and (cnt >= 2)
                else:
                    ok = ok and (cnt >= 1)
        else:
            # no one-per-column exists and all counts >=2
            opc = one_per_column_ds(a1, a2, a3, b1, b2, b3, lam)
            ok = ok and (opc == [])
            for d in range(b1 + b2, lam - b3 + 1):
                cnt = C.count_pattern(da_pattern(F, b1, b2, b3, d))
                ok = ok and (cnt >= 2)
    if MUT:
        ok = not ok
    return ok, f"beta={beta} checked_splits"


def check_D_random_structural() -> tuple[bool, str]:
    rng = random.Random(20261231)
    checked = 0
    ok = True
    for _ in range(40):
        L = 100
        lam = L - 1
        h = 700
        a1 = rng.randint(1, 12)
        a2 = rng.randint(40, 55)
        a3 = rng.randint(90, 97)
        b1 = rng.randint(2, 8)
        b2 = rng.randint(2, 8)
        b3 = rng.randint(2, 8)
        if b1 + b2 + b3 > min(a2 - a1, a3 - a2):
            continue
        S = build_o3(h, L, (a1, a2, a3), (200, 350, 500), rng.randint(0, 10**9))
        F = S[:lam]
        C = CCounter(S, lam + 2)
        cF = C.count_string(F)
        if cF != 1:
            continue
        end_accessible = covers(0, b1, a1) and covers(lam - b3, lam, a3)
        opc = one_per_column_ds(a1, a2, a3, b1, b2, b3, lam)
        ok = ok and ((len(opc) > 0) == end_accessible)
        if end_accessible:
            formula = [d for d in range(a2 + 1, a2 + b2 + 1) if b1 + b2 <= d <= lam - b3]
            ok = ok and (opc == formula)
        for d in range(b1 + b2, lam - b3 + 1):
            cov = [covers(0, b1, a1), covers(d - b2, d, a2), covers(lam - b3, lam, a3)]
            cnt = C.count_pattern(da_pattern(F, b1, b2, b3, d))
            if not all(cov):
                ok = ok and (cnt >= 2)
        checked += 1
    ok = ok and checked >= 5
    if MUT:
        ok = ok and False
    return ok, f"checked={checked}"


def check_L_links() -> tuple[bool, str]:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-da-end-extremes-cert-506.md")
    text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
    required = [
        "o3-three-block-affordable-obstruction-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "three-block-o3-506.md",
        "verify_506_o3_da_end_extremes_cert.py",
        "joint-input-linear-goal-506.md",
    ]
    ok = os.path.exists(note) and all(r in text for r in required)
    # scope markers
    ok = ok and ("not claimed" in text.lower() or "No claim is made" in text)
    ok = ok and ("milestone 2 is not claimed" in text.lower() or "milestone 2 is not claimed" in text)
    if MUT:
        ok = not ok
    return ok, f"note_exists={os.path.exists(note)} refs={all(r in text for r in required)}"


def main() -> int:
    checks = [
        ("A", check_A_negative_o3),
        ("B", check_B_positive_witness),
        ("C", check_C_characterization),
        ("D", check_D_random_structural),
        ("L", check_L_links),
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
