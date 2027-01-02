#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL36-506.

Finite exhaustive + Hoeffding-union extension of hL34/hL35 to all primitive
spread three-defect families at L=12.

hL34 certified the near-constant-filtered read mode for the primitive spread
three-defect classes at L=7,8,9,10. hL35 extended this to L=11 (7 classes;
L=11 is prime so all spread 3-defect classes are primitive). This follow-up
extends the same exact exhaustive certificate to L=12 (9 primitive classes).
The L=12 enumeration contains one spread-but-non-primitive class (gaps
4,4,4, period 4), which is outside M2 scope and is excluded explicitly.

For every primitive spread three-defect class at L=12, the source rotation
class is the unique kept maximizer of W_S (hence of P_S) among all strings kept
by the near-constant filter (distance > 1 from every constant). A
Hoeffding-union finite-sample bound is given.

This is a finite certified subcase only. No M2 closure claim. No parametric
all-L claim. No lower bound.

Companion research note: spread-nearperiodic-hL36-506.md
Stdlib only; python3 -I; exact integer arithmetic for W/gamma_W;
floating point only for the displayed Hoeffding bound.

Uses an embedded C helper (compiled with cc at runtime, stdlib ctypes) for the
L=12 exhaustive scan; falls back to pure Python if cc is unavailable.

--mutate flips one assertion and exits 1.
"""

from __future__ import annotations

import argparse
import ctypes
import itertools
import math
import os
import subprocess
import tempfile


Q = 4  # A=0, B=1, C=2, G=3
ALPH = range(Q)

C_SRC = r'''
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;

static void u128_to_parts(u128 v, unsigned long long *hi, unsigned long long *lo) {
    *lo = (unsigned long long)v;
    *hi = (unsigned long long)(v >> 64);
}

static int is_near_constant(const unsigned char *y, int L) {
    int counts[4] = {0,0,0,0};
    for (int i = 0; i < L; i++) counts[y[i]]++;
    for (int c = 0; c < 4; c++) if (counts[c] >= L - 1) return 1;
    return 0;
}

static int is_rotation_of(const unsigned char *y, const unsigned char *s, int L) {
    for (int r = 0; r < L; r++) {
        int ok = 1;
        for (int j = 0; j < L; j++) {
            if (y[j] != s[(j + r) % L]) { ok = 0; break; }
        }
        if (ok) return 1;
    }
    return 0;
}

static u128 W_of(const unsigned char *s, const unsigned char *y, int L,
                 const u128 *pow57) {
    u128 total = 0;
    for (int r = 0; r < L; r++) {
        int m = 0;
        for (int j = 0; j < L; j++) {
            if (y[j] == s[(j + r) % L]) m++;
        }
        total += pow57[m];
    }
    return total;
}

/*
 * Scan all Q^L strings y. Output Ws/best as (hi,lo) 128-bit pairs.
 */
void scan(int L, const unsigned char *s,
          unsigned long long *out_ws_hi, unsigned long long *out_ws_lo,
          unsigned long long *out_best_hi, unsigned long long *out_best_lo,
          unsigned long long *out_kept,
          unsigned long long *out_nbad) {
    u128 pow57[40];
    pow57[0] = 1;
    for (int i = 1; i <= L; i++) pow57[i] = pow57[i-1] * (u128)57;

    u128 Ws = W_of(s, s, L, pow57);
    u128_to_parts(Ws, out_ws_hi, out_ws_lo);

    unsigned char y[40];
    for (int i = 0; i < L; i++) y[i] = 0;

    unsigned long long total = 1;
    for (int i = 0; i < L; i++) total *= 4ULL;

    u128 best = 0;
    unsigned long long kept = 0;
    unsigned long long nbad = 0;

    for (unsigned long long idx = 0; idx < total; idx++) {
        /* decode idx into y (little-endian base 4) */
        unsigned long long v = idx;
        for (int i = 0; i < L; i++) { y[i] = (unsigned char)(v & 3ULL); v >>= 2; }

        if (is_near_constant(y, L)) continue;
        if (is_rotation_of(y, s, L)) continue;
        kept++;
        u128 wy = W_of(s, y, L, pow57);
        if (wy > best) best = wy;
        if (wy >= Ws) nbad++;
    }

    u128_to_parts(best, out_best_hi, out_best_lo);
    *out_kept = kept;
    *out_nbad = nbad;
}
'''


def compile_helper():
    """Compile embedded C helper with cc; return ctypes CDLL or None."""
    cc = None
    for name in ("cc", "gcc", "clang"):
        path = subprocess.run(["which", name], capture_output=True, text=True)
        if path.returncode == 0 and path.stdout.strip():
            cc = path.stdout.strip().splitlines()[0].strip()
            break
    # also try common absolute path
    if cc is None:
        for p in ("/home/lubko/.local/bin/cc", "/usr/bin/cc", "/usr/bin/gcc"):
            if os.path.exists(p):
                cc = p
                break
    if cc is None:
        return None
    tmp = tempfile.mkdtemp(prefix="v506_hL36_")
    src = os.path.join(tmp, "scan.c")
    so = os.path.join(tmp, "scan.so")
    with open(src, "w") as f:
        f.write(C_SRC)
    r = subprocess.run([cc, "-O2", "-shared", "-fPIC", "-o", so, src],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None
    lib = ctypes.CDLL(so)
    lib.scan.argtypes = [
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_ubyte),
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
        ctypes.POINTER(ctypes.c_ulonglong),
    ]
    lib.scan.restype = None
    lib._tmp = tmp
    lib._so = so
    return lib


def s_from_defects(L: int, defects: tuple[int, ...]) -> tuple[int, ...]:
    s = [0] * L
    for d in defects:
        s[d % L] = 1
    return tuple(s)


def W_py(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    L = len(s)
    pow57 = [57 ** k for k in range(L + 1)]
    total = 0
    for r in range(L):
        m = 0
        for j in range(L):
            if y[j] == s[(j + r) % L]:
                m += 1
        total += pow57[m]
    return total


def rotations(s: tuple[int, ...]) -> set[tuple[int, ...]]:
    L = len(s)
    return {tuple(s[(j + r) % L] for j in range(L)) for r in range(L)}


def is_near_constant(y: tuple[int, ...]) -> bool:
    L = len(y)
    counts = [0] * Q
    for c in y:
        counts[c] += 1
    return max(counts) >= L - 1


def is_primitive(s: tuple[int, ...]) -> bool:
    return len(rotations(s)) == len(s)


def spread_three_defect_classes(L: int) -> list[tuple[int, ...]]:
    """Canonical representatives of spread 3-defect classes up to rotation.

    Spread = all cyclic gaps between consecutive defects >= 2.
    """
    seen: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for comb in itertools.combinations(range(L), 3):
        s = s_from_defects(L, comb)
        canon = min(tuple(s[(j + r) % L] for j in range(L)) for r in range(L))
        if canon in seen:
            continue
        seen.add(canon)
        ok = True
        for i in range(3):
            a, b = comb[i], comb[(i + 1) % 3]
            gap = min((b - a) % L, (a - b) % L)
            if gap < 2:
                ok = False
        if not ok:
            continue
        defects = tuple(i for i, c in enumerate(canon) if c == 1)
        out.append(defects)
    return out


def scan_one(L: int, defects: tuple[int, ...], lib) -> dict:
    s = s_from_defects(L, defects)
    assert is_primitive(s)
    # filter keeps source rotations
    for r in range(L):
        rot = tuple(s[(j + r) % L] for j in range(L))
        assert not is_near_constant(rot), (L, defects, r)

    if lib is not None:
        arr = (ctypes.c_ubyte * L)(*s)
        out_ws_hi = ctypes.c_ulonglong()
        out_ws_lo = ctypes.c_ulonglong()
        out_best_hi = ctypes.c_ulonglong()
        out_best_lo = ctypes.c_ulonglong()
        out_kept = ctypes.c_ulonglong()
        out_nbad = ctypes.c_ulonglong()
        lib.scan(L, arr,
                 ctypes.byref(out_ws_hi), ctypes.byref(out_ws_lo),
                 ctypes.byref(out_best_hi), ctypes.byref(out_best_lo),
                 ctypes.byref(out_kept), ctypes.byref(out_nbad))
        Ws = (int(out_ws_hi.value) << 64) + int(out_ws_lo.value)
        best = (int(out_best_hi.value) << 64) + int(out_best_lo.value)
        kept = int(out_kept.value)
        nbad = int(out_nbad.value)
    else:
        # pure python fallback
        rots = rotations(s)
        Ws = W_py(s, s)
        pow57 = [57 ** k for k in range(L + 1)]
        srots = [tuple(s[(j + r) % L] for j in range(L)) for r in range(L)]
        best = -1
        kept = 0
        nbad = 0
        for y in itertools.product(range(Q), repeat=L):
            if is_near_constant(y):
                continue
            if y in rots:
                continue
            kept += 1
            wy = 0
            for sr in srots:
                m = 0
                for j in range(L):
                    if y[j] == sr[j]:
                        m += 1
                wy += pow57[m]
            if wy > best:
                best = wy
            if wy >= Ws:
                nbad += 1

    gap = Ws - best
    gamma = gap / (L * (60 ** L))
    delta = 1 / 8
    n_needed = math.ceil(2 * math.log(kept / delta) / (gamma * gamma))
    bound = kept * math.exp(-n_needed * gamma * gamma / 2.0)
    bound_prev = kept * math.exp(-(n_needed - 1) * gamma * gamma / 2.0) if n_needed > 1 else 999.0
    # exact kept-count formula: 4^L total minus 4 constant, minus 12L distance-1,
    # minus L source rotations (disjoint from near-constant for L>=5).
    assert kept == Q ** L - Q - 3 * Q * L - L
    return {
        "L": L,
        "defects": defects,
        "Ws": Ws,
        "bestKept": best,
        "gapW": gap,
        "gamma": gamma,
        "Mkept": kept,
        "n": n_needed,
        "bound": bound,
        "boundPrev": bound_prev,
        "nbad": nbad,
    }


def check_L12(lib, mutate: bool = False) -> list[dict]:
    L = 12
    classes = spread_three_defect_classes(L)
    prim = [d for d in classes if is_primitive(s_from_defects(L, d))]
    nonprim = [d for d in classes if not is_primitive(s_from_defects(L, d))]
    # L=12: exactly one spread 3-defect class is non-primitive: gaps (4,4,4),
    # period 4. It is outside M2 scope and excluded.
    assert len(nonprim) == 1, (L, nonprim)
    np = nonprim[0]
    np_s = s_from_defects(L, np)
    assert not is_primitive(np_s)
    assert len(rotations(np_s)) == 4
    # confirm it's the (4,4,4) gap class
    ds = list(np)
    gaps = sorted(((ds[(i + 1) % 3] - ds[i]) % L) for i in range(3))
    assert gaps == [4, 4, 4], (np, gaps)

    # 7 gap partitions of 12 into 3 parts >=2: (2,2,8),(2,3,7),(2,4,6),(2,5,5),
    # (3,3,6),(3,4,5),(4,4,4). Up to cyclic order this gives 10 spread classes;
    # removing the non-primitive (4,4,4) leaves 9 primitive classes.
    assert len(classes) == 10, (L, len(classes), classes)
    assert len(prim) == 9, (L, len(prim), prim)

    results = []
    for defects in prim:
        r = scan_one(L, defects, lib)
        assert r["nbad"] == 0, r
        assert r["gapW"] > 0, r
        assert r["bound"] < 1 / 8, r
        assert r["boundPrev"] >= 1 / 8 - 1e-12, r
        results.append(r)
        print(
            f"L={L} defects={defects} Ws={r['Ws']} bestKept={r['bestKept']} "
            f"gapW={r['gapW']} Mkept={r['Mkept']} n={r['n']} bound={r['bound']:.12g}"
        )
    if mutate:
        # flip one assertion: claim a kept non-rotation beats source
        assert results[0]["nbad"] > 0, "mutated: claimed a kept non-rotation beats source"
    return results


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    lib = compile_helper()
    if lib is None:
        print("NOTE: cc not available, using pure Python fallback (slower).")
    else:
        print("NOTE: using compiled C helper for exhaustive scan.")

    results = check_L12(lib, mutate=args.mutate)

    print("verify_506_spread_nearperiodic_hL36: OK")
    print("  certified near-constant-filtered read mode for primitive spread 3-defect")
    print("  families at L=12 (finite exhaustive + Hoeffding-union; 9 classes).")
    print("  (excluded 1 non-primitive spread class: gaps (4,4,4), period 4.)")


if __name__ == "__main__":
    main()
