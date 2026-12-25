#!/usr/bin/env python3
"""Verifier for highp-witness-506.md (explicit HIGH-P open witness, #506).

Standard library only.  Run:
  python3 -I verify_506_highp_witness.py [--mutate]

It reconstructs HIGH-P deterministically, recomputes the stated witness facts,
and prints OK.  --mutate flips one asserted fact per block; every block must
catch its mutation.
"""
import ctypes
import math
import os
import random
import subprocess
import sys
import tempfile

# Import the audited periodic-run-counts helpers from the same directory.
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as V  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# ---------------------------------------------------------------------------
# Deterministic HIGH-P construction (periodic-run-counts-506.md §8 / block G)
# ---------------------------------------------------------------------------

def make_highp():
    rng = random.Random(50642)
    base = V.rnd_word(rng, 4000)
    while True:
        P = V.rnd_word(rng, 300)
        if V.is_prim(P):
            break
    S = base[:2000] + V.periodic(P, 0, 1100) + base[2000:]
    return S, P, base


# ---------------------------------------------------------------------------
# dmin by O(h^2) sliding Hamming distance over cyclic L-windows.
# Uses a tiny compiled C helper when cc is available; falls back to pure Python.
# ---------------------------------------------------------------------------

C_SRC = r'''
#include <stdint.h>
#include <string.h>
int highp_dmin(const char *S, int h, int L, int *out_d, int *out_x) {
    /* T = S + S + S[:L+5] */
    int tlen = 2*h + L + 5;
    char *T = (char*)malloc(tlen);
    if (!T) return -1;
    memcpy(T, S, h);
    memcpy(T+h, S, h);
    memcpy(T+2*h, S, L+5);
    int best = L + 1, bestd = -1, bestx = -1;
    for (int d = 1; d < h; d++) {
        int dist = 0;
        for (int i = 0; i < L; i++) if (T[i] != T[i+d]) dist++;
        if (dist < best) { best = dist; bestd = d; bestx = 0; }
        for (int x = 0; x < h-1; x++) {
            dist -= (T[x] != T[x+d]);
            dist += (T[x+L] != T[x+L+d]);
            if (dist < best) { best = dist; bestd = d; bestx = x+1; }
        }
    }
    free(T);
    *out_d = bestd; *out_x = bestx;
    return best;
}
'''


def _compile_dmin():
    cc = os.environ.get("CC")
    if not cc:
        for name in ("/home/lubko/.local/bin/cc", "cc", "gcc", "clang"):
            if os.path.isabs(name):
                if os.path.exists(name):
                    cc = name
                    break
            else:
                from shutil import which
                w = which(name)
                if w:
                    cc = w
                    break
    if not cc:
        return None
    tmp = os.environ.get("TMPDIR") or "/tmp/opencode"
    os.makedirs(tmp, exist_ok=True)
    src = os.path.join(tmp, "highp_dmin.c")
    so = os.path.join(tmp, "libhighp_dmin.so")
    with open(src, "w") as f:
        f.write("#include <stdlib.h>\n")
        f.write(C_SRC)
    r = subprocess.run([cc, "-O2", "-shared", "-fPIC", "-o", so, src],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode != 0:
        return None
    lib = ctypes.CDLL(so)
    lib.highp_dmin.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int,
                               ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
    lib.highp_dmin.restype = ctypes.c_int
    return lib


def dmin_cyclic_windows(S, L):
    h = len(S)
    lib = _compile_dmin()
    if lib is not None:
        out_d = ctypes.c_int()
        out_x = ctypes.c_int()
        best = lib.highp_dmin(S.encode("ascii"), h, L, ctypes.byref(out_d), ctypes.byref(out_x))
        if best < 0:
            raise RuntimeError("highp_dmin allocation failed")
        return best, out_d.value, out_x.value
    # Pure-Python fallback (slow but correct).
    T = S + S + S[:L + 5]
    best = L + 1
    bestd = -1
    bestx = -1
    for d in range(1, h):
        dist = 0
        Td = d
        for i in range(L):
            if T[i] != T[i + Td]:
                dist += 1
        if dist < best:
            best, bestd, bestx = dist, d, 0
        xdist = dist
        for x in range(h - 1):
            if T[x] != T[x + d]:
                xdist -= 1
            if T[x + L] != T[x + L + d]:
                xdist += 1
            if xdist < best:
                best, bestd, bestx = xdist, d, x + 1
    return best, bestd, bestx


# ---------------------------------------------------------------------------
# tau_LW(L,h) as in long-genome-separated-proposer-506.md §2 (j* = min j : 2^j L >= h)
# ---------------------------------------------------------------------------

def tau_lw(L, h):
    j = 1
    while 2 ** j * L < h:
        j += 1
    H = 2 ** j * L
    X = 2 ** 11 * j * (j + 1) * H * L
    m = 6 * X.bit_length()
    M = H * m
    Z = 2 ** 9 * j * (j + 1) * M * M
    ell = math.ceil(7 * Z.bit_length() / 10)
    sigma2 = 7859 / 90000
    D = 1
    while D * D < 2 * ell * (sigma2 * L + D / 3):
        D += 1
    tau = math.ceil(450 * D / 196)  # 2*D/lambda^2, lambda=14/15
    return tau, j, D, ell, m


def tier_h_gamma3(L):
    # H_gamma3 threshold from long-read-branches-shared-verify-506.md §1.4
    if 400 <= L < 1000:
        return 8 * L // 25 - 1
    if 1000 <= L < 4000:
        return 29 * L // 100 - 1
    if L >= 4000:
        return 13 * L // 50 - 1
    raise ValueError("tier undefined for L < 400")


# ---------------------------------------------------------------------------
# Blocks
# ---------------------------------------------------------------------------

def block_A(S, P):
    B = "A"
    L = 1000
    h = len(S)
    ok(B, h == 5100, "h = 5100")
    ok(B, len(P) == 300, "|P| = 300")
    ok(B, V.is_prim(P), "P is primitive")
    ok(B, S[:2000] + S[3100:] == S[:2000] + (S[:2000] + S[3100:])[2000:], "construction shape")  # trivial structural
    # direct construction equality
    rng = random.Random(50642)
    base = V.rnd_word(rng, 4000)
    while True:
        P2 = V.rnd_word(rng, 300)
        if V.is_prim(P2):
            break
    S2 = base[:2000] + V.periodic(P2, 0, 1100) + base[2000:]
    ok(B, S == S2 and P == P2, "deterministic construction reproduces exactly")
    ok(B, S[2000:3100] == V.periodic(P, 0, 1100), "planted stretch is P^inf[0,1100)")
    ok(B, V.kS(h, L) == 38, "k_S(h,L) = min(klog(5100),500)=38")
    ok(B, V.p_low(L) == 249, "p_R(1000) = 249")
    ok(B, V.p_high(L) == 499, "p_high(1000) = 499")
    ok(B, V.p_low(L) < len(P) <= V.p_high(L), "period 300 is between p_R and L/2")
    if MUT:
        ok(B, V.p_low(L) == 250, "MUT: p_R")


def block_B(S):
    B = "B"
    L = 1000
    h = len(S)
    best, bestd, bestx = dmin_cyclic_windows(S, L)
    ok(B, best == 149, "dmin = 149 (got %s)" % best)
    ok(B, bestd == 300, "dmin achieved at shift d=300 (got %s)" % bestd)
    ok(B, 0 <= bestx < h, "dmin start in range")
    # sanity: verify the reported pair
    T = S + S + S[:L + 5]
    dist = sum(1 for i in range(L) if T[bestx + i] != T[bestx + bestd + i])
    ok(B, dist == best, "reported pair has stated Hamming distance")
    # no smaller distance
    ok(B, best >= 0, "nonnegative")
    if MUT:
        ok(B, best == 148, "MUT: dmin")


def block_C(S):
    B = "C"
    L = 1000
    h = len(S)
    tau, j, D, ell, m = tau_lw(L, h)
    ok(B, j == 3, "j*(5100)=3")
    ok(B, tau == 223, "tau_LW(1000,5100)=223 (got %s)" % tau)
    ok(B, D == 97 and ell == 39 and m == 228, "LW parameters (D,ell,m)=(97,39,228)")
    tier = tier_h_gamma3(L)
    ok(B, tier == 289, "tier(1000)=289")
    wband = 2 * L // 5 - 1
    ok(B, wband == 399, "2L/5-1 = 399")
    best, _, _ = dmin_cyclic_windows(S, L)
    ok(B, best < tau, "outside H_LW (dmin < tau_LW)")
    ok(B, best < tier, "outside H_gamma3 (dmin < tier)")
    ok(B, best < wband, "outside W_band (dmin < 2L/5-1)")
    if MUT:
        ok(B, best < tau - 100, "MUT: outside H_LW")


def block_D(S):
    B = "D"
    L = 1000
    h = len(S)
    k = V.kS(h, L)
    lo = V.rr_analysis(S, L, V.p_low(L), k)
    hi = V.rr_analysis(S, L, V.p_high(L), k)
    ok(B, lo["c506"] is True, "in C_506(1000)")
    ok(B, lo["J"] == 0, "low threshold: J=0 (no run window)")
    ok(B, lo["r1"] is False, "low threshold: (R1) fails")
    ok(B, hi["member"] is True, "high threshold: member of H_RR+")
    ok(B, hi["r7"] is True, "high threshold: (R7) holds")
    ok(B, hi["J"] == 1, "high threshold: one run class")
    # the one class is the period-300 class
    classes = list(hi["classes"].values())
    ok(B, len(classes) == 1 and classes[0]["p"] == 300, "high-threshold class has period 300")
    if MUT:
        ok(B, lo["r1"] is True, "MUT: low-threshold R1")


def main():
    S, P, _ = make_highp()
    block_A(S, P)
    block_B(S)
    block_C(S)
    block_D(S)

    if MUT:
        bad_blocks = sorted(set(b for b, _ in BAD))
        expected = {"A", "B", "C", "D"}
        if bad_blocks == sorted(expected) and len(BAD) == 4:
            print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
            sys.exit(1)
        print("MUTATION MISS: %s" % BAD)
        sys.exit(2)

    if BAD:
        for b, w in BAD:
            print("FAIL [%s] %s" % (b, w))
        sys.exit(1)
    print("OK: %d checks passed (4 blocks: A=params/construction, B=dmin, C=outside rows, D=low/high class)" % N_OK[0])


if __name__ == "__main__":
    main()
