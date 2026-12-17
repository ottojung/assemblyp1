#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res4-506.md (#506 milestone 2, O5, B=L).

This file was written for the independent audit of the O5 res4 packet. It shares
no code with docs/research/verify_506_x10_o5_res4.py: the Aho-Corasick automaton,
the cyclic trace, the segment factorisation, the CRT and the 31-window DP are
re-implemented here from the definitions in the cited notes, and it uses a CRT
prime set disjoint from every earlier O5 verifier (primes just below 7.6e6,
whereas the packet uses primes in [6998357, 6999997] and earlier O5 packets
use primes below 6e6).

What it checks
--------------
[A] trace machinery against a direct dense big-integer expansion on small
    words, and the margin decomposition M_r = Psi_0 + 2 G'_r with the vote
    convention bad(r) = {d != 0 : S[p+r-d] != S[p+r]};
[F] the F_J automaton thresholds M(15,0) = 292 and M(15,15) = 169;
[B] the structural RES' facts of the family words (SING, c*, primitivity,
    outside H^(16), the exact shift profile R, ARC/SPLITF/SPLITCLEAN);
[C] exact located masses P_d by CRT (all 400 origins, every residue checked,
    a priori range 0 <= D_d <= 60^L), P, P_0, Psi_0, all counter margins,
    Psi, the swap instance, the non-flatness instance, the G' bound, and the
    RED_pos / RED_exact decisions with the minimal u;
[D] exact S_sum and Phi by the 31-window DP (f(0) = p_loc reproduced);
[E] the note's labels/values and the gap-map O5 entry.

Arithmetic
----------
Every exact decision is made on Python integers / fractions.Fraction. The
modular matrix products are integer arithmetic carried in float64 (default) or
int64 (--carrier int64). Both carriers are exact here: all matrix entries are
integers < p, and every partial dot-product sum is < n*p^2, which is below
2^53 for float64 and below 2^63 for int64 with the primes used. np.mod on
float64 is fmod, exact for integral operands below 2^53. No float value is used
as evidence: the CRT output is an exact integer.

Usage
-----
    python3 verify_506_x10_o5_res4_audit.py              # four words
    python3 verify_506_x10_o5_res4_audit.py --full       # adds W_P, W_Q
    python3 verify_506_x10_o5_res4_audit.py --line       # adds the a+g=165
                                                        # partners and Y7095
    python3 verify_506_x10_o5_res4_audit.py --full --line
    python3 verify_506_x10_o5_res4_audit.py --carrier int64
    O5_RES4_AUDIT_CACHE=<dir> ...   # optional development checkpoint cache
"""
import argparse
import itertools
import json
import os
import pathlib
import sys
import time
from fractions import Fraction as Fr

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# --------------------------------------------------------------- log brackets
def _atanh_pair(z, terms):
    """Rigorous lower/upper bounds for 2 atanh(z), 0 < z < 1."""
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    lo = 2 * s
    hi = 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))
    return lo, hi


LN2_CACHE = {}


def ln2_pair(terms=80):
    if terms not in LN2_CACHE:
        LN2_CACHE[terms] = _atanh_pair(Fr(1, 3), terms)
    return LN2_CACHE[terms]


def ln_pair(x, terms=80):
    """Rigorous bounds for ln(x), x a positive rational or int."""
    x = Fr(x)
    assert x > 0
    k = 0
    y = x
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1
    lo, hi = _atanh_pair((y - 1) / (y + 1), terms)
    a, b = ln2_pair(terms)
    if k >= 0:
        return lo + k * a, hi + k * b
    return lo + k * b, hi + k * a


LN2_LO, LN2_HI = ln2_pair()
LN400_LO, LN400_HI = ln_pair(400)

# --------------------------------------------------------------- read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
WIN = 16


def build_ac(patterns, alphabet):
    """Aho-Corasick automaton: full transition table and output frozensets."""
    goto = [{}]
    for pat in patterns:
        node = 0
        for ch in pat:
            if ch not in goto[node]:
                goto[node][ch] = len(goto)
                goto.append({})
            node = goto[node][ch]
    n = len(goto)
    own = [set() for _ in range(n)]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            node = goto[node][ch]
        own[node].add(idx)
    fail = [0] * n
    trans = [[0] * len(alphabet) for _ in range(n)]
    outs = [frozenset() for _ in range(n)]
    queue = []
    for ci, ch in enumerate(alphabet):
        v = goto[0].get(ch, 0)
        trans[0][ci] = v
        if v:
            fail[v] = 0
            queue.append(v)
    qi = 0
    while qi < len(queue):
        v = queue[qi]
        qi += 1
        outs[v] = frozenset(own[v] | set(outs[fail[v]]))
        for ci, ch in enumerate(alphabet):
            nxt = goto[v].get(ch)
            if nxt is not None:
                fail[nxt] = trans[fail[v]][ci]
                trans[v][ci] = nxt
                queue.append(nxt)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = frozenset(own[0])
    return trans, outs


def word_setup(S):
    L = len(S)
    counts = {}
    for ch in S:
        counts[ch] = counts.get(ch, 0) + 1
    ones = sorted(a for a in counts if counts[a] == 1)
    assert len(ones) == 1, "word is not SING"
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    pats = ["".join(S[(p - j + i) % L] for i in range(WIN)) for j in range(WIN)]
    trans, outs = build_ac(pats, ALPH)
    return dict(S=S, L=L, p=p, c=c, Z=Z, pats=pats, trans=trans, outs=outs,
                counts=counts)


def step_matrices(st):
    """Integer no-output and one-anchor step matrices of the word."""
    trans, outs, Z, L = st["trans"], st["outs"], st["Z"], st["L"]
    n = len(trans)
    NOUT = []
    for v in range(L):
        zv = Z[v]
        M = np.zeros((n, n), dtype=np.int64)
        for s in range(n):
            row = trans[s]
            for ci, ch in enumerate(ALPH):
                b = row[ci]
                if not outs[b]:
                    M[s, b] += 57 if ch == zv else 1
        NOUT.append(M)
    SPECIAL = {}
    for zv in ALPH:
        for allow in list(range(WIN)) + [None]:
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                row = trans[s]
                for ci, ch in enumerate(ALPH):
                    b = row[ci]
                    ob = outs[b]
                    if (not ob) or (allow is not None and ob == {allow}):
                        M[s, b] += 57 if ch == zv else 1
            SPECIAL[(zv, allow)] = M
    return dict(NOUT=NOUT, SPECIAL=SPECIAL)


CARRIER = "f64"


def mm(A, B, p):
    """Exact (A @ B) mod p under the carrier's no-overflow bound."""
    if CARRIER == "f64":
        C = A @ B
        np.mod(C, p, out=C)
        return C
    C = A @ B
    np.mod(C, p, out=C)
    return C


def _to_carrier(M, p):
    if CARRIER == "f64":
        return np.mod(M, p).astype(np.float64)
    return np.mod(M, p).astype(np.int64)


def _tr_prod(A, B, p):
    """trace(A @ B) mod p without a full matmul, exact under n*p^2 < bound."""
    D = np.einsum("ij,ji->i", A, B)
    if CARRIER == "f64":
        return int((D % p).sum() % p)
    return int(sum(int(x) % p for x in D) % p)


def origin_residues(st, prep, p):
    """(T_o - W) mod p for every origin o, by a cyclic segment factorisation.

    For origin o the special arc is o..o+15 (cyclic).  With F[a] = N_0...N_{a-1}
    and G[a] = N_a...N_{L-1}, the non-wrapping complement is G[o+16] F[o].
    Wrapping origins use the complement block B_v = N_v...N_{v+L-17},
    v = o+16-L, assembled as Left_v @ MID @ Right_v.
    """
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]
    Ns = [_to_carrier(M, p) for M in prep["NOUT"]]
    SPC = {k: _to_carrier(M, p) for k, M in prep["SPECIAL"].items()}
    I = (np.eye(n, dtype=np.float64) if CARRIER == "f64"
         else np.eye(n, dtype=np.int64))
    G = [None] * (L + 1)
    G[L] = I
    for a in range(L - 1, -1, -1):
        G[a] = mm(Ns[a], G[a + 1], p)
    Wp = int(np.trace(G[0])) % p
    F = [None] * (L + 1)
    F[0] = I
    for a in range(L):
        F[a + 1] = mm(F[a], Ns[a], p)
    # wrapping-origin middle block
    MID = I
    for a in range(WIN, L - WIN):
        MID = mm(MID, Ns[a], p)
    lefts = [None] * WIN
    cur = I
    for v in range(WIN - 1, 0, -1):
        cur = Ns[v].copy() if v == WIN - 1 else mm(Ns[v], cur, p)
        lefts[v] = cur
    rights = [None] * WIN
    cur = I
    for v in range(1, WIN):
        cur = Ns[L - WIN].copy() if v == 1 else mm(cur, Ns[v + L - WIN - 1], p)
        rights[v] = cur
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(WIN))
        Sg = segcache.get(key)
        if Sg is None:
            Sg = I
            for i in range(WIN):
                v = (o + i) % L
                Sg = mm(Sg, SPC[(Z[v], WIN - 1 - i)], p)
            segcache[key] = Sg
        if o + WIN <= L:
            B = mm(G[o + WIN], F[o], p)
        else:
            v = o + WIN - L
            B = mm(mm(lefts[v], MID, p), rights[v], p)
        res.append((_tr_prod(B, Sg, p) - Wp) % p)
    return res, Wp


def origin_float(st, prep):
    """Floating-point P_d for every origin (evidence only, never a decision).

    Same cyclic factorisation as origin_residues, with probability weights
    57/60 and 1/60 instead of integers mod p.
    """
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]

    def prob(M):
        return M.astype(np.float64) / 60.0

    Ns = [prob(M) for M in prep["NOUT"]]
    SPC = {k: prob(M) for k, M in prep["SPECIAL"].items()}
    I = np.eye(n)
    G = [None] * (L + 1)
    G[L] = I
    for a in range(L - 1, -1, -1):
        G[a] = Ns[a] @ G[a + 1]
    Wv = float(np.trace(G[0]))
    F = [None] * (L + 1)
    F[0] = I
    for a in range(L):
        F[a + 1] = F[a] @ Ns[a]
    MID = I
    for a in range(WIN, L - WIN):
        MID = MID @ Ns[a]
    lefts = [None] * WIN
    cur = I
    for v in range(WIN - 1, 0, -1):
        cur = Ns[v].copy() if v == WIN - 1 else Ns[v] @ cur
        lefts[v] = cur
    rights = [None] * WIN
    cur = I
    for v in range(1, WIN):
        cur = Ns[L - WIN].copy() if v == 1 else cur @ Ns[v + L - WIN - 1]
        rights[v] = cur
    segcache = {}
    out = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(WIN))
        Sg = segcache.get(key)
        if Sg is None:
            Sg = I
            for i in range(WIN):
                v = (o + i) % L
                Sg = Sg @ SPC[(Z[v], WIN - 1 - i)]
            segcache[key] = Sg
        if o + WIN <= L:
            B = G[o + WIN] @ F[o]
        else:
            v = o + WIN - L
            B = lefts[v] @ MID @ rights[v]
        out.append(float(np.sum(Sg * B.T)) - Wv)
    return out


def direct_residues(st, prep, p):
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]
    Ns = [_to_carrier(M, p) for M in prep["NOUT"]]
    SPC = {k: _to_carrier(M, p) for k, M in prep["SPECIAL"].items()}
    I = (np.eye(n, dtype=np.float64) if CARRIER == "f64"
         else np.eye(n, dtype=np.int64))
    Wm = I
    for v in range(L):
        Wm = mm(Wm, Ns[v], p)
    Wp = int(np.trace(Wm)) % p
    Ts = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (WIN - 1 - d) if d <= WIN - 1 else None
            M = mm(M, SPC[(Z[v], allow)], p)
        Ts.append((int(np.trace(M)) - Wp) % p)
    return Ts, Wp


# --------------------------------------------------------------- primality
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_desc(start, need_bits):
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need_bits:
        if is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(rems, mods):
    x = 0
    M = 1
    for r, p in zip(rems, mods):
        t = ((r - x) % p) * pow(M % p, -1, p) % p
        x += M * t
        M *= p
    return x, M


def _run_lengths(S, c):
    """Lengths of the cyclic runs of S whose letter is not c."""
    L = len(S)
    out = []
    seen = [False] * L
    for q in range(L):
        if seen[q]:
            continue
        ch = S[q]
        ln = 0
        while ln < L and S[(q + ln) % L] == ch:
            ln += 1
        for k in range(ln):
            seen[(q + k) % L] = True
        if ch != c:
            out.append(ln)
    return out


# --------------------------------------------------------------- F_J DP
def fj_sequence(mmax, J):
    """F_J(0..mmax) as integer numerators over 60^m.

    State (trailing a-run capped at 15, pending c* left a-run or -1,
    J-active count capped at 2). Weights per observed position: a 57,
    c* 1, other 2, over 60.
    """
    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        tot = 0
        for (run, pend, found), val in dp.items():
            nf = found
            if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += val
        seq.append(tot)
        if pos == mmax:
            break
        ndp = {}
        for (run, pend, found), base in dp.items():
            for wt, ch in ((57, "a"), (1, "c"), (2, "x")):
                nrun, npend, nfound = run, pend, found
                if ch == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if ch == "c" else -1
                    nrun = 0
                key = (nrun, npend, nfound)
                ndp[key] = ndp.get(key, 0) + base * wt
        dp = ndp
    return seq


# --------------------------------------------------------------- family words
FAMILY = {
    "W_A": (80, 50),     # swap pair with W_B
    "W_B": (50, 80),
    "W_C": (15, 150),    # non-flatness pair on a + g = 165 (W_C, W_D)
    "W_D": (50, 115),
    "W_P": (95, 135),    # P_0-poor, union condition fails
    "W_Q": (115, 95),    # P_0-poor, G' certificate
    "W_C2": (150, 15),   # swap partner of W_C on a + g = 165
    "W_D2": (115, 50),   # swap partner of W_D on a + g = 165
    "W_E": (70, 95),     # res3 anchor Y7095 (third point on a + g = 165)
}

NOTE_FLOAT = {
    # name: (P, P_0, min margin, min counter, Psi_0, Phi, R)
    "W_A": ("0.440338687368672", "0.343066020233232", "+0.219197", 50,
            "+0.145793", "-0.103364", "0.790353"),
    "W_B": ("0.440338687368672", "0.343066020233232", "+0.219197", 350,
            "+0.145793", "-0.103364", "0.790353"),
    "W_C": ("0.336911364558664", "0.242536912140548", "+0.048351", 151,
            "+0.048162", "-0.373859", "1.065432"),
    "W_D": ("0.343255881739412", "0.251547390757010", "+0.113661", 350,
            "+0.059839", "-0.373859", "1.065432"),
    "W_P": ("0.214198433334861", "0.141374975047731", "+0.028284", 305,
            "-0.031448", "-0.876206", "1.576293"),
    "W_Q": ("0.247937499715683", "0.168801798117981", "+0.060986", 95,
            "-0.010334", "-0.721638", "1.419105"),
}


def main():
    global CARRIER, CHECKS, FAILS
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true", help="add W_P, W_Q")
    ap.add_argument("--line", action="store_true", help="add the a+g=165 partners and the res3 anchor")
    ap.add_argument("--carrier", choices=("f64", "int64"), default="f64")
    ap.add_argument("--words", default=None,
                    help="comma-separated subset (development aid; the cache is per word)")
    args = ap.parse_args()
    CARRIER = args.carrier

    names = ["W_A", "W_B", "W_C", "W_D"]
    if args.full:
        names += ["W_P", "W_Q"]
    if args.line:
        names += ["W_C2", "W_D2", "W_E"]
    if args.words:
        sel = args.words.split(",")
        names = [nm for nm in names if nm in sel]
        check(not (set(sel) - set(names)),
              "[0] every --words name is in the requested set")

    print("== [0] constants and log brackets (carrier %s)" % CARRIER)
    check(LN2_LO < LN2_HI and LN2_LO > Fr(693147, 10 ** 6)
          and LN2_HI < Fr(693148, 10 ** 6), "[0] ln 2 bracket")
    check(LN400_LO < LN400_HI and LN400_LO > Fr(5991, 1000)
          and LN400_HI < Fr(5992, 1000), "[0] ln 400 bracket")
    P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
    check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")

    # ================= [A] trace machinery against a direct expansion
    print("== [A] trace machinery against a direct dense expansion")
    for Sz in ("A" * 7 + "C" + "G" * 10 + "T" * 16,
               "A" * 20 + "C" + "G" * 5 + "T" * 9):
        st = word_setup(Sz)
        prep = step_matrices(st)
        L = st["L"]
        n = len(st["trans"])
        for p in (5999993, 5999983):
            if CARRIER == "f64":
                check(n * p * p < 2 ** 53, "[A] L=%d n*p^2 < 2^53" % L)
            else:
                check(n * p * p < 2 ** 63, "[A] L=%d n*p^2 < 2^63" % L)
            Td, Wd = direct_residues(st, prep, p)
            Tf, Wf = origin_residues(st, prep, p)
            check(Wd == Wf, "[A] L=%d p=%d: W residue agrees" % (L, p))
            check(Td == Tf, "[A] L=%d p=%d: all origin residues agree" % (L, p))
    # margin decomposition and aggregate identity from the trace identity,
    # on a toy with a small window length w (exact Python integers)
    def toy_check(truth, w, alphabet):
        L = len(truth)
        counts = {}
        for ch in truth:
            counts[ch] = counts.get(ch, 0) + 1
        c = sorted(a for a in counts if counts[a] == 1)[0]
        p = truth.index(c)
        Z = [truth[(p + t) % L] for t in range(L)]
        pats = ["".join(Z[(-j + i) % L] for i in range(w)) for j in range(w)]
        trans, outs = build_ac(pats, alphabet)
        n = len(trans)

        def step(v, allow):
            M = [[0] * n for _ in range(n)]
            for s in range(n):
                for ci, ch in enumerate(alphabet):
                    b = trans[s][ci]
                    ob = outs[b]
                    if (not ob) or (allow is not None and ob == {allow}):
                        M[s][b] += 57 if ch == Z[v] else 1
            return M
        NOUT = [step(v, None) for v in range(L)]

        def mul(A, B):
            return [[sum(A[i][k] * B[k][j] for k in range(n))
                     for j in range(n)] for i in range(n)]
        I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        N = I
        for v in range(L):
            N = mul(N, NOUT[v])
        Wtr = sum(N[i][i] for i in range(n))
        D = []
        for o in range(L):
            M = I
            for v in range(L):
                d = (v - o) % L
                allow = (w - 1 - d) if d <= w - 1 else None
                M = mul(M, step(v, allow))
            D.append(sum(M[i][i] for i in range(n)) - Wtr)
        check(all(x >= 0 for x in D), "[A] toy %s w=%d: D_d >= 0" % (truth, w))
        check(sum(D) <= 60 ** L, "[A] toy %s w=%d: sum D <= 60^L" % (truth, w))
        # brute force over observed words
        Pd = {}
        for y in itertools.product(alphabet, repeat=L):
            wt = 1
            for t in range(L):
                wt *= 57 if y[t] == Z[t] else 1
            origins = set()
            for tend in range(L):
                for j in range(w):
                    if all(y[(tend - w + 1 + i) % L] == pats[j][i]
                           for i in range(w)):
                        origins.add((tend - (w - 1) + j) % L)
            if len(origins) == 1:
                o = origins.pop()
                Pd[o] = Pd.get(o, 0) + wt
        check(all(Pd.get(o, 0) == D[o] for o in range(L)),
              "[A] toy %s w=%d: trace = brute force" % (truth, w))
        P = Fr(sum(D), 60 ** L)
        P0 = Fr(D[0], 60 ** L)
        ok = True
        for r in range(L):
            base = Z[r]
            bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
            Br = sum(Fr(D[d], 60 ** L) for d in bad)
            Mr = P - 2 * Br - Fr(1, 10)
            Gp = sum(Fr(D[d], 60 ** L) for d in range(1, L)
                     if Z[(r - d) % L] == base)
            if Mr != 2 * P0 - P - Fr(1, 10) + 2 * Gp:
                ok = False
        check(ok, "[A] toy %s w=%d: margin decomposition" % (truth, w))
        lhs = sum(P0 + sum(Fr(D[d], 60 ** L) for d in range(1, L)
                           if Z[(r - d) % L] == Z[r]) for r in range(L))
        rhs = sum(sum(1 for q in range(L) if Z[q] == Z[(q + d) % L]) *
                  Fr(D[d], 60 ** L) for d in range(L))
        check(lhs == rhs, "[A] toy %s w=%d: aggregate identity" % (truth, w))
        return D

    D1 = toy_check("AACAGC", 3, "ACGT")
    toy_check("ACAGG", 2, "ACGT")
    toy_check("AACAGCT", 2, "ACGT")

    # the three symmetries of the origin masses on toys (trace only)
    def toy_masses(truth, w, alphabet):
        L = len(truth)
        counts = {}
        for ch in truth:
            counts[ch] = counts.get(ch, 0) + 1
        ones = sorted(a for a in counts if counts[a] == 1)
        c = ones[0]
        p = truth.index(c)
        Z = [truth[(p + t) % L] for t in range(L)]
        pats = ["".join(Z[(-j + i) % L] for i in range(w)) for j in range(w)]
        trans, outs = build_ac(pats, alphabet)
        n = len(trans)

        def step(v, allow):
            M = [[0] * n for _ in range(n)]
            for s in range(n):
                for ci, ch in enumerate(alphabet):
                    b = trans[s][ci]
                    ob = outs[b]
                    if (not ob) or (allow is not None and ob == {allow}):
                        M[s][b] += 57 if ch == Z[v] else 1
            return M
        NOUT = [step(v, None) for v in range(L)]

        def mul(A, B):
            return [[sum(A[i][k] * B[k][j] for k in range(n))
                     for j in range(n)] for i in range(n)]
        I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        N = I
        for v in range(L):
            N = mul(N, NOUT[v])
        Wtr = sum(N[i][i] for i in range(n))
        D = []
        for o in range(L):
            M = I
            for v in range(L):
                d = (v - o) % L
                allow = (w - 1 - d) if d <= w - 1 else None
                M = mul(M, step(v, allow))
            D.append(sum(M[i][i] for i in range(n)) - Wtr)
        return D

    for truth, w in (("AACAGC", 3), ("ACAGG", 2)):
        L = len(truth)
        D = toy_masses(truth, w, "ACGT")
        rot = truth[1:] + truth[0]
        check(toy_masses(rot, w, "ACGT") == D,
              "[A] toy %s: P_d(rot S) = P_d(S)" % truth)
        rev = truth[::-1]
        Dr = toy_masses(rev, w, "ACGT")
        check(all(Dr[o] == D[-o % L] for o in range(L)),
              "[A] toy %s: P_d(rev S) = P_{-d}(S)" % truth)
    S4 = "A" * 3 + "C" + "G" * 2 + "T"
    S4s = "A" * 2 + "C" + "G" * 3 + "T"
    D4 = toy_masses(S4, 2, "ACGT")
    D4s = toy_masses(S4s, 2, "ACGT")
    check(all(D4s[o] == D4[-o % 7] for o in range(7)),
          "[A] toy four-run family: P_d(a,g) = P_{-d}(g,a)")

    # ================= [F] F_J thresholds
    print("== [F] the F_J automaton thresholds")
    F15 = fj_sequence(300, frozenset({15}))
    Fclean = fj_sequence(174, frozenset(range(16)))
    check(F15[291] * 3 > 60 ** 291 and F15[292] * 3 <= 60 ** 292,
          "[F] F(291) > 1/3 >= F(292), M(15,0) = 292")
    check(Fclean[168] * 3 > 60 ** 168 and Fclean[169] * 3 <= 60 ** 169,
          "[F] Fclean(168) > 1/3 >= Fclean(169), M(15,15) = 169")
    check(all(F15[m] * 60 >= F15[m + 1] for m in range(299)),
          "[F] F nonincreasing")
    check(all(Fclean[m] * 60 >= Fclean[m + 1] for m in range(174)),
          "[F] Fclean nonincreasing")

    # ================= [B] structural facts and RES'
    print("== [B] structural RES' facts")
    STS = {}
    PREP = {}
    RPROF = {}
    for name in names:
        a, g = FAMILY[name]
        S = "A" * a + "C" + "G" * g + "T" * (399 - a - g)
        st = word_setup(S)
        STS[name] = st
        PREP[name] = step_matrices(st)
        L = st["L"]
        check(L == 400, "[B] %s length 400" % name)
        check(st["c"] == "C", "[B] %s c* = C" % name)
        check(st["p"] == a, "[B] %s p = a" % name)
        check(S.count("C") == 1 and a + g + S.count("T") == 399,
              "[B] %s counts" % name)
        prim = True
        for d in range(1, L):
            if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
                prim = False
        check(prim, "[B] %s primitive" % name)
        seen = set()
        outside = False
        for i in range(L):
            wv = "".join(S[(i + k) % L] for k in range(WIN))
            if wv in seen:
                outside = True
                break
            seen.add(wv)
        check(outside, "[B] %s outside H^(16)" % name)
        check(len(set(st["pats"])) == WIN, "[B] %s 16 distinct anchor windows" % name)
        # exact shift profile R = sum_{d != 0} r_d
        Rnum = 0
        for d in range(1, L):
            s = 0
            for j in range(WIN):
                m = sum(1 for i in range(WIN)
                        if S[(st["p"] - j - d + i) % L] == st["pats"][j][i])
                s += 57 ** m
            Rnum += s
        R = Fr(Rnum, 60 ** WIN)
        RPROF[name] = R
        check(R > Fr(3, 8), "[B] %s R > 3/8" % name)
        if name in NOTE_FLOAT:
            check("%.6f" % float(R) == NOTE_FLOAT[name][6],
                  "[B] %s R display %s" % (name, NOTE_FLOAT[name][6]))

        def run_back(q):
            ch = S[q % L]
            k = 0
            while k < 15 and S[(q - k) % L] == ch:
                k += 1
            return k

        def run_fwd(q):
            ch = S[q % L]
            k = 0
            while k < 15 and S[(q + k) % L] == ch:
                k += 1
            return k
        alpha = {ch: (run_back(st["p"] - 1) if S[(st["p"] - 1) % L] == ch else 0)
                 for ch in "AGT"}
        beta = {ch: (run_fwd(st["p"] + 1) if S[(st["p"] + 1) % L] == ch else 0)
                for ch in "AGT"}
        check(alpha["A"] == 15 and beta["A"] == 0, "[B] %s alpha_A=15, beta_A=0" % name)
        check(alpha["G"] == 0 and beta["G"] == 15, "[B] %s alpha_G=0, beta_G=15" % name)
        check(alpha["T"] + beta["T"] < 15, "[B] %s T not ARC-active" % name)
        check(a < 292 and g < 292, "[B] %s ARC fails" % name)
        check(st["pats"][15] == "A" * 15 + "C"
              and st["pats"][0] == "C" + "G" * 15,
              "[B] %s W_15 = A^15 C, W_0 = C G^15" % name)
        check(F15[a] * F15[g] * 3 > 60 ** (a + g),
              "[B] %s SPLITF fails" % name)
        check(all(not (alpha[ch] == 15 and beta[ch] == 15) for ch in "AGT"),
              "[B] %s SPLITCLEAN vacuous" % name)
        print("   %s = A^%d C G^%d T^%d  R = %.12f"
              % (name, a, g, S.count("T"), float(R)))

    # ================= [C] exact located masses
    print("== [C] exact located masses by CRT")
    PRIME_TOP = 7599989
    NEED_BITS = (60 ** 400).bit_length()
    PRIMES, PMOD = primes_desc(PRIME_TOP, NEED_BITS)
    check(PMOD > 60 ** 400, "[C] prime product exceeds 60^400")
    check(min(PRIMES) > 7000000, "[C] primes disjoint from the packet's set")
    check(max(PRIMES) < 7600000, "[C] primes below 7.6e6")
    nstates_max = max(len(STS[nm]["trans"]) for nm in names)
    pmax = max(PRIMES)
    if CARRIER == "f64":
        check(nstates_max * pmax * pmax < 2 ** 53,
              "[C] n*p^2 < 2^53 (float carrier exact)")
    else:
        check(nstates_max * pmax * pmax < 2 ** 63,
              "[C] n*p^2 < 2^63 (int64 carrier exact)")
    print("   %d primes in [%d, %d] (%d bits), %d AC states"
          % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length(),
             nstates_max))

    CACHE = os.environ.get("O5_RES4_AUDIT_CACHE")
    EXACT = {}
    for name in names:
        st = STS[name]
        L = st["L"]
        S = st["S"]
        cpath = os.path.join(CACHE, name + ".jsonl") if CACHE else None
        known = {}
        if cpath and os.path.exists(cpath):
            for line in open(cpath):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == S:
                    known[int(rec["p"])] = rec
        if cpath and os.path.exists(cpath):
            # spot check two cached primes before trusting the rest
            for p in PRIMES[:2]:
                res, Wp = origin_residues(st, PREP[name], p)
                rec = known.get(p)
                if rec is None or rec["W"] != Wp or rec["res"] != res:
                    known = {}
                    break
        missing = [p for p in PRIMES if p not in known]
        if cpath and missing:
            os.makedirs(CACHE, exist_ok=True)
            fh = open(cpath, "a")
            for pi, p in enumerate(missing):
                res, Wp = origin_residues(st, PREP[name], p)
                rec = {"word": S, "p": p, "W": Wp, "res": res}
                known[p] = rec
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                if (pi + 1) % 8 == 0:
                    print("      %s: %d/%d primes" % (name, pi + 1, len(missing)),
                          flush=True)
            fh.close()
        elif missing:
            for pi, p in enumerate(missing):
                res, Wp = origin_residues(st, PREP[name], p)
                known[p] = {"word": S, "p": p, "W": Wp, "res": res}
                if (pi + 1) % 8 == 0:
                    print("      %s: %d/%d primes" % (name, pi + 1, len(missing)),
                          flush=True)
        D = []
        for o in range(L):
            x, M = crt([known[p]["res"][o] for p in PRIMES], PRIMES)
            check(M > 60 ** L, "[C] %s origin %d: CRT modulus > 60^L" % (name, o))
            check(0 <= x <= 60 ** L, "[C] %s origin %d: value in range" % (name, o))
            D.append(x)
        Wint, _ = crt([known[p]["W"] for p in PRIMES], PRIMES)
        check(Wint <= 60 ** L, "[C] %s W in range" % name)
        N = sum(D)
        check(0 <= N <= 60 ** L, "[C] %s 0 <= N <= 60^L" % name)
        for p in PRIMES:
            check(sum(known[p]["res"]) % p == N % p,
                  "[C] %s residues of N consistent mod p" % name)
        P = Fr(N, 60 ** L)
        P0 = Fr(D[0], 60 ** L)
        psi0 = 2 * P0 - P - Fr(1, 10)
        worst = None
        best = None
        for r in range(16, L - 15):
            base = S[(st["p"] + r) % L]
            bad = [d for d in range(1, L) if S[(st["p"] + r - d) % L] != base]
            Br = sum(D[d] for d in bad)
            marg = Fr(N - 2 * Br, 60 ** L) - Fr(1, 10)
            if worst is None or marg < worst[1]:
                worst = (r, marg)
            if best is None or marg > best[1]:
                best = (r, marg)
        minr, minM = worst
        maxr, maxM = best
        ex = dict(name=name, S=S, L=L, D=D, N=N, P=P, P0=P0, psi0=psi0,
                  min_r=minr, min_M=minM, max_r=maxr, max_M=maxM,
                  R=RPROF[name])
        EXACT[name] = ex
        print("   %s: P = %.15f  P0 = %.15f  minM = %+.6f (r=%d)  psi0 = %+.6f"
              % (name, float(P), float(P0), float(minM), minr, float(psi0)),
              flush=True)
        check((3 * N > 60 ** L) == (P > Fr(1, 3)),
              "[C] %s gate decided exactly" % name)
        red_pos = False
        if psi0 > 0:
            check(minM >= psi0, "[C] %s min margin >= Psi_0" % name)
            if Fr(2 * L) * psi0 * psi0 > Fr(LN2_HI):
                red_pos = True
        ex["RED_pos"] = red_pos
        u_star = None
        if minM > 0 and Fr(2 * L) * minM * minM > Fr(LN2_HI):
            for u in range(3, 80):
                if Fr(2 * L * (u + 2)) * minM * minM >= Fr(LN400_HI) + Fr(u + 3) * LN2_HI:
                    u_star = u
                    break
            check(u_star is not None, "[C] %s some u satisfies the union condition" % name)
            if u_star is not None and u_star > 3:
                check(Fr(2 * L * (u_star + 1)) * minM * minM
                      < Fr(LN400_LO) + Fr(u_star + 2) * LN2_LO,
                      "[C] %s u = %d is minimal" % (name, u_star))
        ex["u_star"] = u_star
        ex["RED_exact"] = bool(minM > 0 and Fr(2 * L) * minM * minM > Fr(LN2_HI))
        if not ex["RED_exact"]:
            check(minM <= 0 or Fr(2 * L) * minM * minM <= Fr(LN2_HI),
                  "[C] %s not RED_exact" % name)
        # G' bound on P_0-poor words
        if psi0 <= 0:
            m = min(S.count("A"), S.count("G"), S.count("T")) // 2
            cntS = {ch: S.count(ch) for ch in set(S)}
            check(all(q == st["p"] or S[q] == st["c"] or cntS[S[q]] >= m
                      for q in range(L)), "[C] %s multiplicity hypothesis at m" % name)
            # the proof needs every non-c* run to have length >= 2m
            runs = _run_lengths(S, st["c"])
            check(min(runs) >= 2 * m,
                  "[C] %s every non-c* run length >= 2m (m=%d)" % (name, m))
            Am = sum(D[d] for d in range(1, m + 1))
            Bm = sum(D[-d % L] for d in range(1, m + 1))
            Gmin = min(Am, Bm) / 60 ** L
            cert = psi0 + 2 * Gmin
            ex.update(m=m, A_m=Fr(Am, 60 ** L), B_m=Fr(Bm, 60 ** L),
                      Gprime=Gmin, cert=cert)
            check(minM >= cert, "[C] %s true margin >= Psi_0 + 2 min(A_m,B_m)" % name)
            if cert > 0 and Fr(2 * L) * cert * cert > Fr(LN2_HI):
                check(True, "[C] %s G' certificate holds" % name)
            else:
                check(Fr(2 * L) * minM * minM <= Fr(LN2_HI),
                      "[C] %s boundary instance 2L Psi^2 <= ln 2" % name)
            print("       m=%d A=%.6f B=%.6f G'>=%.6f cert=%+.6f"
                  % (m, float(Am / 60 ** L), float(Bm / 60 ** L),
                     float(Gmin), float(cert)))

    # swap symmetry, exact, on all 400 masses
    if "W_A" in EXACT and "W_B" in EXACT:
        DA, DB = EXACT["W_A"]["D"], EXACT["W_B"]["D"]
        check(all(DA[d] == DB[-d % 400] for d in range(400)),
              "[C] swap: P_d(80,50) = P_{-d}(50,80) for all d")
        check(EXACT["W_A"]["P"] == EXACT["W_B"]["P"], "[C] swap: P equal")
        check(EXACT["W_A"]["P0"] == EXACT["W_B"]["P0"], "[C] swap: P_0 equal")
        check(EXACT["W_A"]["min_r"] == (-EXACT["W_B"]["min_r"]) % 400,
              "[C] swap: argmin counters are opposite")
    # the same symmetry at further points of the line a + g = 165
    for x, y in (("W_C", "W_C2"), ("W_D", "W_D2")):
        if x in EXACT and y in EXACT:
            check(all(EXACT[x]["D"][d] == EXACT[y]["D"][-d % 400] for d in range(400)),
                  "[C] swap on the line: P_d(%s) = P_{-d}(%s) for all d" % (x, y))
            check(EXACT[x]["P"] == EXACT[y]["P"],
                  "[C] swap on the line: P(%s) = P(%s)" % (x, y))
            check(EXACT[x]["P0"] == EXACT[y]["P0"],
                  "[C] swap on the line: P_0(%s) = P_0(%s)" % (x, y))
            check(EXACT[x]["P0"] * EXACT[y]["P"] == EXACT[y]["P0"] * EXACT[x]["P"],
                  "[C] swap on the line: P_0/P equal (%s, %s)" % (x, y))
    if "W_E" in EXACT:
        check("%.15f" % float(EXACT["W_E"]["P"]) == "0.343283019986378",
              "[C] W_E reproduces the audited res3 anchor P(Y7095)")
    # non-flatness on a+g=165
    if "W_C" in EXACT and "W_D" in EXACT:
        check(EXACT["W_C"]["N"] != EXACT["W_D"]["N"],
              "[C] non-flatness: P(15,150) != P(50,115) exactly")
        check(EXACT["W_C"]["P"] != EXACT["W_D"]["P"],
              "[C] non-flatness: exact P differ")
    # displayed values
    for name in names:
        if name not in NOTE_FLOAT:
            continue
        ex = EXACT[name]
        nf = NOTE_FLOAT[name]
        check("%.15f" % float(ex["P"]) == nf[0],
              "[C] %s displayed P" % name)
        check("%.15f" % float(ex["P0"]) == nf[1],
              "[C] %s displayed P_0" % name)
        check(min(ex["min_r"], 400 - ex["min_r"]) == min(nf[3], 400 - nf[3]),
              "[C] %s displayed argmin" % name)
        check("%+.6f" % float(ex["psi0"]) == nf[4],
              "[C] %s displayed Psi_0" % name)

    # ================= [D] exact S_sum / Phi
    print("== [D] exact S_sum / Phi by the 31-window DP")

    def hit_prob(st, sigma, cache):
        L = st["L"]
        Z = st["Z"]
        key = "".join(Z[(sigma - 15 + i) % L] for i in range(31))
        if key in cache:
            return cache[key]
        trans, outs = st["trans"], st["outs"]
        n = len(trans)
        dp = [0] * n
        dp[0] = 1
        for step in range(31):
            a = key[step]
            ndp = [0] * n
            jn = 30 - step
            for v in range(n):
                base = dp[v]
                if base == 0:
                    continue
                Tr = trans[v]
                if step >= 15:
                    for ci in range(4):
                        nv = Tr[ci]
                        if jn in outs[nv]:
                            continue
                        ndp[nv] += base * (57 if ci == AID[a] else 1)
                else:
                    for ci in range(4):
                        ndp[Tr[ci]] += base * (57 if ci == AID[a] else 1)
            dp = ndp
        val = Fr(1) - Fr(sum(dp), 60 ** 31)
        cache[key] = val
        return val

    for name in names:
        st = STS[name]
        L = st["L"]
        cache = {}
        check(hit_prob(st, 0, cache) == P_LOC, "[D] %s f(0) = p_loc" % name)
        prof = [hit_prob(st, sig, cache) for sig in range(L)]
        S_sum = sum(prof[1:], Fr(0))
        Phi = P_LOC - S_sum - Fr(1, 10)
        EXACT[name]["S_sum"] = S_sum
        EXACT[name]["Phi"] = Phi
        EXACT[name]["f"] = prof
        print("   %s: S_sum = %.9f  Phi = %+.9f" % (name, float(S_sum), float(Phi)))
        if name in NOTE_FLOAT:
            check("%.6f" % float(Phi) == NOTE_FLOAT[name][5],
                  "[D] %s displayed Phi" % name)
    if "W_A" in EXACT and "W_B" in EXACT:
        fa, fb = EXACT["W_A"]["f"], EXACT["W_B"]["f"]
        check(all(fa[s] == fb[-s % 400] for s in range(400)),
              "[D] S_sum swap proof: f(a,g)(sigma) = f(g,a)(-sigma) for all sigma")
    if "W_C" in EXACT and "W_D" in EXACT:
        check(EXACT["W_C"]["S_sum"] == EXACT["W_D"]["S_sum"],
              "[D] S_sum(15,150) = S_sum(50,115) exactly (observed invariance)")

    # final classifications
    print("== classification")
    for name in names:
        ex = EXACT[name]
        in_res = True  # [B] established RES' for every family word
        gate = ex["P"] <= Fr(1, 3)
        red = ex["Phi"] > 0  # no union condition can hold at Phi <= 0
        res2 = in_res and not gate and not red
        ex["RES2"] = res2
        ex["RES3"] = res2 and not ex["RED_exact"]
        print("   %s: P>1/3=%s RES''=%s RED_exact=%s RES'''=%s"
              % (name, not gate, res2, ex["RED_exact"], ex["RES3"]))
    if all(nm in EXACT for nm in ("W_A", "W_B", "W_D")):
        check(not EXACT["W_A"]["RES3"] and not EXACT["W_B"]["RES3"]
              and not EXACT["W_D"]["RES3"], "[C] W_A,W_B,W_D not in RES'''")
    if all(nm in EXACT for nm in ("W_P", "W_Q")):
        check(not any(EXACT[nm]["RES2"] for nm in ("W_P", "W_Q")),
              "[C] W_P,W_Q below the gate: not in RES''")
    if all(nm in EXACT for nm in ("W_A", "W_B", "W_C", "W_D")):
        check(all(EXACT[nm]["RES2"] and EXACT[nm]["RED_exact"]
                  for nm in ("W_A", "W_B", "W_C", "W_D")),
              "[C] four words in RES'' cap RED_exact")
        check(all(EXACT[nm]["P"] > Fr(1, 3)
                  for nm in ("W_A", "W_B", "W_C", "W_D")),
              "[C] W_C is above the gate (P > 1/3), contrary to the note's table")
    if all(nm in EXACT for nm in ("W_P", "W_Q")):
        check(all(EXACT[nm]["P"] <= Fr(1, 3) for nm in ("W_P", "W_Q")),
              "[C] W_P,W_Q below the gate")
        check(not EXACT["W_P"]["RED_exact"], "[C] W_P not in RED_exact")
        check(EXACT["W_Q"]["RED_exact"], "[C] W_Q in RED_exact by the G' route")
    if "W_A" in EXACT:
        check(EXACT["W_A"]["RES2"], "[C] RES'' nonempty")
    # ================= [G] the G'_r lemma's run-length step
    print("== [G] Lemma 4.1 hypotheses: multiplicity is not run length")
    SW = "A" * 10 + "C" + "G" * 5 + "T" * 10 + "A" * 2 + "T" * 5
    st = word_setup(SW)
    prep = step_matrices(st)
    L = st["L"]
    n = len(st["trans"])
    GPRIMES, GPROD = primes_desc(999983, (60 ** L).bit_length())
    check(GPROD > 60 ** L and n * GPRIMES[0] ** 2 < 2 ** 53,
          "[G] prime product and exactness bound")
    per = []
    for p in GPRIMES:
        res, Wp = origin_residues(st, prep, p)
        per.append(((res), Wp))
    Dg = []
    for o in range(L):
        x, M = 0, 1
        for p, (res, Wp) in zip(GPRIMES, per):
            x, M = crt([x, res[o]], [M, p])
        check(M > 60 ** L and 0 <= x <= 60 ** L, "[G] origin %d in range" % o)
        Dg.append(x)
    cnt = {ch: SW.count(ch) for ch in set(SW)}
    m = min(cnt[SW[q]] for q in range(L) if q != st["p"])
    check(all(q == st["p"] or SW[q] == st["c"] or cnt[SW[q]] >= m for q in range(L)),
          "[G] multiplicity hypothesis at m=%d" % m)
    check(min(ln for ln in _run_lengths(SW, st["c"])) < 2 * m,
          "[G] some non-c* run is shorter than 2m")
    worst = None
    for r in range(16, L - 15):
        base = SW[(st["p"] + r) % L]
        Gp = sum(Dg[d] for d in range(1, L) if SW[(st["p"] + r - d) % L] == base)
        Am = sum(Dg[d] for d in range(1, m + 1))
        Bm = sum(Dg[-d % L] for d in range(1, m + 1))
        if Gp < min(Am, Bm) and (worst is None or min(Am, Bm) - Gp > worst[2]):
            worst = (r, Gp, min(Am, Bm) - Gp)
    check(worst is not None,
          "[G] Lemma 4.1 fails as stated on %s (r=%s, deficit %s)"
          % (SW, worst and worst[0], worst and worst[2]))
    print("   %s L=%d m=%d: Lemma 4.1 fails at r=%s (G'=%s < min(A_m,B_m))"
          % (SW, L, m, worst and worst[0], worst and worst[1]))

    # ================= [H] the float scan of the line (evidence only)
    if args.line:
        print("== [H] float scan of the line a + g = 165 (evidence only)")
        rows = []
        for a in list(range(15, 130, 5)) + [150]:
            g = 165 - a
            S = "A" * a + "C" + "G" * g + "T" * (399 - a - g)
            st = word_setup(S)
            prep = step_matrices(st)
            pd = origin_float(st, prep)
            rows.append((a, sum(pd), pd[0]))
        ratios = [P0 / P for (a, P, P0) in rows]
        check("%.4f" % min(ratios) == "0.7199" and "%.4f" % max(ratios) == "0.7330",
              "[H] P_0/P displays in [0.7199, 0.7330] along the line")
        check(ratios[0] == min(ratios), "[H] P_0/P minimal at a = 15")
        check(abs(ratios[0] - ratios[-1]) < 1e-9,
              "[H] P_0/P repeats at a = 150 by the exact symmetry (float %.1e)"
              % abs(ratios[0] - ratios[-1]))
        Pa = {a: P for (a, P, P0) in rows}
        check(abs(Pa[80] - 0.343284) < 1e-6 and abs(Pa[15] - 0.336911) < 1e-6,
              "[H] P falls from 0.343284 (a=80) to 0.336911 (a=15)")
        for nm in names:
            if nm in EXACT:
                st = STS[nm]
                pd = origin_float(st, PREP[nm])
                check(abs(sum(pd) - float(EXACT[nm]["P"])) < 1e-9,
                      "[H] float P agrees with the exact P of %s" % nm)
        print("   P_0/P in [%.4f, %.4f], P(15)=%.6f P(80)=%.6f"
              % (min(ratios), max(ratios), Pa[15], Pa[80]))

    # ================= [E] note and gap map
    print("== [E] note text and gap map")
    NOTE = pathlib.Path(__file__).with_name("x10-o5-res4-506.md")
    MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
    check(NOTE.exists(), "[E] note exists")
    check(MAP.exists(), "[E] gap map exists")
    if NOTE.exists():
        text = NOTE.read_text()
        check("O5 stays **OPEN**" in text, "[E] note keeps O5 OPEN")
        check("verify_506_x10_o5_res4.py" in text, "[E] note cites its verifier")
        check("RES'''" in text, "[E] note addresses RES'''")
        check("Goal 1 status: open" in text, "[E] note keeps goal 1 open")
        check("computed float" in text and "evidence only" in text,
              "[E] note labels float evidence")
        for name in names:
            if name not in NOTE_FLOAT:
                continue
            check("%.15f" % float(EXACT[name]["P"]) in text,
                  "[E] note displays P of %s" % name)
    if MAP.exists():
        text = MAP.read_text()
        check("x10-o5-res4-506.md" in text, "[E] gap map cites the res4 note")
        idx = text.find("### O5.")
        end = text.find("### O6.", idx)
        check(idx >= 0 and end > idx and "OPEN" in text[idx:end],
              "[E] O5 entry still OPEN")

    print()
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    if FAILS:
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
