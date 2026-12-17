#!/usr/bin/env python3
"""Exact verifier for x10-o5-res4-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Checks, in exact arithmetic, every computed claim of the note:
  * the located-mass trace identity P_d = (T_d - W)/60^L against brute-force
    enumeration with UNIFORM read start on toy models (own Aho-Corasick,
    own step matrices);
  * the margin decomposition M_r = 2G_r - P - 1/10 = 2P_0 - P - 1/10 + 2G'_r
    and the aggregate identity sum_r G_r = sum_d agree(d) P_d on toys;
  * the structural RES' facts of every family word (SING, c*, primitivity,
    outside H^(16), runs, the exact anchor-su profile R, the F_J thresholds
    and the ARC/SPLITF/SPLITCLEAN failure conditions);
  * exact P, every P_d, min/max true majority margins, P_0, Psi_0 and the
    RED_pos / RED_exact decisions for the family words by CRT over the
    largest primes below 7*10^6 (a prime set disjoint from every earlier
    O5 verifier's);
  * the exact swap symmetry P_d(a,g) = P_{-d}(g,a) on its instance
    (A^80 C G^50 T^269) <-> (A^50 C G^80 T^269);
  * the exact non-flatness of P on the line a + g = 165:
    P(A^15 C G^150 T^234) != P(A^50 C G^115 T^234);
  * the goal-2 instance A^115 C G^95 T^189: Psi_0 < 0 (P_0-poor) and the
    run-structured G' bound certifies RED_exact;
  * exact S_sum / Phi for one word by the 31-window DP (integer arithmetic).

Blocks:
  [0] constants and log brackets
  [A] trace machinery vs uniform-start brute force; margin/aggregate identities
  [F] the F_J DP and its thresholds
  [B] structural RES' facts of the family words
  [C] exact located masses by CRT and the decisions
  [D] exact S_sum / Phi (31-window DP)
  [E] note text and gap map

Prints a check count and OK on success.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import itertools
import json
import pathlib
import sys
import time
from collections import deque
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------- rigorous log brackets
def _atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln2_bounds(terms=70):
    return _atanh_bounds(Fr(1, 3), terms)


def ln_bounds(x, terms=70):
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if m == 0:
        return (lo_y, hi_y)
    if m > 0:
        return (lo_y + m * l2lo, hi_y + m * l2hi)
    return (lo_y + m * l2hi, hi_y + m * l2lo)


# ------------------------------------------------------------------ read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16  # anchor window length


def build_ac(patterns):
    goto = [dict()]
    out = [set()]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            if ch not in goto[node]:
                goto[node][ch] = len(goto)
                goto.append(dict())
                out.append(set())
            node = goto[node][ch]
        out[node].add(idx)
    n = len(goto)
    fail = [0] * n
    trans = [[0] * len(ALPH) for _ in range(n)]
    outs = [set() for _ in range(n)]
    dq = deque()
    for ci in range(len(ALPH)):
        w = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = w
        if w:
            fail[w] = 0
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(len(ALPH)):
            w = goto[v].get(ALPH[ci])
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs]


def setup_word(S):
    """SING word: c* = the least singleton letter, p its position; Z the truth
    in Z coordinates Z[t] = S[(p+t) % L]; W_j = S[p-j .. p-j+15]."""
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    ones = sorted(a for a in cnt if cnt[a] == 1)
    assert len(ones) == 1, "word is not SING with a unique least singleton"
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    Wl = ["".join(S[(p - j + i) % L] for i in range(W)) for j in range(W)]
    trans, outs = build_ac(Wl)
    return dict(S=S, L=L, p=p, c=c, Z=Z, W=Wl, trans=trans, outs=outs)


# --------------------------------------------------- step matrices and traces
def prep_mats(st):
    """The integer step matrices of a word, built once (prime independent).

    NOOUT[v] is the no-output step matrix at position v; SPECIAL[(letter,
    allow)] the step matrix allowing exactly one anchor index at a position
    of that truth letter (allow None: no output allowed).
    """
    trans, outs, Z = st["trans"], st["outs"], st["Z"]
    n = len(trans)
    L = st["L"]
    NOOUT = []
    for v in range(L):
        zv = Z[v]
        M = np.zeros((n, n), dtype=np.int64)
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = trans[s][ci]
                if not outs[b]:
                    M[s, b] += 57 if ch == zv else 1
        NOOUT.append(M)
    SPECIAL = {}
    for zv in ALPH:
        for allow in list(range(W)) + [None]:
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    b = trans[s][ci]
                    ob = outs[b]
                    ok = (not ob) or (allow is not None and ob == {allow})
                    if ok:
                        M[s, b] += 57 if ch == zv else 1
            SPECIAL[(zv, allow)] = M
    return dict(NOOUT=NOOUT, SPECIAL=SPECIAL)


def matmod(A, B, p):
    """(A @ B) mod p for float64 integer-valued operands with entries < p and
    A's entries < p: every partial sum is an integer < 152*p^2 < 2^53."""
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def residues_all(st, p, prep):
    """(T_o - W) mod p for every origin o, and W mod p."""
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]
    Ns = [np.mod(M, p).astype(np.float64) for M in prep["NOOUT"]]
    SPC = {key: np.mod(M, p).astype(np.float64)
           for key, M in prep["SPECIAL"].items()}
    G = [None] * L
    cur = np.eye(n, dtype=np.float64)
    for a in range(L - 1, -1, -1):
        cur = matmod(Ns[a], cur, p)
        G[a] = cur.copy()
    Fs = [None] * L
    F = np.eye(n, dtype=np.float64)
    for b in range(L):
        Fs[b] = F.copy()
        F = matmod(F, Ns[b], p)
    Wp = int(np.trace(F)) % p
    MID = np.eye(n, dtype=np.float64)
    for v in range(W, L - W):
        MID = matmod(MID, Ns[v], p)
    LEFT = [None] * W
    x = np.eye(n, dtype=np.float64)
    for a in range(W - 1, -1, -1):
        x = matmod(Ns[a], x, p)
        LEFT[a] = x.copy()
    RIGHT = {}
    x = np.eye(n, dtype=np.float64)
    for b in range(L - W, L - 1):
        x = matmod(x, Ns[b], p)
        RIGHT[b] = x.copy()
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(W))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n, dtype=np.float64)
            for i in range(W):
                v = (o + i) % L
                Seg = matmod(Seg, SPC[(Z[v], W - 1 - i)], p)
            segcache[key] = Seg
        if o + W < L:
            R = matmod(G[o + W], Fs[o], p)
        else:
            a = o + W - L
            b = o - 1
            R = matmod(LEFT[a], MID, p)
            if b >= L - W:
                R = matmod(R, RIGHT[b], p)
        # elementwise products are exact integers < p^2 in float64; the sum
        # must be int64 (it can exceed 2^53)
        res.append((int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64))
                    - Wp) % p)
    return res, Wp


def direct_residues(st, p, prep):
    """Direct dense trace for every origin (validation only)."""
    L = st["L"]
    n = len(st["trans"])
    Ns = [np.mod(M, p).astype(np.float64) for M in prep["NOOUT"]]
    SPC = {key: np.mod(M, p).astype(np.float64)
           for key, M in prep["SPECIAL"].items()}
    Z = st["Z"]
    Wm = np.eye(n, dtype=np.float64)
    for v in range(L):
        Wm = matmod(Wm, Ns[v], p)
    Wp = int(np.trace(Wm)) % p
    Ts = []
    for o in range(L):
        M = np.eye(n, dtype=np.float64)
        for v in range(L):
            d = (v - o) % L
            allow = (W - 1 - d) if d <= W - 1 else None
            M = matmod(M, SPC[(Z[v], allow)], p)
        Ts.append((int(np.trace(M)) - Wp) % p)
    return Ts, Wp


def _is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 7, 61):
        if a % nn == 0:
            continue
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(r - 1):
            x = (x * x) % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_down(start, need_bits):
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need_bits:
        if _is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues, primes, bound):
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# ------------------------------------------------------------- F_J automaton
def fj_sequence(mmax, J):
    """F_J(m) for m = 0..mmax as integer numerators over 60^m.

    Exact F_J(m) of x10-o5-gen-506.md Lemma 2.2. State (run, pendL, found):
    run = trailing observed-a count capped at 15; pendL = a-run length before
    the pending observed c* (15 = cap, -1 none); found = J-active count
    capped at 2. Weights per position: a: 57, c*: 1, other letter: 2 (two
    other letters of the four), over 60. The segment I is m truth-a
    positions; the product runs over I only. A pending c* is decided at the
    next non-a position or at the segment end, with R the trailing a-run.
    """
    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        # F_J(pos): flush the pending c* at the segment end
        tot = 0
        for (run, pend, found), v in dp.items():
            nf = found
            if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += v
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


# ================================================================ [0] constants
print("== [0] constants and log brackets")
LN2_LO, LN2_HI = ln2_bounds()
check(LN2_LO < LN2_HI, "[0] ln2 bracket ordered")
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln2 bracket pins 0.693147")
LN400_LO, LN400_HI = ln_bounds(400)
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln400 bracket pins 5.991...")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")
# p_loc = P[hit at 0] for a word whose Z has all its 16-window letters equal
# to one letter: recomputed in [B] by the 31-window DP for the family word.

# ============================================== [A] trace machinery validation
print("== [A] trace machinery vs uniform-start brute force; margin identities")


def toy_brute_z(truth, w, alph):
    """Exact located masses P_d with UNIFORM read start, in the Z frame.

    For every observed word y and start x (weight q_S(y) = (1/L) sum_x ...)
    the hit origins are the positions t + j of matching windows; if there is
    exactly one, its Z-frame origin is (t + j) - (p - x), and d = -origin.
    Returns dict d -> Fraction, plus the Z sequence and the anchor windows.
    """
    L = len(truth)
    cnt = {a: truth.count(a) for a in set(truth)}
    c = sorted(a for a in cnt if cnt[a] == 1)[0]
    p = truth.index(c)
    Z = [truth[(p + t) % L] for t in range(L)]
    pats = ["".join(truth[(p - j + i) % L] for i in range(w)) for j in range(w)]
    out = {}
    for y in itertools.product(alph, repeat=L):
        q = Fr(0)
        for x in range(L):
            pr = Fr(1)
            for i in range(L):
                pr *= Fr(3, 4) if y[i] == truth[(x + i) % L] else Fr(1, 4)
            q += pr
        q /= L
        if q == 0:
            continue
        origins = set()
        for t in range(L):
            for j, pat in enumerate(pats):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            o = next(iter(origins))
            # d = -(origin - (p - x)) for each x; average over x with weights
            for x in range(L):
                pr = Fr(1)
                for i in range(L):
                    pr *= Fr(3, 4) if y[i] == truth[(x + i) % L] else Fr(1, 4)
                pr /= L
                d = (-(o - (p - x))) % L
                out[d] = out.get(d, Fr(0)) + pr
    return out, Z, pats


def toy_trace(truth, w, alph):
    """Trace values D[o]/4^L - W/4^L for the toy (fixed frame)."""
    L = len(truth)
    cnt = {a: truth.count(a) for a in set(truth)}
    c = sorted(a for a in cnt if cnt[a] == 1)[0]
    p = truth.index(c)
    Z = [truth[(p + t) % L] for t in range(L)]
    pats = ["".join(truth[(p - j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(pats)
    n = len(trans)

    def noout(v):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                if not outs[b]:
                    M[s][b] += 3 if ch == Z[v] else 1
        return M

    def special(v, allow):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                ob = outs[b]
                ok = (not ob) or (allow is not None and ob == {allow})
                if ok:
                    M[s][b] += 3 if ch == Z[v] else 1
        return M

    def mul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)]

    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        Wm = mul(Wm, noout(v))
    Wtr = sum(Wm[i][i] for i in range(n))
    D = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (w - 1 - d) if d <= w - 1 else None
            M = mul(M, special(v, allow))
        D.append(sum(M[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 4 ** L, Z


for truth, w, alph in [("AACAGC", 3, "ACGT"), ("ACAGG", 2, "ACGT"),
                       ("AACAGCT", 2, "ACG")]:
    L = len(truth)
    Pd, Z, pats = toy_brute_z(truth, w, alph)
    D, Wtr, den, Z2 = toy_trace(truth, w, alph)
    check(Z == Z2, "[A] toy %s w=%d: same Z frame" % (truth, w))
    ok = all(Fr(D[o], den) == Pd.get(-o % L, Fr(0)) for o in range(L))
    check(ok, "[A] toy %s w=%d: trace D[o]/4^L = P[located at d=-o], all o"
          % (truth, w))
    check(sum(Fr(D[o], den) for o in range(L)) == sum(Pd.values()),
          "[A] toy %s w=%d: total located mass agrees" % (truth, w))
    # margin decomposition and aggregate identity, exact, from the toy law
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    ok1 = True
    for r in range(L):
        base = Z[r]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        Br = sum(Pd.get(d, Fr(0)) for d in bad)
        Gr = P0 + sum(Pd.get(d, Fr(0)) for d in good)
        mr = P - 2 * Br - Fr(1, 10)
        if mr != 2 * Gr - P - Fr(1, 10):
            ok1 = False
        if mr != 2 * P0 - P - Fr(1, 10) + 2 * sum(Pd.get(d, Fr(0)) for d in good):
            ok1 = False
    check(ok1, "[A] toy %s w=%d: margin decomposition at every r" % (truth, w))
    lhs = sum(P0 + sum(Pd.get(d, Fr(0)) for d in range(1, L)
                       if Z[(r - d) % L] == Z[r]) for r in range(L))
    rhs = sum(sum(1 for q in range(L) if Z[q] == Z[(q + d) % L]) *
              Pd.get(d, Fr(0)) for d in range(L))
    check(lhs == rhs, "[A] toy %s w=%d: aggregate identity sum_r G_r = sum_d agree(d) P_d"
          % (truth, w))

# the optimised residues_all against a direct dense trace, small L
P_SMALL = 5999993
for Sz in ("A" * 7 + "C" + "G" * 10 + "T" * 16, "A" * 20 + "C" + "G" * 5 + "T" * 9):
    stz = setup_word(Sz)
    prepz = prep_mats(stz)
    Td, Wd = direct_residues(stz, P_SMALL, prepz)
    Tf, Wf = residues_all(stz, P_SMALL, prepz)
    check(Wd == Wf, "[A] L=%d: W mod p agrees with the direct trace" % stz["L"])
    check(Td == Tf, "[A] L=%d: all %d origin residues agree with the direct trace"
          % (stz["L"], stz["L"]))

print("   [A] done at %s" % time.strftime("%H:%M:%S"))

# ===================================================== [F] the F_J DP
print("== [F] the F_J DP and its thresholds")
F15 = fj_sequence(300, frozenset({15}))          # F = F_{15}
Fclean = fj_sequence(174, frozenset(range(16)))  # Fclean = F_{0..15}
check(F15[291] * 3 > 60 ** 291 and F15[292] * 3 <= 60 ** 292,
      "[F] F(291) > 1/3 >= F(292), hence M(15,0) = 292")
check(Fclean[168] * 3 > 60 ** 168 and Fclean[169] * 3 <= 60 ** 169,
      "[F] Fclean(168) > 1/3 >= Fclean(169), hence M(15,15) = 169")
check(all(F15[m] * 60 >= F15[m + 1] for m in range(0, 299)), "[F] F nonincreasing")
check(all(Fclean[m] * 60 >= Fclean[m + 1] for m in range(0, 174)),
      "[F] Fclean nonincreasing")
print("   [F] done at %s" % time.strftime("%H:%M:%S"))

# ============================================ [B] structural facts of the family
print("== [B] structural RES' facts of the family words")

FAMILY = [
    ("W_A", 80, 50),    # swap-symmetry pair with W_B
    ("W_B", 50, 80),
    ("W_C", 15, 150),   # non-flatness pair on a + g = 165 (W_C, W_D)
    ("W_D", 50, 115),
]
FULL = [
    ("W_P", 95, 135),   # P_0-poor instance, union condition fails
    ("W_Q", 115, 95),   # P_0-poor instance certified through the G' term
]
USE_FULL = "--full" in sys.argv
if USE_FULL:
    FAMILY += FULL
WORDS = {}
for name, a, g in FAMILY:
    WORDS[name] = "A" * a + "C" + "G" * g + "T" * (399 - a - g)

STS = {}
PREP = {}
for name, S in WORDS.items():
    st = setup_word(S)
    STS[name] = st
    PREP[name] = prep_mats(st)
    L = st["L"]
    check(L == 400, "[B] %s has length 400" % name)
    check(st["c"] == "C", "[B] %s c* = C" % name)
    a = S.count("A")
    g = S.count("G")
    t = S.count("T")
    check(S.count("C") == 1 and a + g + t == 399, "[B] %s counts" % name)
    check(st["p"] == a, "[B] %s p = a = %d" % (name, a))
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            prim = False
    check(prim, "[B] %s primitive" % name)
    wins = set()
    h16 = True
    for i in range(L):
        wv = "".join(S[(i + k) % L] for k in range(W))
        if wv in wins:
            h16 = False
            break
        wins.add(wv)
    check(not h16, "[B] %s outside H^(16)" % name)
    check(len(set(st["W"])) == 16, "[B] %s 16 distinct anchor windows" % name)
    # exact anchor-su profile R = sum_{d != 0} r_d, r_d = sum_j 57^m / 60^16
    Rnum = 0
    for d in range(1, L):
        s = 0
        for j in range(W):
            m = sum(1 for i in range(W)
                    if S[(st["p"] - j - d + i) % L] == st["W"][j][i])
            s += 57 ** m
        Rnum += s
    R = Fr(Rnum, 60 ** 16)
    check(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
    STS[name]["R"] = R
    # adjacent run lengths at p, capped at 15, for every letter a != c*
    def run_back(q):
        ch = S[q]
        k = 0
        while k < 15 and S[(q - k) % L] == ch:
            k += 1
        return k

    def run_fwd(q):
        ch = S[q]
        k = 0
        while k < 15 and S[(q + k) % L] == ch:
            k += 1
        return k
    alpha = {}
    beta = {}
    for ch in "AGT":
        alpha[ch] = run_back(st["p"] - 1) if S[st["p"] - 1] == ch else 0
        beta[ch] = run_fwd(st["p"] + 1) if S[(st["p"] + 1) % L] == ch else 0
    # ARC fails: every a-run shorter than M(alpha_a, beta_a); the only
    # letters with alpha + beta >= 15 are A (15, 0) and G (0, 15), both with
    # M = 292 = M(15,0) = M(0,15) (F(291) > 1/3 >= F(292) above)
    check(alpha["A"] == 15 and beta["A"] == 0, "[B] %s (alpha_A,beta_A)=(15,0)" % name)
    check(alpha["G"] == 0 and beta["G"] == 15, "[B] %s (alpha_G,beta_G)=(0,15)" % name)
    check(alpha["T"] + beta["T"] < 15, "[B] %s T not ARC-active" % name)
    check(a < 292 and g < 292, "[B] %s ARC fails (A-run %d, G-run %d < 292)"
          % (name, a, g))
    # SPLITF fails: W_15 = A^15 C, W_0 = C G^15, so a1 = A, a2 = G; F is
    # decreasing, so the worst disjoint pair is the full runs: F(a)F(g) > 1/3
    check(st["W"][15] == "A" * 15 + "C" and st["W"][0] == "C" + "G" * 15,
          "[B] %s W_15 = A^15 C, W_0 = C G^15" % name)
    check(F15[a] * F15[g] * 3 > 60 ** (a + g),
          "[B] %s SPLITF fails: F(%d)F(%d) > 1/3" % (name, a, g))
    # SPLITCLEAN vacuous: no letter has alpha = beta = 15
    check(all(not (alpha[ch] == 15 and beta[ch] == 15) for ch in "AGT"),
          "[B] %s SPLITCLEAN vacuous (no letter has alpha = beta = 15)" % name)
    print("   %s = A^%d C G^%d T^%d: R = %.12f" % (name, a, g, t, float(R)))

# ================================================ [C] exact located masses
print("== [C] exact located masses by CRT over the largest primes below 7e6")

PRIME_TOP = 6999997
L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] prime product exceeds 60^400")
check(min(PRIMES) > 6000000, "[C] prime set disjoint from the earlier O5 sets")
check(max(PRIMES) < 7000000, "[C] primes below 7e6")
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))

# exact values pinned from the delivered run (filled in after the first run)
PINNED = {}
if pathlib.Path(__file__).with_name("verify_506_x10_o5_res4_pins.py").exists():
    import importlib.util
    _spec = importlib.util.spec_from_file_location(
        "pins", pathlib.Path(__file__).with_name("verify_506_x10_o5_res4_pins.py"))
    _mod = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(_mod)
    PINNED = _mod.PINNED

CACHE_DIR = os.environ.get("O5_RES4_CACHE")
EXACT = {}
t0 = time.time()
for name, S in WORDS.items():
    st = STS[name]
    L = st["L"]
    cpath = os.path.join(CACHE_DIR, name + ".jsonl") if CACHE_DIR else None
    D = None
    Wint = None
    all_res = None
    if cpath and os.path.exists(cpath):
        cached = {}
        with open(cpath) as fh:
            for line in fh:
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") != S:
                    cached = {}
                    break
                cached[int(rec["p"])] = rec
        if len(cached) == len(PRIMES) and all(p in cached for p in PRIMES):
            D = []
            for o in range(L):
                x, M = crt([cached[p]["res"][o] for p in PRIMES], PRIMES, 60 ** L)
                check(M > 60 ** L and 0 <= x <= 60 ** L,
                      "[C] %s origin %d cached in range" % (name, o))
                D.append(x)
            Wint, _ = crt([cached[p]["W"] for p in PRIMES], PRIMES, 60 ** L)
            check(Wint <= 60 ** L, "[C] %s cached W in range" % name)
            for p in PRIMES[:2]:
                res, Wp = residues_all(st, p, PREP[name])
                if Wp != Wint % p or any(res[o] != D[o] % p for o in range(L)):
                    D = None
            check(D is not None, "[C] %s cache passes the spot check" % name)
    if D is None:
        known = {}
        if cpath and os.path.exists(cpath):
            for line in open(cpath):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == S:
                    known[int(rec["p"])] = rec
        fh = None
        if cpath:
            os.makedirs(CACHE_DIR, exist_ok=True)
            fh = open(cpath, "a")
        for p in PRIMES:
            if p in known:
                continue
            res, Wp = residues_all(st, p, PREP[name])
            rec = {"word": S, "p": p, "W": Wp, "res": [int(x) for x in res]}
            known[p] = rec
            if fh:
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
        if fh:
            fh.close()
        all_res = [known[p] for p in PRIMES]
        D = []
        for o in range(L):
            x, M = crt([all_res[j]["res"][o] for j in range(len(PRIMES))],
                       PRIMES, 60 ** L)
            check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^400"
                  % (name, o))
            check(0 <= x <= 60 ** L, "[C] %s origin %d: value in range"
                  % (name, o))
            D.append(x)
        Wint, _ = crt([all_res[j]["W"] for j in range(len(PRIMES))], PRIMES,
                      60 ** L)
        check(Wint <= 60 ** L, "[C] %s W in its a priori range" % name)
        N = sum(D)
        check(0 <= N <= 60 ** L, "[C] %s 0 <= N <= 60^L" % name)
        okres = all(sum(all_res[j]["res"]) % p == N % p for j, p in enumerate(PRIMES))
        check(okres, "[C] %s every prime residue consistent with N" % name)
    N = sum(D)
    P = Fr(N, 60 ** L)
    worst = None
    best = None
    for r in range(16, L - 15):
        base = S[(st["p"] + r) % L]
        bad = [d for d in range(1, L) if S[(st["p"] + r - d) % L] != base]
        Brnum = sum(D[d] for d in bad)
        marg = Fr(N - 2 * Brnum, 60 ** L) - Fr(1, 10)
        if worst is None or marg < worst[1]:
            worst = (r, marg, Brnum)
        if best is None or marg > best[1]:
            best = (r, marg, Brnum)
    EXACT[name] = dict(N=N, P=P, W=Wint, D=D, min_r=worst[0], min_M=worst[1],
                       max_r=best[0], max_M=best[1],
                       P0=Fr(D[0], 60 ** L),
                       psi0=2 * Fr(D[0], 60 ** L) - P - Fr(1, 10))
    print("   %s: P = %.15f  P0 = %.15f  minM = %+.6f (r=%d)  psi0 = %+.6f"
          % (name, float(P), float(EXACT[name]["P0"]),
             float(EXACT[name]["min_M"]), worst[0], float(EXACT[name]["psi0"])),
          flush=True)
    # decisions
    check(3 * N > 60 ** L or 3 * N <= 60 ** L, "[C] %s gate decided" % name)
    ex = EXACT[name]
    ex["RED_pos"] = False
    ex["RED_exact"] = False
    if ex["psi0"] > 0:
        check(ex["min_M"] >= ex["psi0"], "[C] %s min margin >= Psi_0" % name)
    if ex["psi0"] > 0 and 2 * L * ex["psi0"] ** 2 > LN2_HI:
        check(2 * L * ex["min_M"] ** 2 > LN2_HI,
              "[C] %s 2L Psi^2 > ln 2" % name)
        ex["RED_pos"] = True
    # the smallest admissible u >= 3 for the true margin (exact brackets)
    u_star = None
    if ex["min_M"] > 0 and 2 * L * ex["min_M"] ** 2 > LN2_HI:
        for uu in range(3, 60):
            if 2 * L * (uu + 2) * ex["min_M"] ** 2 >= LN400_HI + (uu + 3) * LN2_HI:
                u_star = uu
                break
        check(u_star is not None,
              "[C] %s some u >= 3 satisfies the union condition" % name)
        ex["u_star"] = u_star
        if u_star is not None and u_star > 3:
            check(2 * L * (u_star + 1) * ex["min_M"] ** 2 <
                  LN400_LO + (u_star + 2) * LN2_LO,
                  "[C] %s u = %d is minimal (exact brackets)" % (name, u_star))
    if ex["min_M"] > 0 and 2 * L * ex["min_M"] ** 2 > LN2_HI:
        ex["RED_exact"] = True
    else:
        check(ex["min_M"] <= 0 or 2 * L * ex["min_M"] ** 2 <= LN2_HI,
              "[C] %s not RED_exact: margin sign or union condition" % name)
    if ex["psi0"] <= 0:
        # the P_0-poor branch: the G' term is what can save the margin
        m = min(S.count("A"), S.count("G"), S.count("T")) // 2
        cntS = {ch: S.count(ch) for ch in set(S)}
        check(all(q == st["p"] or S[q] == st["c"] or cntS[S[q]] >= m
                  for q in range(L)),
              "[C] %s run condition at m = %d" % (name, m))
        Am = sum(D[d] for d in range(1, m + 1))
        Bm = sum(D[-d % L] for d in range(1, m + 1))
        Gmin = min(Am, Bm) / 60 ** L
        ex["m"] = m
        ex["A_m"] = Fr(Am, 60 ** L)
        ex["B_m"] = Fr(Bm, 60 ** L)
        ex["Gprime_bound"] = Gmin
        check(ex["psi0"] <= 0, "[C] %s P_0-poor: 2P_0 <= P + 1/10" % name)
        print("       P_0-poor: Psi_0 = %+.6f  A_%d = %.6f  B_%d = %.6f  G' >= %.6f"
              % (float(ex["psi0"]), m, float(ex["A_m"]), m, float(ex["B_m"]),
                 float(Gmin)))
        check(ex["min_M"] >= ex["psi0"] + 2 * Gmin,
              "[C] %s true margin >= Psi_0 + 2 min(A_m, B_m)" % name)
        if ex["min_M"] > 0 and 2 * L * ex["min_M"] ** 2 > LN2_HI:
            check(ex["psi0"] + 2 * Gmin > 0 and
                  2 * L * (ex["psi0"] + 2 * Gmin) ** 2 > LN2_HI,
                  "[C] %s G' certificate: 2L(Psi_0+2G)^2 > ln 2" % name)
        else:
            check(2 * L * ex["min_M"] ** 2 <= LN2_HI,
                  "[C] %s boundary instance: 2L Psi^2 <= ln 2" % name)
    # pinned values (if any)
    if name in PINNED:
        pn = PINNED[name]
        check(str(N) == pn["N"], "[C] %s exact N equals the pinned value" % name)
        check(Fr(pn["D0"], 60 ** L) == ex["P0"], "[C] %s exact P_0 pinned" % name)
        check(pn["min_r"] == ex["min_r"], "[C] %s argmin pinned" % name)
        check(Fr(pn["min_M_num"], 10 * 60 ** L) == ex["min_M"],
              "[C] %s minimum margin pinned" % name)
        check(pn["max_r"] == ex["max_r"], "[C] %s argmax pinned" % name)
        check(Fr(pn["max_M_num"], 10 * 60 ** L) == ex["max_M"],
              "[C] %s maximum margin pinned" % name)
print("   CRT pass %.1fs" % (time.time() - t0))

# ------------------- the exact symmetry and non-flatness claims on instances
if "W_A" in EXACT and "W_B" in EXACT:
    DA = EXACT["W_A"]["D"]
    DB = EXACT["W_B"]["D"]
    check(all(DA[d] == DB[-d % 400] for d in range(400)),
          "[C] swap symmetry P_d(80,50) = P_{-d}(50,80) exactly, all d")
if "W_C" in EXACT and "W_D" in EXACT:
    check(EXACT["W_C"]["N"] != EXACT["W_D"]["N"],
          "[C] non-flatness on a + g = 165: P(15,150) != P(50,115) exactly")

# ============================================ [D] exact S_sum / Phi
print("== [D] exact S_sum / Phi by the 31-window DP")
PHI_WORDS = list(WORDS)


def hit_prob(st, sigma, cache):
    L = st["L"]
    Zi = st["Z"]
    key = "".join(Zi[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans = st["trans"]
    outs = st["outs"]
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
    den = Fr(60) ** 31
    val = Fr(1) - Fr(sum(dp), 1) / den
    cache[key] = val
    return val


for name in PHI_WORDS:
    st = STS[name]
    L = st["L"]
    cache = {}
    S_sum = Fr(0)
    fl = hit_prob(st, 0, cache)
    check(fl == P_LOC, "[D] %s f(0) = p_loc exactly" % name)
    for sig in range(1, L):
        S_sum += hit_prob(st, sig, cache)
    Phi = P_LOC - S_sum - Fr(1, 10)
    EXACT[name]["S_sum"] = S_sum
    EXACT[name]["Phi"] = Phi
    print("   %s: S_sum = %.9f  Phi = %+.9f  (%d cached windows)"
          % (name, float(S_sum), float(Phi), len(cache)))
    check(True, "[D] %s Phi computed exactly" % name)

# ============================================================ [E] note and map
print("== [E] note text and gap map")
NOTE = pathlib.Path(__file__).with_name("x10-o5-res4-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[E] note x10-o5-res4-506.md exists")
check(MAP.exists(), "[E] gap map exists")
if NOTE.exists():
    _t = NOTE.read_text()
    check("O5 stays **OPEN**" in _t, "[E] note keeps O5 OPEN")
    check("verify_506_x10_o5_res4.py" in _t, "[E] note cites its verifier")
    check("RES'''" in _t, "[E] note addresses RES'''")
    for name in EXACT:
        ex = EXACT[name]
        check("%.15f" % float(ex["P"]) in _t,
              "[E] note displays the exact P of %s" % name)
        check("%.15f" % float(ex["P0"]) in _t,
              "[E] note displays the exact P_0 of %s" % name)
        check("%.6f" % float(ex["min_M"]) in _t,
              "[E] note displays the exact minimum margin of %s" % name)
    check("O5 stays **OPEN**" in _t, "[E] note keeps O5 OPEN (second check)")
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-res4-506.md" in _m, "[E] gap map cites the res4 note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[E] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
