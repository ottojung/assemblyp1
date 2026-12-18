#!/usr/bin/env python3
"""Exact verifier for x10-o5-res6-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Checks, in exact arithmetic, every computed claim of the note:
  * the located-mass trace identity P_d = (T_d - W)/60^L against brute-force
    enumeration with UNIFORM read start on toy models (own Aho-Corasick,
    own step matrices);
  * on toys with exact rational brute force: the margin decomposition
    M_r = 2G_r - P - 1/10 = 2P_0 - P - 1/10 + 2G'_r, the aggregate identity
    sum_r G_r = sum_d agree(d) P_d, the exact good-set form
    G'_r = sum_{d in Good(r)} P_d, the run containment, the joint-law
    inequality 2P_0 - P - 1/10 >= Phi, and the located bounds
    P_0 >= p_loc - Sigma0, P_0 >= P - S1, P <= p_loc + S1,
    2P_0 - P >= p_loc - S_sum;
  * the structural RES' facts of every family word (exact cyclic run pin,
    SING, c*, primitivity, outside H^(16), the exact anchor-su profile R,
    the F_J thresholds and the ARC/SPLITF/SPLITCLEAN failure conditions),
    and run-length mutations caught by the same pin;
  * exact P, every P_d, min/max true majority margins, P_0, Psi_0, the exact
    good-set minimum T_exact = min_r G'_r (with Psi = Psi_0 + 2 T_exact), the
    run-form minimum T_run <= T_exact, and the RED_pos / RED_exact decisions
    for the family words by CRT over the largest primes below 6.5*10^6 (a
    prime set disjoint from the res/wit/audit (< 6*10^6), res4 ([6998357,
    6999997]) and res5 ([7298209, 7299961]) sets), two worker processes;
  * 2P_0 - P - 1/10 >= Phi on every family word (Phi exact by [D]);
  * exact S_sum / Phi for every family word by the 31-window DP.

Blocks:
  [0] constants and log brackets
  [A] trace machinery vs uniform-start brute force; the margin identities
  [A2] the good-set form and the joint-law consequences on toys
  [F] the F_J DP and its thresholds
  [B] structural RES' facts and run-length mutations
  [C] exact located masses by CRT and the decisions
  [D] exact S_sum / Phi (31-window DP)
  [E] note text and gap map

Prints a check count and OK on success.  The default run verifies four of
the eleven family words and takes well under 20 minutes on this 4-core host;
--full verifies all eleven (the longer run).
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import concurrent.futures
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
    return dict(NOOUT=NOOUT, SPECIAL=SPECIAL, FAST=prep_fast(st))


def matmod(A, B, p):
    """(A @ B) mod p for float64 integer-valued operands with entries < p and
    A's entries < p: every partial sum is an integer < n*p^2 < 2^53 (the
    bound is checked for every word in [C])."""
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def prep_fast(st):
    """Index structures for the sparse (gather / grouped-reduceat) products."""
    trans = st["trans"]
    n = len(trans)
    IDX = np.array(trans, dtype=np.int64)          # n x 4 targets
    PRED = [[] for _ in range(n)]
    for s in range(n):
        for ch in range(4):
            PRED[trans[s][ch]].append((s, ch))
    SORT = []
    TMASK = []
    for ch in range(4):
        tgt = IDX[:, ch]
        perm = np.argsort(tgt, kind="stable")
        ts = tgt[perm]
        starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        uniq = ts[starts]
        SORT.append((perm, starts, uniq))
        TMASK.append(np.array([len(st["outs"][t]) == 0 for t in uniq]))
    MASK = np.array([[1 if not st["outs"][IDX[s, ch]] else 0 for ch in range(4)]
                     for s in range(n)], dtype=np.int64)
    ALLOW = {}
    for allow in list(range(W)) + [None]:
        ALLOW[allow] = [
            np.array([1 if ((not st["outs"][IDX[s, ch]])
                            or (allow is not None
                                and st["outs"][IDX[s, ch]] == {allow})) else 0
                      for s in range(n)], dtype=np.int64)
            for ch in range(4)]
    NOUT_F = {}
    SPEC_F = {}
    for zv in ALPH:
        w = [57 if ch == zv else 1 for ch in ALPH]
        NOUT_F[zv] = [w[ch] * MASK[:, ch].astype(np.float64) if MASK[:, ch].any()
                      else None for ch in range(4)]
        for allow in list(range(W)) + [None]:
            SPEC_F[(zv, allow)] = [
                w[ch] * ALLOW[allow][ch].astype(np.float64)
                if ALLOW[allow][ch].any() else None for ch in range(4)]
    return dict(IDX=IDX, PRED=PRED, SORT=SORT, MASK=MASK, TMASK=TMASK,
                ALLOW=ALLOW, NOUT_F=NOUT_F, SPEC_F=SPEC_F)


def _weights(zv):
    return [57 if ch == zv else 1 for ch in ALPH]


def step_left(X, fast, w, masks):
    """M @ X for a step matrix M whose (s, ch) entry is w[ch] * masks[ch][s]."""
    IDX = fast["IDX"]
    out = (w[0] * masks[0])[:, None] * X[IDX[:, 0]]
    for ch in range(1, 4):
        wt = w[ch] * masks[ch]
        if wt.any():
            out += wt[:, None] * X[IDX[:, ch]]
    return out


def suff_step(X, fast, w):
    """N @ X for the no-output step matrix N (left multiply)."""
    return step_left(X, fast, w, fast["MASK"].T)


def noout_step(X, fast, zv):
    """N @ X with the precomputed float weight vectors of the letter zv."""
    IDX = fast["IDX"]
    wv = fast["NOUT_F"][zv]
    out = wv[0][:, None] * X[IDX[:, 0]]
    for ch in range(1, 4):
        if wv[ch] is not None:
            out += wv[ch][:, None] * X[IDX[:, ch]]
    return out


def special_step(X, fast, zv, allow):
    """The special (one allowed anchor index) step at a position, left product."""
    IDX = fast["IDX"]
    wv = fast["SPEC_F"][(zv, allow)]
    out = wv[0][:, None] * X[IDX[:, 0]]
    for ch in range(1, 4):
        if wv[ch] is not None:
            out += wv[ch][:, None] * X[IDX[:, ch]]
    return out


def pref_step(Xt, fast, w):
    """N^T @ Xt by grouped reduceat (Xt is the TRANSPOSED prefix product).

    (N^T X)[t, v] = sum_ch w_ch sum_{s: trans[s][ch] = t} X[s, v].
    """
    out = np.zeros_like(Xt)
    for ch in range(4):
        if not w[ch]:
            continue
        perm, starts, uniq = fast["SORT"][ch]
        Y = np.add.reduceat(Xt[perm], starts, axis=0)
        keep = fast["TMASK"][ch]
        out[uniq[keep]] += w[ch] * Y[keep]
    return out


def residues_all(st, p, prep):
    """(T_o - W) mod p for every origin o, and W mod p.

    Prefix and suffix products by the sparse exact steps above (every partial
    sum is an integer < 57 * n * p < 2^53); the per-origin trace by the dense
    segment against the prefix/suffix product as in the audited res4 verifier.
    """
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]
    fast = prep["FAST"]
    SPC = {key: np.mod(M, p).astype(np.float64)
           for key, M in prep["SPECIAL"].items()}
    G = [None] * L
    cur = np.eye(n, dtype=np.float64)
    for a in range(L - 1, -1, -1):
        cur = np.mod(noout_step(cur, fast, Z[a]), p)
        G[a] = cur.copy()
    Fs = [None] * L          # Fs[b] = F_b^T (the prefix product transposed)
    F = np.eye(n, dtype=np.float64)
    for b in range(L):
        Fs[b] = F.copy()
        F = np.mod(pref_step(F, fast, _weights(Z[b])), p)
    Wp = int(round(np.trace(F))) % p
    MID = np.eye(n, dtype=np.float64)
    for v in range(L - W - 1, W - 1, -1):
        MID = np.mod(noout_step(MID, fast, Z[v]), p)
    LEFT = [None] * W
    x = np.eye(n, dtype=np.float64)
    for a in range(W - 1, -1, -1):
        x = np.mod(noout_step(x, fast, Z[a]), p)
        LEFT[a] = x.copy()
    RIGHT = {}
    x = np.eye(n, dtype=np.float64)
    for b in range(L - W, L - 1):
        x = np.mod(pref_step(x, fast, _weights(Z[b])), p)
        RIGHT[b] = x.T.copy()
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(W))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n, dtype=np.float64)
            for i in range(W - 1, -1, -1):
                Seg = np.mod(special_step(Seg, fast, Z[(o + i) % L], W - 1 - i), p)
            segcache[key] = Seg
        if o + W < L:
            R = matmod(G[o + W], Fs[o].T, p)
        else:
            a = o + W - L
            b = o - 1
            R = matmod(LEFT[a], MID, p)
            if b >= L - W:
                R = matmod(R, RIGHT[b], p)
        # every product is an exact integer < p^2, but the sum over all
        # n^2 = 23104 entries exceeds 2^53, so it is reduced in int64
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
# the P-threshold of Corollary 2.2: c = 2 - 2 p_loc + 1/10, and at P >= 61/100
# the u = 3 union condition holds for every L >= 400 (worst case L = 400,
# since L -> 10 L (61/100 - c)^2 - ln L - 6 ln 2 is increasing there)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
      "[0] c = 0.559556... in (0.5595, 0.5596)")
check(10 * 400 * (Fr(61, 100) - C_THR) ** 2 > LN400_HI + 6 * LN2_HI,
      "[0] at P >= 61/100 the u = 3 union condition holds at L = 400")
check(10 * (Fr(61, 100) - C_THR) ** 2 > Fr(1, 400),
      "[0] the union margin is increasing on L >= 400")
# the located-bound ceiling tuple of Remark 2.3: every located bound holds
# with P > 1/3 and Psi_0 = 0, so the bounds alone cannot decide goal 1
P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
S1_T = SS_T - SG_T
check(P0_T >= P_LOC - SG_T and P0_T >= P_T - S1_T and P_T <= P_LOC + S1_T
      and 2 * P0_T - P_T >= P_LOC - SS_T and P0_T <= min(P_T, P_LOC),
      "[0] ceiling tuple satisfies every located bound")
check(P_T > Fr(1, 3) and 2 * P0_T - P_T - Fr(1, 10) == 0,
      "[0] ceiling tuple has P > 1/3 and Psi_0 = 0")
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

# one wrapped-origin dense comparison at L = 100 (the L = 400 one is too slow)
Smid = "A" * 7 + "C" + "G" * 40 + "T" * 52
stm = setup_word(Smid)
prepm = prep_mats(stm)
Tmd, Wmd = direct_residues(stm, P_SMALL, prepm)
Tmf, Wmf = residues_all(stm, P_SMALL, prepm)
check(Wmd == Wmf, "[A] L=100: W mod p agrees with the direct trace")
check(Tmd == Tmf, "[A] L=100: all 100 origin residues agree with the direct trace")

print("   [A] done at %s" % time.strftime("%H:%M:%S"))
# ------------- [A2] the sum-form G' lemma and the joint-law inequality, exact
print("== [A2] sum-form G' containment and 2P_0 - P - 1/10 >= Phi on toys")


def toy_identities(truth, w, alph):
    """Exact P_d and f(sigma) by brute force over every observed word and start.

    Origin convention of the notes: the Z-frame origin of a hit (j, t) is
    (t + j) - (p - x) mod L; P_d = P[the unique origin is d], f(s) = P[some
    origin is s], Phi = f(0) - sum_{s != 0} f(s) - 1/10.
    """
    L = len(truth)
    k = len(alph)
    cnt = {a: truth.count(a) for a in set(truth)}
    c = sorted(a for a in cnt if cnt[a] == 1)[0]
    p = truth.index(c)
    Z = [truth[(p + t) % L] for t in range(L)]
    pats = ["".join(truth[(p - j + i) % L] for i in range(w)) for j in range(w)]
    Pd = {}
    f = {}
    J = {}
    for y in itertools.product(alph, repeat=L):
        for x in range(L):
            prd = Fr(1)
            for i in range(L):
                prd *= Fr(k - 1, k) if y[i] == truth[(x + i) % L] else Fr(1, k)
            if prd == 0:
                continue
            qq = prd / L
            origins = set()
            for t in range(L):
                for j, pat in enumerate(pats):
                    if all(y[(t + i) % L] == pat[i] for i in range(w)):
                        origins.add((t + j - (p - x)) % L)
            for o in origins:
                f[o] = f.get(o, Fr(0)) + qq
            if 0 in origins:
                for o in origins:
                    if o != 0:
                        J[o] = J.get(o, Fr(0)) + qq
            if len(origins) == 1:
                o = next(iter(origins))
                Pd[o] = Pd.get(o, Fr(0)) + qq
    return Z, Pd, f, J


for truth, wtoy, alph in [("AACAA", 2, "AC"), ("AACAGC", 3, "ACGT"),
                          ("ACACG", 3, "ACG")]:
    Z, Pd, f, J = toy_identities(truth, wtoy, alph)
    L = len(truth)
    f0 = f.get(0, Fr(0))
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    Sigma0 = sum(J.values())
    S_sum = sum(f.get(s, Fr(0)) for s in range(1, L))
    S1 = S_sum - Sigma0
    # the located two-sided bounds of the res packet and the joint law
    check(P0 >= f0 - Sigma0, "[A2] %s: P_0 >= p_loc - Sigma0" % truth)
    check(P0 >= P - S1, "[A2] %s: P_0 >= P - S1" % truth)
    check(P <= f0 + S1, "[A2] %s: P <= p_loc + S1" % truth)
    check(2 * P0 - P >= f0 - S_sum,
          "[A2] %s: 2P_0 - P >= p_loc - S_sum (joint law)" % truth)
    check(P0 <= P and P0 <= f0, "[A2] %s: P_0 <= min(P, p_loc)" % truth)
    run_min = None
    all_min = None
    for r in range(L):
        base = Z[r]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        Gp = sum(Pd.get(d, Fr(0)) for d in good)
        Br = sum(Pd.get(d, Fr(0)) for d in bad)
        Mr = P - 2 * Br - Fr(1, 10)
        check(Mr == 2 * (P0 + Gp) - P - Fr(1, 10) == psi0 + 2 * Gp,
              "[A2] %s r=%d: margin decomposition M_r = Psi_0 + 2G'_r"
              % (truth, r))
        all_min = Gp if all_min is None else min(all_min, Gp)
        s = r
        while Z[(s - 1) % L] == Z[r]:
            s -= 1
        e = r
        while Z[(e + 1) % L] == Z[r]:
            e += 1
        ln = (e - s) + 1
        j = r - s
        check(all(Z[(r - d) % L] == Z[r] for d in range(1, j + 1)),
              "[A2] %s r=%d: left run positions agree" % (truth, r))
        check(all(Z[(r + d) % L] == Z[r] for d in range(1, ln - j)),
              "[A2] %s r=%d: right run positions agree" % (truth, r))
        Aj = sum(Pd.get(d, Fr(0)) for d in range(1, j + 1))
        Bl = sum(Pd.get((-d) % L, Fr(0)) for d in range(1, ln - j))
        check(Gp >= Aj + Bl,
              "[A2] %s r=%d: G'_r >= A_j + B_{len-1-j}" % (truth, r))
        run_min = Aj + Bl if run_min is None else min(run_min, Aj + Bl)
    check(run_min <= all_min, "[A2] %s: T_run <= T_exact" % truth)
    Phim = f0 - sum(f.get(s, Fr(0)) for s in range(1, L)) - Fr(1, 10)
    check(2 * P0 - P - Fr(1, 10) >= Phim,
          "[A2] %s: 2P_0 - P - 1/10 >= Phi" % truth)

print("   [A2] done at %s" % time.strftime("%H:%M:%S"))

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

# The search family: eleven words A^a C G^g T^t with a + g + t = 399, all at
# L = 400.  W_02..W_16 are the eight boundary words of the audited res5 packet
# (P just above 1/3, the smallest located-mass ratio P_0/P found on the
# four-run grid); W_18 and W_20 are two large-T words at the same boundary
# (float screen: T = 0.041 and 0.024 against <= 0.0013 for W_02..W_16),
# chosen to stress the large-T side; W_P is the P_0-poor word of the audited
# res4 packet (below the gate, a control that the P_0-poor region is reached).
# The default run verifies W_02, W_18, W_20, W_P; --full verifies all eleven.
FAMILY = [("W_02", 2, 150), ("W_18", 77, 92), ("W_20", 47, 122),
          ("W_P", 95, 135)]
USE_FULL = "--full" in sys.argv
if USE_FULL:
    FAMILY = ([("W_%02d" % a, a, 150) for a in range(2, 17, 2)]
              + [("W_18", 77, 92), ("W_20", 47, 122), ("W_P", 95, 135)])
# words known to be below the gate (P <= 1/3): the control W_P only
BELOW_GATE = {"W_P"}
WORDS = {}
for name, a, g in FAMILY:
    WORDS[name] = "A" * a + "C" + "G" * g + "T" * (399 - a - g)

STS = {}
PREP = {}
for name, S in WORDS.items():
    st = setup_word(S)
    STS[name] = st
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
    check(alpha["A"] == min(15, a) and beta["A"] == 0,
          "[B] %s (alpha_A,beta_A)=(min(15,a),0)" % name)
    check(alpha["G"] == 0 and beta["G"] == 15, "[B] %s (alpha_G,beta_G)=(0,15)" % name)
    check(alpha["T"] + beta["T"] < 15, "[B] %s T not ARC-active" % name)
    check(a < 292 and g < 292, "[B] %s ARC fails (A-run %d, G-run %d < 292)"
          % (name, a, g))
    # SPLITF fails: W_15 = A^15 C, W_0 = C G^15, so a1 = A, a2 = G; F is
    # decreasing, so the worst disjoint pair is the full runs: F(a)F(g) > 1/3
    check(st["W"][0] == "C" + "G" * 15, "[B] %s W_0 = C G^15" % name)
    if a >= 15:
        check(st["W"][15] == "A" * 15 + "C",
              "[B] %s W_15 = A^15 C, SPLITF premise live" % name)
        check(F15[a] * F15[g] * 3 > 60 ** (a + g),
              "[B] %s SPLITF fails: F(%d)F(%d) > 1/3" % (name, a, g))
    else:
        check(st["W"][15] != "A" * 15 + "C",
              "[B] %s W_15 not a1^15 c*, SPLITF premise vacuous" % name)
    # SPLITCLEAN vacuous: no letter has alpha = beta = 15
    check(all(not (alpha[ch] == 15 and beta[ch] == 15) for ch in "AGT"),
          "[B] %s SPLITCLEAN vacuous (no letter has alpha = beta = 15)" % name)
    print("   %s = A^%d C G^%d T^%d: R = %.12f" % (name, a, g, t, float(R)))


def cyclic_runs(S):
    """The cyclic run list (letter, length) starting at index 0."""
    L = len(S)
    runs = []
    i = 0
    while i < L:
        j = i
        while j < L and S[j] == S[i]:
            j += 1
        runs.append((S[i], j - i))
        i = j
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        last = runs.pop()
        runs[0] = (last[0], last[1] + runs[0][1])
    return tuple(runs)


# The exact run pin: the family definition, not a recomputation of the word.
for name, aa, gg in FAMILY:
    expected = (("A", aa), ("C", 1), ("G", gg), ("T", 399 - aa - gg))
    check(cyclic_runs(WORDS[name]) == expected,
          "[B] %s exact cyclic runs %s" % (name, expected))


# Run-length mutations of the equilibrium words must be caught by that pin.
for name, aa, gg in FAMILY:
    S = WORDS[name]
    mut = "A" * (aa + 1) + "C" + "G" * gg + "T" * (398 - aa - gg)
    expected = (("A", aa), ("C", 1), ("G", gg), ("T", 399 - aa - gg))
    check(len(mut) == 400 and mut != S, "[B] %s mutation is a different word" % name)
    check(cyclic_runs(mut) != expected,
          "[B] %s A-run +1 / T-run -1 mutation is caught by the run pin" % name)
    mut2 = "A" * aa + "C" + "G" * (gg + 1) + "T" * (398 - aa - gg)
    check(cyclic_runs(mut2) != expected,
          "[B] %s G-run +1 / T-run -1 mutation is caught by the run pin" % name)

# ================================================ [C] exact located masses
print("== [C] exact located masses by CRT over the largest primes below 6.5e6")

PRIME_TOP = 6499999
L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] prime product exceeds 60^400")
check(min(PRIMES) > 6400000, "[C] prime set above 6.4e6, disjoint from the "
      "res/wit/audit sets below 6e6, the res4 set in [6998357, 6999997] and "
      "the res5 set in [7298209, 7299961]")
check(max(PRIMES) < 6500000, "[C] primes below 6.5e6")
for name in WORDS:
    check(len(STS[name]["trans"]) * max(PRIMES) ** 2 < 2 ** 53,
          "[C] %s exactness bound n*p^2 < 2^53" % name)
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))


def _residue_worker(task):
    """(T_o - W) mod p for every origin o, and W mod p, for the given primes.

    An optional development checkpoint cache (O5_RES6_CACHE=<dir>) stores each
    prime's residues so an interrupted run resumes; it changes no decision
    (cached records are re-validated by the word identity and by fresh spot
    residues below).  The delivered run uses no cache.
    """
    name, S, primes, cache_dir = task
    st = setup_word(S)
    prep = prep_mats(st)
    cpath = os.path.join(cache_dir, name + ".jsonl") if cache_dir else None
    known = {}
    if cpath and os.path.exists(cpath):
        for line in open(cpath):
            try:
                rec = json.loads(line)
            except ValueError:
                continue
            if rec.get("word") == S:
                known[int(rec["p"])] = rec
        # re-validate the cache with fresh spot residues (two primes)
        for p in sorted(known)[:2]:
            res, Wp = residues_all(st, p, prep)
            if Wp != known[p]["W"] or list(map(int, res)) != known[p]["res"]:
                known = {}
                break
    fh = None
    if cpath:
        os.makedirs(cache_dir, exist_ok=True)
        fh = open(cpath, "a")
    out = {}
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        res, Wp = residues_all(st, p, prep)
        out[p] = (list(map(int, res)), Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": p, "W": Wp,
                                 "res": out[p][0]}) + "\n")
            fh.flush()
    if fh:
        fh.close()
    return name, out


WORKERS = 2 if len(WORDS) > 1 else 1
CACHE_DIR = os.environ.get("O5_RES6_CACHE")
TASKS = [(name, WORDS[name], PRIMES, CACHE_DIR) for name in WORDS]
t0 = time.time()
RAW = {}
with concurrent.futures.ProcessPoolExecutor(max_workers=WORKERS) as ex:
    for name, out in ex.map(_residue_worker, TASKS):
        RAW[name] = out
print("   residue pass %.1fs with %d worker processes"
      % (time.time() - t0, WORKERS))

EXACT = {}
for name in WORDS:
    st = STS[name]
    S = WORDS[name]
    L = st["L"]
    all_res = [dict(p=p, W=RAW[name][p][1], res=RAW[name][p][0]) for p in PRIMES]
    D = []
    for o in range(L):
        x, M = crt([all_res[j]["res"][o] for j in range(len(PRIMES))],
                   PRIMES, 60 ** L)
        check(M > 60 ** L,
              "[C] %s origin %d: CRT modulus exceeds 60^400" % (name, o))
        check(0 <= x <= 60 ** L, "[C] %s origin %d: value in range" % (name, o))
        D.append(x)
    Wint, _ = crt([all_res[j]["W"] for j in range(len(PRIMES))], PRIMES, 60 ** L)
    check(Wint <= 60 ** L, "[C] %s W in its a priori range" % name)
    N = sum(D)
    check(0 <= N <= 60 ** L, "[C] %s 0 <= N <= 60^L" % name)
    okres = all(sum(all_res[j]["res"]) % p == N % p
                for j, p in enumerate(PRIMES))
    check(okres, "[C] %s every prime residue consistent with N" % name)
    P = Fr(N, 60 ** L)
    P0 = Fr(D[0], 60 ** L)
    psi0 = 2 * P0 - P - Fr(1, 10)
    worst = None
    best = None
    MARG = {}
    for r in range(16, L - 15):
        base = S[(st["p"] + r) % L]
        bad = [d for d in range(1, L) if S[(st["p"] + r - d) % L] != base]
        Brnum = sum(D[d] for d in bad)
        marg = Fr(N - 2 * Brnum, 60 ** L) - Fr(1, 10)
        MARG[r] = marg
        if worst is None or marg < worst[1]:
            worst = (r, marg, Brnum)
        if best is None or marg > best[1]:
            best = (r, marg, Brnum)
    EXACT[name] = dict(N=N, P=P, W=Wint, D=D, min_r=worst[0], min_M=worst[1],
                       max_r=best[0], max_M=best[1], P0=P0, psi0=psi0)
    print("   %s: P = %.15f  P0 = %.15f  minM = %+.6f (r=%d)  psi0 = %+.6f"
          % (name, float(P), float(P0), float(worst[1]), worst[0], float(psi0)),
          flush=True)
    ex = EXACT[name]
    # ---- exact decisions (no tautologies)
    if name in BELOW_GATE:
        check(3 * N <= 60 ** L, "[C] %s P <= 1/3 exactly (gate covers it)" % name)
    else:
        check(3 * N > 60 ** L, "[C] %s P > 1/3 exactly" % name)
    check(ex["min_M"] >= psi0, "[C] %s min margin >= Psi_0" % name)
    ex["RED_pos"] = psi0 > 0
    ex["RED_exact"] = False
    ex["u_star"] = None
    if ex["min_M"] > 0 and 2 * L * ex["min_M"] ** 2 > LN2_HI:
        for uu in range(3, 60):
            if (2 * L * (uu + 2) * ex["min_M"] ** 2
                    >= LN400_HI + (uu + 3) * LN2_HI):
                ex["u_star"] = uu
                break
        check(ex["u_star"] is not None,
              "[C] %s some u >= 3 satisfies the union condition" % name)
        ex["RED_exact"] = True
        if ex["u_star"] is not None and ex["u_star"] > 3:
            check(2 * L * (ex["u_star"] + 1) * ex["min_M"] ** 2 <
                  LN400_LO + (ex["u_star"] + 2) * LN2_LO,
                  "[C] %s u = %d is minimal (exact brackets)" % (name, ex["u_star"]))
    if ex["RED_pos"]:
        check(ex["u_star"] is not None or 2 * L * psi0 ** 2 <= LN2_HI,
              "[C] %s RED_pos side condition decided exactly" % name)
    # ---- the exact good set: T_exact = min_r G'_r, Psi = Psi_0 + 2 T_exact,
    # and the run-form lower bound T_run (the res5 T) <= T_exact at EVERY counter
    Z = st["Z"]
    gmin = None
    tmin = None
    for r in range(16, L - 15):
        s = r
        while Z[(s - 1) % L] == Z[r]:
            s -= 1
        e = r
        while Z[(e + 1) % L] == Z[r]:
            e += 1
        ln = (e - s) + 1
        j = r - s
        Aj = sum(D[d] for d in range(1, j + 1))
        Bl = sum(D[-d % L] for d in range(1, ln - j))
        check(all(Z[(r - d) % L] == Z[r] for d in range(1, j + 1)),
              "[C] %s r=%d: left run positions agree" % (name, r))
        check(all(Z[(r + d) % L] == Z[r] for d in range(1, ln - j)),
              "[C] %s r=%d: right run positions agree" % (name, r))
        gval = Fr(Aj + Bl, 60 ** L)
        gall = Fr(sum(D[d % L] for d in range(1, L)
                      if Z[(r - d) % L] == Z[r]), 60 ** L)
        check(gall >= gval, "[C] %s r=%d: exact G'_r >= run form" % (name, r))
        check(MARG[r] == psi0 + 2 * gall,
              "[C] %s r=%d: M_r = Psi_0 + 2 G'_r exactly" % (name, r))
        if gmin is None or gval < gmin:
            gmin = gval
        if tmin is None or gall < tmin:
            tmin = gall
    ex["G_sum_min"] = gmin
    ex["T_exact"] = tmin
    ex["psi_lb"] = psi0 + 2 * gmin
    ex["psi_exact"] = psi0 + 2 * tmin
    ex["u_lb"] = None
    check(ex["min_M"] == ex["psi_exact"],
          "[C] %s min margin = Psi_0 + 2 T_exact" % name)
    check(ex["T_exact"] >= ex["G_sum_min"],
          "[C] %s T_exact >= T_run" % name)
    check(ex["min_M"] >= ex["psi_lb"],
          "[C] %s true margin >= the run-form lower bound" % name)
    if ex["psi_lb"] > 0 and 2 * L * ex["psi_lb"] ** 2 > LN2_HI:
        for uu in range(3, 200):
            if (2 * L * (uu + 2) * ex["psi_lb"] ** 2
                    >= LN400_HI + (uu + 3) * LN2_HI):
                ex["u_lb"] = uu
                break
        check(ex["u_lb"] is not None,
              "[C] %s the run-form bound satisfies the union condition" % name)
        ex["RED_exact_by_sum"] = True
    else:
        ex["RED_exact_by_sum"] = False
    print("       T_run >= %.6f  T_exact = %.6f  Psi_0 + 2T_run >= %+.6f"
          "  (min margin %+.6f)"
          % (float(gmin), float(tmin), float(ex["psi_lb"]), float(ex["min_M"])))
print("   CRT pass %.1fs" % (time.time() - t0))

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
    ex = EXACT[name]
    ex["S_sum"] = S_sum
    ex["Phi"] = Phi
    print("   %s: S_sum = %.9f  Phi = %+.9f  (%d cached windows)"
          % (name, float(S_sum), float(Phi), len(cache)))
    # the joint-law inequality 2P_0 - P - 1/10 >= Phi (this packet)
    check(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
          "[D] %s 2P_0 - P - 1/10 >= Phi" % name)
    check(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi" % name)
    # RED: Phi > 0 plus the union condition at an explicit u >= 3
    ex["RED"] = False
    ex["u_Phi"] = None
    if Phi > 0 and 2 * L * Phi ** 2 > LN2_HI:
        for uu in range(3, 200):
            if 2 * L * (uu + 2) * Phi ** 2 >= LN400_HI + (uu + 3) * LN2_HI:
                ex["u_Phi"] = uu
                break
        check(ex["u_Phi"] is not None,
              "[D] %s Phi certificate satisfies the union condition" % name)
        ex["RED"] = bool(Phi > 0)
    check(not ex["RED"] or (Phi > 0 and ex["u_Phi"] is not None),
          "[D] %s RED membership is decided exactly" % name)
    # the away-mass lower bound for P_0 (Theorem 2.1 of this packet)
    check(ex["P0"] >= ex["P"] - (1 - P_LOC),
          "[D] %s P_0 >= P - (1 - p_loc)" % name)
    check(ex["P0"] <= ex["P"] and ex["P0"] <= P_LOC,
          "[D] %s 0 <= P_0 <= min(P, p_loc)" % name)
    check(Phi < 0, "[D] %s Phi < 0" % name)
    check(ex["psi0"] - Phi > Fr(2, 5),
          "[D] %s joint-law slack Psi_0 - Phi > 0.4" % name)
    check(ex["P"] < C_THR, "[D] %s P < c (the threshold route is open)" % name)
    check(Phi < ex["P"] - C_THR < ex["psi0"],
          "[D] %s Phi < P - c < Psi_0 (the P-threshold is the sharper bound)"
          % name)
    if name in BELOW_GATE:
        check(ex["psi0"] < 0, "[D] %s is P_0-poor (Psi_0 < 0)" % name)
        check(not ex["RED_exact"], "[D] %s not in RED_exact" % name)
    else:
        check(ex["psi0"] > 0,
              "[D] %s is not P_0-poor (Psi_0 > 0)" % name)
    # RES'' = RES' \ RED \ {P <= 1/3}  (RES' is checked structurally in [B])
    ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
    # RES''' = RES'' \ RED_exact
    ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
    check(not ex["RES3"], "[D] %s is not in RES'''" % name)
    print("       RED=%s  RES''=%s  RED_exact=%s  RES'''=%s  (u*=%s, u_lb=%s)"
          % (ex["RED"], ex["RES2"], ex["RED_exact"], ex["RES3"],
             ex["u_star"], ex["u_lb"]))

# ============================================================ [E] note and map
print("== [E] note text and gap map")
NOTE = pathlib.Path(__file__).with_name("x10-o5-res6-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[E] note x10-o5-res6-506.md exists")
check(MAP.exists(), "[E] gap map exists")
if NOTE.exists():
    _t = NOTE.read_text()
    check("O5 stays **OPEN**" in _t, "[E] note keeps O5 OPEN")
    check("verify_506_x10_o5_res6.py" in _t, "[E] note cites its verifier")
    check("RES'''" in _t, "[E] note addresses RES'''")
    for name in EXACT:
        ex = EXACT[name]
        check("%.15f" % float(ex["P"]) in _t,
              "[E] note displays the exact P of %s" % name)
        check("%.15f" % float(ex["P0"]) in _t,
              "[E] note displays the exact P_0 of %s" % name)
        check("%.6f" % float(ex["min_M"]) in _t,
              "[E] note displays the exact minimum margin of %s" % name)
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-res6-506.md" in _m, "[E] gap map cites the res6 note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[E] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
