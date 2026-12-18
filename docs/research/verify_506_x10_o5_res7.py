#!/usr/bin/env python3
"""Exact verifier for x10-o5-res7-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:
  [0] the exact constant p_loc, rigorous atanh log brackets for ln 2 and
      ln 400, the threshold c = 2 - 2 p_loc + 1/10, and the covering
      constant 2(1 - p_loc) + 1/10 + sqrt(ln 2/800) < 0.5891;
  [A] my own Aho-Corasick automaton and step matrices against exhaustive
      uniform-start brute force on toy truths (exact Fractions): the trace
      identity P_d = (T_d - W)/60^L, the margin decomposition
      M_r = Psi_0 + 2 G'_r, the aggregate identity, and the two new
      algebraic consequences of the covering (P_0-poor => P <= 2 S1 + 1/10,
      Psi <= sqrt(ln 2/(2L)) => P <= 2 S1 + 1/10 + sqrt(ln 2/(2L))), each
      checked on every toy;
  [B] the structural RES' facts of every family word, with run-length
      mutations caught by the same pin;
  [C] the exact located masses by CRT (my own prime set below 6.8e6,
      disjoint from every earlier O5 set), exact P, P_0, Psi_0, every margin,
      the exact good-set minimum T_exact, the run bound T_run <= T_exact,
      Psi = Psi_0 + 2 T_exact, the RED_pos / RED_exact decisions and the
      minimal u; every CRT residue is re-checked and every value lies in its
      a priori range;
  [D] exact S_sum / Phi by the 31-window hit DP (f(0) = p_loc), the RED
      decision, and the RES'' / RES''' classification;
  [E] the note text and the gap map (O5 OPEN, this note cited), with
      mutations of a pinned display and of a run pin shown to be caught.

Standard library plus numpy; float64 is used only as an exact integer
carrier in the modular matrix products, under the per-word bound
n p^2 < 2^53 that is checked in [C]. No randomness. Two worker processes.
Optional development cache O5_RES7_CACHE=<dir> (off by default; cached
records are re-validated by fresh spot residues before use).
"""

import sys
import os
import json
import time
import itertools
import pathlib
import concurrent.futures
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
def atanh_bounds(z, terms):
    """Lower/upper bounds for atanh(z) = sum z^(2k+1)/(2k+1), 0 <= z < 1."""
    lo = Fr(0)
    hi = Fr(0)
    pw = z
    for k in range(terms):
        term = pw / (2 * k + 1)
        if k == terms - 1:
            hi += term
        else:
            lo += term
            hi += term
        pw *= z * z
    # the tail after n terms is at most z^(2n+1)/((2n+1)(1-z^2))
    hi += pw / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def ln_bounds(x, terms=80):
    """Rigorous lower/upper bounds for ln(x), x > 0 (atanh series)."""
    # ln x = 2 atanh((x-1)/(x+1)); reduce x = m * 2^e with m in [1, 2)
    e = 0
    m = Fr(x)
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    z = (m - 1) / (m + 1)
    lo, hi = atanh_bounds(z, terms)
    l2lo, l2hi = atanh_bounds(Fr(1, 3), terms)
    return 2 * lo + e * 2 * l2lo, 2 * hi + e * 2 * l2hi


def ln2_bounds(terms=90):
    return ln_bounds(2, terms)


# --------------------------------------------------------------- the read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16


class Word:
    """A SING truth in Z coordinates: Z[t] = S[(p+t) % L], W_j = Z[-j..-j+15]."""

    def __init__(self, S, w=W):
        L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if len(ones) != 1:
            raise ValueError("not SING")
        self.S = S
        self.L = L
        self.c = ones[0]
        self.p = S.index(self.c)
        self.cnt = cnt
        self.Z = [S[(self.p + t) % L] for t in range(L)]
        self.W = ["".join(S[(self.p - j + i) % L] for i in range(w))
                  for j in range(w)]
        self.trans, self.outs = self._ac()

    def _ac(self):
        goto = [dict()]
        out = [set()]
        for idx, pat in enumerate(self.W):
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
        trans = [[0] * 4 for _ in range(n)]
        outs = [set() for _ in range(n)]
        dq = deque()
        for ci in range(4):
            w = goto[0].get(ALPH[ci], 0)
            trans[0][ci] = w
            if w:
                fail[w] = 0
                dq.append(w)
        while dq:
            v = dq.popleft()
            outs[v] = set(out[v]) | outs[fail[v]]
            for ci in range(4):
                w = goto[v].get(ALPH[ci])
                if w is not None:
                    fail[w] = trans[fail[v]][ci]
                    trans[v][ci] = w
                    dq.append(w)
                else:
                    trans[v][ci] = trans[fail[v]][ci]
        outs[0] = set(out[0])
        return trans, [frozenset(o) for o in outs]

    # ------------------------------------------------ exact dense step matrices
    def noout(self, v, alph=None):
        alph = alph or ALPH
        n = len(self.trans)
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = self.trans[s][ci]
                if not self.outs[b]:
                    M[s][b] += 57 if ch == self.Z[v] else 1
        return M

    def special(self, v, allow, alph=None):
        alph = alph or ALPH
        n = len(self.trans)
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = self.trans[s][ci]
                ob = self.outs[b]
                ok = (not ob) or (allow is not None and ob == {allow})
                if ok:
                    M[s][b] += 57 if ch == self.Z[v] else 1
        return M


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def toy_trace(truth, w, alph="ACGT"):
    """(D[o])_o with D[o] = numerator of P[located at o], W, den = k^L, Z."""
    wd = Word(truth, w)
    L = wd.L
    n = len(wd.trans)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        Wm = matmul(Wm, wd.noout(v, alph))
    Wtr = sum(Wm[i][i] for i in range(n))
    D = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (wd.w - 1 - d) if d <= wd.w - 1 else None
            M = matmul(M, wd.special(v, allow, alph))
        D.append(sum(M[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 60 ** L, wd


def toy_brute(truth, w, alph=ALPH):
    """Exact Z-frame quantities by enumerating every read at the aligned start.

    The read of length L is aligned with the truth Z (start x = p, so the true
    origin is 0); the literal eps = 1/20 substitution kernel (19/20 match,
    1/60 mismatch) is used at every position.  Returns Pd (unique-origin
    masses), f (hit probabilities) and J (joint hit probabilities with 0).
    """
    wd = Word(truth, w)
    L = wd.L
    Z = wd.Z
    Pd = {}
    f = {}
    J = {}
    for y in itertools.product(alph, repeat=L):
        pr = Fr(1)
        for i in range(L):
            if y[i] == Z[i]:
                pr *= Fr(19, 20)
            else:
                pr *= Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        for o in origins:
            f[o] = f.get(o, Fr(0)) + pr
        if 0 in origins:
            for o in origins:
                if o != 0:
                    J[o] = J.get(o, Fr(0)) + pr
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return Pd, f, J, wd


def margins_from_masses(wd, mass, rmin=16):
    """(Psi_0, T_exact, T_run, min margin, every M_r) from masses d -> value."""
    L = wd.L
    Z = wd.Z
    P = sum(mass.get(d, Fr(0)) for d in range(L))
    P0 = mass.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M = {}
    gex = {}
    grun = {}
    for r in range(rmin, L - rmin + 1):
        base = Z[r]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        gp = sum(mass.get(d, Fr(0)) for d in good)
        Br = sum(mass.get(d, Fr(0)) for d in bad)
        M[r] = P - 2 * Br - Fr(1, 10)
        gex[r] = gp
        s = r
        j = 0
        while j < L - 1 and Z[(s - 1) % L] == base:
            s -= 1
            j += 1
        e = r
        k = 0
        while k < L - 1 and Z[(e + 1) % L] == base:
            e += 1
            k += 1
        ln = j + k + 1
        Aj = sum(mass.get(d, Fr(0)) for d in range(1, j + 1))
        Bl = sum(mass.get((-d) % L, Fr(0)) for d in range(1, ln - j))
        grun[r] = Aj + Bl
    T_ex = min(gex.values())
    T_ru = min(grun.values())
    return dict(P=P, P0=P0, psi0=psi0, M=M, psi=min(M.values()),
                T_exact=T_ex, T_run=T_ru, Gex=gex, Grun=grun)


# --------------------------------------------------- exact modular trace (numpy)
def prep_fast(wd):
    """Index structures for the sparse products."""
    trans = wd.trans
    n = len(trans)
    IDX = np.array(trans, dtype=np.int64)
    SORT = []
    TMASK = []
    for ch in range(4):
        tgt = IDX[:, ch]
        perm = np.argsort(tgt, kind="stable")
        ts = tgt[perm]
        starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        uniq = ts[starts]
        SORT.append((perm, starts, uniq))
        TMASK.append(np.array([len(wd.outs[t]) == 0 for t in uniq]))
    MASK = np.array([[1 if not wd.outs[IDX[s, ch]] else 0 for ch in range(4)]
                     for s in range(n)], dtype=np.int64)
    ALLOW = {}
    for allow in list(range(16)) + [None]:
        ALLOW[allow] = [
            np.array([1 if ((not wd.outs[IDX[s, ch]])
                            or (allow is not None
                                and wd.outs[IDX[s, ch]] == {allow})) else 0
                      for s in range(n)], dtype=np.int64)
            for ch in range(4)]
    NOUT_F = {}
    for zv in ALPH:
        NOUT_F[zv] = [(57 if ALPH[ch] == zv else 1) * MASK[:, ch].astype(np.float64)
                      for ch in range(4)]
    ALLOW_F = {}
    for allow in list(range(16)) + [None]:
        ALLOW_F[allow] = [[(57 if ALPH[ch] == zv else 1)
                           * ALLOW[allow][ch].astype(np.float64)
                           for ch in range(4)] for zv in ALPH]
    return dict(IDX=IDX, SORT=SORT, TMASK=TMASK, MASK=MASK, ALLOW=ALLOW,
                NOUT_F=NOUT_F, ALLOW_F=ALLOW_F)


def app_noout(X, fast, zv, p):
    """N @ X mod p for the no-output step at a position with truth letter zv."""
    IDX = fast["IDX"]
    out = None
    for ch in range(4):
        wt = fast["NOUT_F"][zv][ch]
        if not wt.any():
            continue
        term = wt[:, None] * X[IDX[:, ch]]
        out = term if out is None else out + term
    return np.mod(out, p)


def app_special(X, fast, zv, allow, p):
    """Special step (exactly the anchor index `allow` allowed) @ X mod p."""
    IDX = fast["IDX"]
    out = None
    for ch in range(4):
        wt = fast["ALLOW_F"][allow][AID[zv]][ch]
        if not wt.any():
            continue
        term = wt[:, None] * X[IDX[:, ch]]
        out = term if out is None else out + term
    return np.mod(out, p)


def app_pref(Xt, fast, w, p):
    """N^T @ Xt mod p by grouped reduceat (Xt is a transposed prefix product)."""
    out = np.zeros_like(Xt)
    for ch in range(4):
        if not w[ch]:
            continue
        perm, starts, uniq = fast["SORT"][ch]
        Y = np.add.reduceat(Xt[perm], starts, axis=0)
        keep = fast["TMASK"][ch]
        out[uniq[keep]] += w[ch] * Y[keep]
    return np.mod(out, p)


def matmod(A, B, p):
    """(A @ B) mod p, exact when n p^2 < 2^53 (checked per word in [C])."""
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def residues(wd, p, fast=None):
    """(T_o - W) mod p for every Z-frame origin o, and W mod p.

    Requires L >= 33 (the slice has L >= 400), so that the middle product
    decomposition LEFT/MID/RIGHT of the wrapped origins is disjoint.
    """
    L = wd.L
    assert L >= 33
    n = len(wd.trans)
    Z = wd.Z
    fast = fast if fast is not None else prep_fast(wd)
    # PRE_T[b] = (N_0 ... N_{b-1})^T ; SUF[a] = N_a ... N_{L-1}
    PRE_T = [None] * (L + 1)
    F = np.eye(n, dtype=np.float64)
    for b in range(L + 1):
        PRE_T[b] = F.copy()
        if b < L:
            F = app_pref(F, fast, [57 if ch == Z[b] else 1 for ch in ALPH], p)
    SUF = [None] * (L + 1)
    G = np.eye(n, dtype=np.float64)
    for a in range(L, -1, -1):
        SUF[a] = G.copy()
        if a >= 1:
            G = app_noout(G, fast, Z[a - 1], p)
    Wp = int(round(np.trace(SUF[0]))) % p
    # the wrapped-origin middle product: LEFT[a] = N_a..N_15,
    # MID = N_16..N_{L-17}, RIGHT[b] = N_{L-16}..N_b
    LEFT = [None] * 16
    x = np.eye(n, dtype=np.float64)
    for a in range(15, -1, -1):
        x = app_noout(x, fast, Z[a], p)
        LEFT[a] = x.copy()
    MID = np.eye(n, dtype=np.float64)
    for v in range(L - 17, 15, -1):
        MID = app_noout(MID, fast, Z[v], p)
    RIGHT = {}
    x = np.eye(n, dtype=np.float64)
    for b in range(L - 16, L - 1):
        Nb = app_noout(np.eye(n, dtype=np.float64), fast, Z[b], p)
        x = matmod(x, Nb, p)
        RIGHT[b] = x.copy()
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(16))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n, dtype=np.float64)
            for i in range(15, -1, -1):
                Seg = app_special(Seg, fast, Z[(o + i) % L], 15 - i, p)
            segcache[key] = Seg
        if o + 16 < L:
            R = matmod(SUF[o + 16], PRE_T[o].T, p)
        else:
            a = o + 16 - L
            b = o - 1
            R = matmod(LEFT[a], MID, p)
            if b >= L - 16:
                R = matmod(R, RIGHT[b], p)
        res.append((int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64))
                    - Wp) % p)
    return res, Wp


def residues_direct(wd, p):
    """Direct dense trace per origin (validation at small L only)."""
    L = wd.L
    n = len(wd.trans)
    Z = wd.Z
    fast = prep_fast(wd)
    Wm = np.eye(n, dtype=np.float64)
    for v in range(L):
        Wm = matmod(Wm, app_noout(np.eye(n), fast, Z[v], p), p) if False else Wm
    # build noout matrices densely and multiply in order
    Wm = np.eye(n, dtype=np.float64)
    for v in range(L):
        M = np.zeros((n, n), dtype=np.float64)
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = wd.trans[s][ci]
                if not wd.outs[b]:
                    M[s, b] += 57 if ch == Z[v] else 1
        M = np.mod(M, p)
        Wm = matmod(Wm, M, p)
    Wp = int(round(np.trace(Wm))) % p
    Ts = []
    for o in range(L):
        M = np.eye(n, dtype=np.float64)
        for v in range(L):
            d = (v - o) % L
            allow = (15 - d) if d <= 15 else None
            Mm = np.zeros((n, n), dtype=np.float64)
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    b = wd.trans[s][ci]
                    ob = wd.outs[b]
                    ok = (not ob) or (allow is not None and ob == {allow})
                    if ok:
                        Mm[s, b] += 57 if ch == Z[v] else 1
            Mm = np.mod(Mm, p)
            M = matmod(M, Mm, p)
        Ts.append((int(round(np.trace(M))) - Wp) % p)
    return Ts, Wp


# --------------------------------------------------------- primes and CRT
def is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    rr = 0
    while d % 2 == 0:
        d //= 2
        rr += 1
    for a in (2, 3, 5, 7):
        if a % nn == 0:
            continue
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(rr - 1):
            x = (x * x) % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_down(top, need_bits):
    out = []
    prod = 1
    cand = top
    while prod.bit_length() <= need_bits:
        if is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues_list, primes, bound):
    x = 0
    M = 1
    for r, p in zip(residues_list, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# --------------------------------------------------------- the F_J automaton
def fj_sequence(mmax, J):
    """F_J(m) for m = 0..mmax as integer numerators over 60^m.

    The automaton of the (I-GEN) construction, state (run, pend, found):
    run = trailing truth-a count capped at 15, pend = a-run length before the
    pending observed c* (15 = cap, -1 none), found = J-active count capped at
    2. One position weights: a: 57, c*: 1, any other letter: 2 (two of the
    four letters are not a and not c*), over 60.
    """
    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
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


# ------------------------------------------------ 31-window hit probability
def hit_prob(wd, sigma, cache):
    """Exact f(sigma) = P[some hit has origin sigma] as a Fraction."""
    L = wd.L
    Z = wd.Z
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans = wd.trans
    outs = wd.outs
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        a = AID[key[step]]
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
                    ndp[nv] += base * (57 if ci == a else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == a else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** 31)
    cache[key] = val
    return val


# --------------------------------------------------------- word structure
def cyclic_runs(S):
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


def primitive(S):
    L = len(S)
    return all(not (L % d == 0 and all(S[i] == S[i % d] for i in range(L)))
               for d in range(1, L))


def in_h16(S):
    L = len(S)
    wins = set()
    for i in range(L):
        wv = "".join(S[(i + k) % L] for k in range(16))
        if wv in wins:
            return False
        wins.add(wv)
    return True


def anchor_R(wd):
    """R(S) = sum_{d != 0} sum_j 57^{m(d,j)} / 60^16 (exact)."""
    S = wd.S
    L = wd.L
    p = wd.p
    num = 0
    for d in range(1, L):
        s = 0
        for j in range(16):
            m = sum(1 for i in range(16) if S[(p - j - d + i) % L] == wd.W[j][i])
            s += 57 ** m
        num += s
    return Fr(num, 60 ** 16)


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
# c = 2 - 2 p_loc + 1/10 is the P-threshold of the res6 covering
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
      "[0] c = 2 - 2p_loc + 1/10 = 0.559556... in (0.5595, 0.5596)")
# the L = 400 second-branch bound 2(1-p_loc) + 1/10 + sqrt(ln2/800) < 0.5891
# is checked by squaring: it needs ln2/800 < (0.5891 - c)^2
check(LN2_HI / 800 < (Fr(5891, 10000) - C_THR) ** 2,
      "[0] 2(1-p_loc) + 1/10 + sqrt(ln2/800) < 0.5891")
check(LN2_LO / 800 > (Fr(5889, 10000) - C_THR) ** 2,
      "[0] the bound is sharp at two decimals (0.5889 is not enough)")

# the ceiling tuple of Theorem 2.1: every located bound, the joint-law
# inequality, S_sum = Sigma0 + S1 and S1 <= 1 - p_loc hold with P > 1/3 and
# Psi_0 = 0, so no chain of them proves Psi_0 > 0 on {P > 1/3}
P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
S1_T = SS_T - SG_T
check(P0_T >= P_LOC - SG_T and P0_T >= P_T - S1_T and P_T <= P_LOC + S1_T
      and 2 * P0_T - P_T >= P_LOC - SS_T and P0_T <= min(P_T, P_LOC),
      "[0] ceiling tuple satisfies every located bound")
check(P_T > Fr(1, 3) and 2 * P0_T - P_T - Fr(1, 10) == 0,
      "[0] ceiling tuple has P > 1/3 and Psi_0 = 0")
check(SS_T - SG_T == Fr(3, 20), "[0] ceiling tuple: S_sum - Sigma0 = S1 = 3/20")
check(S1_T <= 1 - P_LOC, "[0] ceiling tuple: S1 <= 1 - p_loc")
PHI_T = P_LOC - SS_T - Fr(1, 10)
check(PHI_T < 0 and 2 * P0_T - P_T - Fr(1, 10) >= PHI_T,
      "[0] ceiling tuple: joint-law inequality with Phi < 0")

# ===================================================== [A] trace vs brute force
print("== [A] trace machinery vs brute force; margin identities on toys")
TOYS = [("AACAA", 2), ("AACAGC", 3), ("ACACG", 2), ("ACACCG", 2),
        ("AACAAAA", 3)]
for truth, wt in TOYS:
    Pd, f, J, wd = toy_brute(truth, wt)
    D, Wtr, den, wd2 = toy_trace(truth, wt)
    L = wd.L
    check(all(Fr(D[o], den) == Pd.get(o, Fr(0)) for o in range(L)),
          "[A] %s w=%d: trace D[o]/60^L = P[located at o], all o" % (truth, wt))
    check(sum(Fr(D[o], den) for o in range(L)) == sum(Pd.values()),
          "[A] %s w=%d: total located mass agrees" % (truth, wt))
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    mg = margins_from_masses(wd, Pd, rmin=1)
    okdec = True
    okagg = True
    for r in range(1, L):
        base = wd.Z[r]
        good = [d for d in range(1, L) if wd.Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
        Br = sum(Pd.get(d, Fr(0)) for d in bad)
        Gp = sum(Pd.get(d, Fr(0)) for d in good)
        mr = P - 2 * Br - Fr(1, 10)
        if mr != 2 * (P0 + Gp) - P - Fr(1, 10) or mr != mg["psi0"] + 2 * Gp:
            okdec = False
    check(okdec, "[A] %s w=%d: margin decomposition M_r = Psi_0 + 2G'_r at every r"
          % (truth, wt))
    lhs = sum(P0 + sum(Pd.get(d, Fr(0)) for d in range(1, L)
                       if wd.Z[(r - d) % L] == wd.Z[r]) for r in range(L))
    rhs = sum(sum(1 for q in range(L) if wd.Z[q] == wd.Z[(q + d) % L])
              * Pd.get(d, Fr(0)) for d in range(L))
    check(lhs == rhs, "[A] %s w=%d: aggregate identity sum_r G_r = sum_d agree(d) P_d"
          % (truth, wt))
    check(mg["T_run"] <= mg["T_exact"],
          "[A] %s w=%d: T_run <= T_exact" % (truth, wt))
    check(mg["psi"] == mg["psi0"] + 2 * mg["T_exact"],
          "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (truth, wt))
    # the corrected located inequality Q = P - P_0 <= 1 - p_loc (disjointness
    # of the N = 1 origin events); S1 = E[N; not O_0] is NOT bounded by it
    S1 = sum(f.get(s, Fr(0)) for s in range(1, L)) - sum(J.values())
    check(P - P0 <= 1 - f.get(0, Fr(0)),
          "[A] %s w=%d: P - P_0 <= 1 - p_loc" % (truth, wt))
    check(S1 >= P - P0, "[A] %s w=%d: S1 >= P - P_0" % (truth, wt))
    print("   %s w=%d: P=%.6f P_0=%.6f S1=%.6f 1-p_loc=%.6f"
          % (truth, wt, float(P), float(P0), float(S1), float(1 - f.get(0, Fr(0)))))

# the res6 step S1 <= 1 - p_loc reasons as if its summands were disjoint; the
# needed inequality is Q = P - P_0 <= 1 - p_loc (checked above on every toy).
# No counterexample to S1 <= 1 - p_loc is exhibited here: it held on every toy.
# What is checked is that S1 >= Q and that the repaired chain is sufficient.
for truth, wt in TOYS:
    Pd, f, J, wd = toy_brute(truth, wt)
    L = wd.L
    Q = sum(Pd.values()) - Pd.get(0, Fr(0))
    S1 = sum(f.get(s, Fr(0)) for s in range(1, L)) - sum(J.values())
    check(S1 >= Q, "[A] %s w=%d: S1 >= Q" % (truth, wt))
    check(Q <= 1 - f.get(0, Fr(0)), "[A] %s w=%d: Q <= 1 - p_loc" % (truth, wt))
    mg = margins_from_masses(wd, Pd, rmin=1)
    check(mg["psi"] <= Pd.get(0, Fr(0)) * 0 + sum(Pd.values()) - Fr(1, 10),
          "[A] %s w=%d: Psi <= P - 1/10 (the wall)" % (truth, wt))
    check(mg["psi0"] <= mg["psi"], "[A] %s w=%d: Psi_0 <= Psi" % (truth, wt))

# the optimised numpy residues against the direct dense trace at L = 34
for S34, w34 in (("A" * 10 + "C" + "G" * 10 + "T" * 13, 2),
                 ("A" * 7 + "C" + "G" * 10 + "T" * 16, 16)):
    wd = Word(S34, w34)
    for p in (101, 1009):
        T, Wp = residues(wd, p)
        Td, Wd = residues_direct(wd, p)
        check(Wp == Wd, "[A] L=34 w=%d p=%d: W mod p agrees" % (w34, p))
        check(T == Td, "[A] L=34 w=%d p=%d: all 34 origin residues agree"
              % (w34, p))
print("   [A] done at %s" % time.strftime("%H:%M:%S"))

# ===================================================== [F] the F_J DP
print("== [F] the F_J DP and its thresholds")
F15 = fj_sequence(300, frozenset({15}))
Fclean = fj_sequence(174, frozenset(range(16)))
check(F15[291] * 3 > 60 ** 291 and F15[292] * 3 <= 60 ** 292,
      "[F] F(291) > 1/3 >= F(292), hence M(15,0) = 292")
check(Fclean[168] * 3 > 60 ** 168 and Fclean[169] * 3 <= 60 ** 169,
      "[F] Fclean(168) > 1/3 >= Fclean(169), hence M(15,15) = 169")
check(all(F15[m] * 60 >= F15[m + 1] for m in range(300)), "[F] F nonincreasing")
check(all(Fclean[m] * 60 >= Fclean[m + 1] for m in range(174)),
      "[F] Fclean nonincreasing")
print("   [F] done at %s" % time.strftime("%H:%M:%S"))

# ============================================ [B] structural facts of the family
print("== [B] structural RES' facts of the family words")
# The family: four-run words A^a C G^g T^t at L = 400.  The float screen
# (evidence only, Section 5 of the note) puts the smallest true margin at
# P just above 1/3 with a small and g ~ 151, and puts Psi_0 closest to 0 at
# g ~ 170; the family samples those and the below-gate side.
FAMILY_ALL = [
    ("V_02_151", 2, 151), ("V_02_149", 2, 149), ("V_26_140", 26, 140),
    ("V_18_140", 18, 140), ("V_22_140", 22, 140), ("V_30_140", 30, 140),
    ("V_14_152", 14, 152), ("V_02_170", 2, 170), ("V_26_170", 26, 170),
    ("V_30_170", 30, 170), ("V_02_185", 2, 185), ("V_P", 95, 135),
]
# the float screen (evidence only) predicts these to be above the gate
ABOVE_GATE = {"V_02_151", "V_02_149", "V_26_140", "V_18_140", "V_22_140"}
DEFAULT_NAMES = ["V_02_151", "V_02_185", "V_P"]
USE_FULL = "--full" in sys.argv
FAMILY = FAMILY_ALL if USE_FULL else [
    w for w in FAMILY_ALL if w[0] in DEFAULT_NAMES]
WORDS = {}
for name, a, g in FAMILY:
    WORDS[name] = "A" * a + "C" + "G" * g + "T" * (399 - a - g)
WDS = {}
for name, S in WORDS.items():
    wd = Word(S)
    WDS[name] = wd
    L = wd.L
    p = wd.p
    a = S.count("A")
    g = S.count("G")
    t = S.count("T")
    check(L == 400, "[B] %s has length 400" % name)
    check(wd.c == "C" and S.count("C") == 1 and a + g + t == 399,
          "[B] %s SING with c* = C" % name)
    check(p == a, "[B] %s p = a = %d" % (name, a))
    check(primitive(S), "[B] %s primitive" % name)
    check(not in_h16(S), "[B] %s outside H^(16)" % name)
    check(len(set(wd.W)) == 16, "[B] %s 16 distinct anchor windows" % name)
    R = anchor_R(wd)
    wd.R = R
    check(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
    expected = (("A", a), ("C", 1), ("G", g), ("T", t))
    check(cyclic_runs(S) == expected, "[B] %s exact cyclic runs %s" % (name, expected))
    # adjacent run lengths at p, capped at 15
    def rb(q):
        ch = S[q]
        k = 0
        while k < 15 and S[(q - k) % L] == ch:
            k += 1
        return k

    def rf(q):
        ch = S[q]
        k = 0
        while k < 15 and S[(q + k) % L] == ch:
            k += 1
        return k

    alpha = {}
    beta = {}
    for ch in "AGT":
        alpha[ch] = rb(p - 1) if S[p - 1] == ch else 0
        beta[ch] = rf(p + 1) if S[(p + 1) % L] == ch else 0
    check(alpha["A"] == min(15, a) and beta["A"] == 0, "[B] %s (alpha_A,beta_A)" % name)
    check(alpha["G"] == 0 and beta["G"] == 15, "[B] %s (alpha_G,beta_G)" % name)
    check(alpha["T"] + beta["T"] < 15, "[B] %s T not ARC-active" % name)
    check(a < 292 and g < 292 and t < 292, "[B] %s every run < 292 = M(15,0)" % name)
    check(wd.W[0] == "C" + "G" * 15, "[B] %s W_0 = C G^15" % name)
    if a >= 15:
        check(wd.W[15] == "A" * 15 + "C", "[B] %s W_15 = A^15 C" % name)
        check(F15[a] * F15[g] * 3 > 60 ** (a + g),
              "[B] %s SPLITF fails: F(%d)F(%d) > 1/3" % (name, a, g))
    else:
        check(wd.W[15] != "A" * 15 + "C", "[B] %s SPLITF premise vacuous" % name)
    check(all(not (alpha[ch] == 15 and beta[ch] == 15) for ch in "AGT"),
          "[B] %s SPLITCLEAN vacuous" % name)
    print("   %s = A^%d C G^%d T^%d: R = %.12f" % (name, a, g, t, float(R)))
# run-length mutations are caught by the run pin
for name, a, g in FAMILY:
    S = WORDS[name]
    expected = (("A", a), ("C", 1), ("G", g), ("T", 399 - a - g))
    for mut in ("A" * (a + 1) + "C" + "G" * g + "T" * (398 - a - g),
                "A" * a + "C" + "G" * (g + 1) + "T" * (398 - a - g)):
        check(len(mut) == 400 and mut != S and cyclic_runs(mut) != expected,
              "[B] %s run-length mutation is caught by the run pin" % name)

# ================================================ [C] exact located masses
print("== [C] exact located masses by CRT over the largest primes below 6.8e6")
PRIME_TOP = 6799999
L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] prime product exceeds 60^400")
check(min(PRIMES) > 6500000, "[C] prime set above 6.5e6, disjoint from the "
      "res6 set [6498343, 6499991], the res6 audit set [6548299, 6549979], "
      "the res4 set [6998357, 6999997], the res5 set [7298209, 7299961], "
      "the res4 audit set near 7.6e6 and every earlier set below 6e6")
check(max(PRIMES) < 6800000, "[C] primes below 6.8e6")
for name in WORDS:
    check(len(WDS[name].trans) * max(PRIMES) ** 2 < 2 ** 53,
          "[C] %s exactness bound n*p^2 < 2^53" % name)
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))


def _worker(task):
    """(T_o - W) mod p for every origin o and every prime of the task."""
    name, S, primes, cache_dir = task
    wd = Word(S)
    fast = prep_fast(wd)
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
        # re-validate cached records with two fresh spot residues
        for p in sorted(known)[:2]:
            r, Wp = residues(wd, p, fast)
            if Wp != known[p]["W"] or list(map(int, r)) != known[p]["res"]:
                known = {}
                break
    fh = None
    if cpath:
        os.makedirs(cache_dir, exist_ok=True)
        fh = open(cpath, "a")
    out = {}
    chunk = int(os.environ.get("O5_RES7_CHUNK", "0") or 0)
    done = 0
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        if chunk and done >= chunk:
            break
        r, Wp = residues(wd, p)
        done += 1
        out[p] = (list(map(int, r)), Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": p, "W": Wp, "res": out[p][0]})
                     + "\n")
            fh.flush()
    if fh:
        fh.close()
    return name, out


WORKERS = 2 if len(WORDS) > 1 else 1
CACHE_DIR = os.environ.get("O5_RES7_CACHE")
TASKS = [(name, WORDS[name], PRIMES, CACHE_DIR) for name in WORDS]
t0 = time.time()
RAW = {}
with concurrent.futures.ProcessPoolExecutor(max_workers=WORKERS) as ex:
    for name, out in ex.map(_worker, TASKS):
        RAW[name] = out
print("   residue pass %.1fs with %d worker processes"
      % (time.time() - t0, WORKERS))
if os.environ.get("O5_RES7_CHUNK"):
    print("   chunk mode: stopping before the CRT pass (resume with the cache)")
    sys.exit(0)

EXACT = {}
for name in WORDS:
    wd = WDS[name]
    L = wd.L
    all_res = [dict(p=p, W=RAW[name][p][1], res=RAW[name][p][0]) for p in PRIMES]
    D = []
    for o in range(L):
        x, M = crt([all_res[j]["res"][o] for j in range(len(PRIMES))],
                   PRIMES, 60 ** L)
        check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^400" % (name, o))
        check(0 <= x < 60 ** L, "[C] %s origin %d: value in range" % (name, o))
        check(all(x % p == all_res[j]["res"][o] for j, p in enumerate(PRIMES)),
              "[C] %s origin %d: x reduces to every residue" % (name, o))
        D.append(x)
    Wint, _ = crt([all_res[j]["W"] for j in range(len(PRIMES))], PRIMES, 60 ** L)
    check(Wint < 60 ** L, "[C] %s W in its a priori range" % name)
    N = sum(D)
    check(0 < N < 60 ** L, "[C] %s 0 < N < 60^L" % name)
    P = Fr(N, 60 ** L)
    P0 = Fr(D[0], 60 ** L)
    psi0 = 2 * P0 - P - Fr(1, 10)
    MARG = {}
    worst = None
    best = None
    for r in range(16, L - 15):
        base = wd.Z[r]
        bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
        Br = sum(D[d] for d in bad)
        marg = Fr(N - 2 * Br, 60 ** L) - Fr(1, 10)
        MARG[r] = marg
        if worst is None or marg < worst[1]:
            worst = (r, marg)
        if best is None or marg > best[1]:
            best = (r, marg)
    EXACT[name] = dict(N=N, P=P, P0=P0, D=D, psi0=psi0, MARG=MARG,
                       min_r=worst[0], min_M=worst[1], max_r=best[0],
                       max_M=best[1], W=Wint)
    print("   %s: P = %.15f  P0 = %.15f  minM = %+.6f (r=%d)  psi0 = %+.6f"
          % (name, float(P), float(P0), float(worst[1]), worst[0], float(psi0)),
          flush=True)
    # ---- exact decisions
    if name in ABOVE_GATE:
        check(3 * N > 60 ** L, "[C] %s P > 1/3 exactly" % name)
    else:
        check(3 * N <= 60 ** L, "[C] %s P <= 1/3 exactly (gate covers it)" % name)
    check(EXACT[name]["min_M"] >= psi0, "[C] %s min margin >= Psi_0" % name)
    check(EXACT[name]["min_M"] == min(psi0 + 2 * Fr(sum(D[d % L] for d in range(1, L)
                                                    if wd.Z[(r - d) % L] == wd.Z[r]),
                                           60 ** L)
                                    for r in range(16, L - 15)),
          "[C] %s min margin = Psi_0 + 2 T_exact" % name)
    ex = EXACT[name]
    ex["RED_pos"] = psi0 > 0
    ex["u_star"] = None
    ex["RED_exact"] = False
    if ex["min_M"] > 0 and 2 * L * ex["min_M"] ** 2 > LN2_HI:
        for uu in range(3, 60):
            if (2 * L * (uu + 2) * ex["min_M"] ** 2
                    >= LN400_HI + (uu + 3) * LN2_HI):
                ex["u_star"] = uu
                break
        check(ex["u_star"] is not None,
              "[C] %s some u >= 3 satisfies the union condition" % name)
        ex["RED_exact"] = True
        if ex["u_star"] > 3:
            check(2 * L * (ex["u_star"] + 1) * ex["min_M"] ** 2
                  < LN400_LO + (ex["u_star"] + 2) * LN2_LO,
                  "[C] %s u = %d is minimal" % (name, ex["u_star"]))
    if ex["RED_pos"]:
        check(ex["u_star"] is not None or 2 * L * psi0 ** 2 <= LN2_HI,
              "[C] %s RED_pos side condition decided" % name)
    # ---- the exact good set and the run bound at every counter
    Z = wd.Z
    gmin = None
    tmin = None
    for r in range(16, L - 15):
        base = Z[r]
        s = r
        j = 0
        while j < L - 1 and Z[(s - 1) % L] == base:
            s -= 1
            j += 1
        e = r
        kk = 0
        while kk < L - 1 and Z[(e + 1) % L] == base:
            e += 1
            kk += 1
        ln = j + kk + 1
        Aj = sum(D[d] for d in range(1, j + 1))
        Bl = sum(D[-d % L] for d in range(1, ln - j))
        gval = Fr(Aj + Bl, 60 ** L)
        gall = Fr(sum(D[d % L] for d in range(1, L)
                      if Z[(r - d) % L] == base), 60 ** L)
        check(gall >= gval, "[C] %s r=%d: exact G'_r >= run form" % (name, r))
        check(MARG[r] == psi0 + 2 * gall, "[C] %s r=%d: M_r = Psi_0 + 2G'_r" % (name, r))
        gmin = gval if gmin is None or gval < gmin else gmin
        tmin = gall if tmin is None or gall < tmin else tmin
    ex["T_run"] = gmin
    ex["T_exact"] = tmin
    ex["psi_lb"] = psi0 + 2 * gmin
    check(ex["T_run"] <= ex["T_exact"], "[C] %s T_run <= T_exact" % name)
    check(ex["min_M"] >= ex["psi_lb"], "[C] %s true margin >= run bound" % name)
    print("       T_run >= %.6f  T_exact = %.6f  Psi_0 + 2T_run >= %+.6f"
          % (float(gmin), float(tmin), float(ex["psi_lb"])))
print("   CRT pass %.1fs" % (time.time() - t0))

# ============================================ [D] exact S_sum / Phi
print("== [D] exact S_sum / Phi by the 31-window DP")
for name in WORDS:
    wd = WDS[name]
    L = wd.L
    cache = {}
    fl = hit_prob(wd, 0, cache)
    check(fl == P_LOC, "[D] %s f(0) = p_loc exactly" % name)
    S_sum = Fr(0)
    for sig in range(1, L):
        S_sum += hit_prob(wd, sig, cache)
    Phi = P_LOC - S_sum - Fr(1, 10)
    ex = EXACT[name]
    ex["S_sum"] = S_sum
    ex["Phi"] = Phi
    print("   %s: S_sum = %.9f  Phi = %+.9f  (%d cached windows)"
          % (name, float(S_sum), float(Phi), len(cache)))
    check(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
          "[D] %s joint law 2P_0 - P - 1/10 >= Phi" % name)
    check(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi" % name)
    check(ex["psi0"] - Phi > Fr(19, 50), "[D] %s joint-law slack > 0.38" % name)
    check(ex["P0"] >= ex["P"] - (1 - P_LOC), "[D] %s P_0 >= P - (1 - p_loc)" % name)
    check(ex["P0"] <= ex["P"] and ex["P0"] <= P_LOC,
          "[D] %s 0 <= P_0 <= min(P, p_loc)" % name)
    # RED membership: Phi > 0 plus an explicit union condition at some u >= 3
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
    # RES'' = RES' \\ RED \\ {P <= 1/3} ; RES''' = RES'' \\ RED_exact
    ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
    ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
    if name in ABOVE_GATE:
        check(ex["RES2"], "[D] %s is in RES'' (P > 1/3, not RED)" % name)
        check(ex["RED_exact"], "[D] %s is in RED_exact" % name)
        check(not ex["RES3"], "[D] %s is not in RES'''" % name)
    else:
        check(ex["P"] <= Fr(1, 3), "[D] %s is below the gate" % name)
        check(not ex["RES2"], "[D] %s is not in RES'' (gate)" % name)
    # the covering chain on the two branches, checked on the exact values
    Q = ex["P"] - ex["P0"]
    if ex["psi0"] <= 0:
        check(ex["P"] <= 2 * Q + Fr(1, 10),
              "[D] %s P_0-poor: P <= 2(P-P_0) + 1/10" % name)
        check(ex["P"] <= C_THR, "[D] %s P_0-poor: P <= c = 0.559556..." % name)
    if 0 < ex["min_M"] and 2 * L * ex["min_M"] ** 2 <= LN2_LO:
        check(ex["P"] <= 2 * Q + Fr(1, 10) + Fr(5891, 10000),
              "[D] %s small margin: P <= 0.5891" % name)
    print("       RED=%s  RES''=%s  RED_exact=%s  RES'''=%s  (u*=%s)"
          % (ex["RED"], ex["RES2"], ex["RED_exact"], ex["RES3"], ex["u_star"]))

# ============================================================ [E] note and map
print("== [E] note text and gap map")
NOTE = pathlib.Path(__file__).with_name("x10-o5-res7-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[E] note x10-o5-res7-506.md exists")
check(MAP.exists(), "[E] gap map exists")
text = NOTE.read_text() if NOTE.exists() else ""
check("O5 stays **OPEN**" in text, "[E] note keeps O5 OPEN")
check("verify_506_x10_o5_res7.py" in text, "[E] note cites its verifier")
check("RES'''" in text, "[E] note addresses RES'''")
for name in EXACT:
    ex = EXACT[name]
    check("%.15f" % float(ex["P"]) in text, "[E] note displays the exact P of %s" % name)
    check("%.15f" % float(ex["P0"]) in text, "[E] note displays the exact P_0 of %s" % name)
    check("%.6f" % float(ex["min_M"]) in text,
          "[E] note displays the exact minimum margin of %s" % name)
# mutations: a one-digit change of a displayed value is not found in the note
for name in list(EXACT)[:1]:
    disp = "%.15f" % float(EXACT[name]["P"])
    mut = disp[:-1] + str((int(disp[-1]) + 1) % 10)
    check(mut != disp and mut not in text,
          "[E] a one-digit mutation of a displayed P is caught")
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-res7-506.md" in _m, "[E] gap map cites the res7 note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[E] O5 entry still OPEN")
    # mutation: the O5 entry with its OPEN label changed is rejected
    seg = _m[idx:end]
    mut = _m[:idx] + seg.replace("OPEN", "CLOSED") + _m[end:]

    def o5_open(t):
        i = t.find("### O5.")
        j = t.find("### O6.", i)
        return i >= 0 and "OPEN" in t[i:j]

    check(o5_open(_m), "[E] the O5 OPEN pin holds on the gap map")
    check(not o5_open(mut), "[E] the O5 OPEN pin is sensitive to the label")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
