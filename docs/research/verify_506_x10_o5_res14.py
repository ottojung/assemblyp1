#!/usr/bin/env python3
"""Exact verifier for x10-o5-res14-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:
  [0] the exact constant p_loc (two ways), rigorous atanh log brackets for
      ln 2 and ln 400, c = 2 - 2 p_loc + 1/10, the s = sqrt(ln 2/800) brackets;
  [A] exact toys against exhaustive uniform-start brute force: the trace
      identity, the margin decomposition M_r = Psi_0 + 2 G'_r, the aggregate
      identity, T_run <= T_exact, Psi = Psi_0 + 2 T_exact, Q = P - P_0 <=
      1 - p_loc, S1 >= Q, the far-singleton lemma, the two-sided run bound
      min(A_m, B_m) <= G'_r, the no-hit identity of res11 Theorem 2.1, the
      spaced far-hit independence, and Hunter's tree inequality with the
      maximum-tree (MST) improvement on the exact toy pair probabilities;
  [F] the F_J DP thresholds F(291) > 1/3 >= F(292) and
      Fclean(168) > 1/3 >= Fclean(169), monotonicity;
  [B] the structural RES' facts of every family word (SING, c*, primitive,
      outside H^(16), exact cyclic runs, exact R > 3/8, ARC failure, SPLITF'
      and SPLITCLEAN'), with run-length mutations caught;
  [C] the exact located masses by CRT over the prime set below 3.1e6 (disjoint
      from every other O5 prime set on record): exact P, P_0, Psi_0, every
      margin, T_exact, T_run, Psi = Psi_0 + 2 T_exact, the RED_pos/RED_exact
      decisions, the exact characterisation RES3 = {P > 1/3, Psi <= s}, and
      Psi_0 <= Psi; every CRT residue is re-checked and every value lies in its
      a priori range;
  [D] exact S_sum / Phi by the 31-window hit DP (f(0) = p_loc), the joint-law
      inequality, the located bounds, the RED decision, the RES2/RES3
      classification, the exact J(0,sigma) for the near origins, the
      tree-improved joint-law floor P_0 >= p_loc - Sigma0 + Tree (Theorem
      2.2) with its maximum spanning tree over the exactly known pair
      probabilities, the no-hit step Q <= 1 - p_loc - P[N=0] and its covering,
      and the spaced far-hit refinements;
  [E] the note tables and prose and the O5 gap-map paragraph, pinned by exact
      parsing of the table rows and of single values (no substring tests),
      with real mutations of a pinned value, of a row, and of the OPEN label
      shown to be caught.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the modular matrix products, under the per-word bound n p^2 < 2^53 that is
checked in [C]. No randomness. Two worker processes at most. The run verifies
exactly the three words of Definition 4.1 (the packet's three-word limit).
Optional development cache O5_RES14_CACHE=<dir> (off by default; cached
records are re-validated by fresh spot residues before use),
O5_RES14_CHUNK=<k> to stop the residue pass after k new primes per word, and
--compute-only to stop before the pins. The machinery is shared with
verify_506_x10_o5_res13.py (same repository).
"""

import sys
import os
import json
import math
import time
import itertools
import pathlib
import concurrent.futures
from collections import deque
from fractions import Fraction as Fr

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)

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
        if not ones:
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


def toy_joint(truth, w, E):
    """Exact no-hit and spaced-joint quantities by exhaustive enumeration.

    Returns (P[N=0], P[N>=2 and 0 not hit], joint) with
    joint[(o0, mask)] = P(O_0 = o0 and exactly the origins of E in `mask`
    are hit), and the Word.
    """
    wd = Word(truth, w)
    L = wd.L
    Z = wd.Z
    pN0 = Fr(0)
    pN2no0 = Fr(0)
    joint = {}
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if not origins:
            pN0 += pr
        if len(origins) >= 2 and 0 not in origins:
            pN2no0 += pr
        o0 = 1 if 0 in origins else 0
        mask = 0
        for idx, e in enumerate(E):
            if e in origins:
                mask |= 1 << idx
        joint[(o0, mask)] = joint.get((o0, mask), Fr(0)) + pr
    return pN0, pN2no0, joint, wd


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


def joint_counts(wd, s):
    """Integer (both, span): P[hit at 0 AND hit at s] = both/60^span.

    s is a SIGNED offset in [-30,-1] U [1,30]; scan zpos over
    [min(0,s)-15, max(0,s)+15] (each physical position once since the span is
    < L); the window starting at w = zpos-15 just completed, so origin o is
    hit iff j = o-w is in 0..15 and in outs[nv].
    """
    L = wd.L
    trans, outs = wd.trans, wd.outs
    Zi = [AID[ch] for ch in wd.Z]
    assert s != 0 and abs(s) <= 30
    n = len(trans)
    lo = min(0, s) - 15
    hi = max(0, s) + 15
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        t = zpos % L
        a = Zi[t]
        w = zpos - 15
        ndp = [[0] * 4 for _ in range(n)]
        for v in range(n):
            Tr = trans[v]
            for mask in range(4):
                base = dp[v][mask]
                if base == 0:
                    continue
                for ci in range(4):
                    nv = Tr[ci]
                    nmask = mask
                    if not (nmask & 1):
                        j0 = 0 - w
                        if 0 <= j0 <= 15 and j0 in outs[nv]:
                            nmask |= 1
                    if not (nmask & 2):
                        js = s - w
                        if 0 <= js <= 15 and js in outs[nv]:
                            nmask |= 2
                    ndp[nv][nmask] += base * (57 if ci == a else 1)
        dp = ndp
    both = sum(dp[v][3] for v in range(n))
    return both, hi - lo + 1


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
def adj_runs(S, p):
    """Adjacent run lengths at p, capped at 15, per letter."""
    L = len(S)
    alpha, beta = {}, {}
    for ch in ALPH:
        k = 0
        while k < 15 and S[(p - 1 - k) % L] == ch:
            k += 1
        alpha[ch] = k
        k = 0
        while k < 15 and S[(p + 1 + k) % L] == ch:
            k += 1
        beta[ch] = k
    return alpha, beta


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
check(P_LOC == (Fr(19, 20) ** 16) * Fr(7, 4),
      "[0] p_loc = (19/20)^16 * 7/4 exactly (the two definitions agree)")
check(P_LOC == 16 * Fr(19, 20) ** 16 - 15 * Fr(19, 20) ** 17,
      "[0] p_loc = 16 q^16 - 15 q^17 exactly")
check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
      "[0] c = 2 - 2p_loc + 1/10 = 0.559556... in (0.5595, 0.5596)")
check(Fr(559556659718820, 10 ** 15) < C_THR < Fr(559556659718821, 10 ** 15),
      "[0] c = 0.559556659718820... (pinned at 15 decimals)")
check(LN2_HI / 800 < Fr(2944, 100000) ** 2,
      "[0] s = sqrt(ln 2/(2L)) < 0.02944 at L >= 400")


def sqrt_bracket(x, digits=25):
    """Rigorous (lo, hi) with lo <= sqrt(x) <= hi, hi - lo = 10^-digits."""
    scale = 10 ** digits
    n = (x.numerator * scale * scale) // x.denominator
    k = math.isqrt(n)
    return Fr(k, scale), Fr(k + 1, scale)


S400_LO = sqrt_bracket(LN2_LO / 800)[0]
S400_HI = sqrt_bracket(LN2_HI / 800)[1]
check(S400_LO > Fr(294352505, 10 ** 10) and S400_HI < Fr(294352506, 10 ** 10),
      "[0] s(400) = sqrt(ln 2/800) in (0.0294352505, 0.0294352506)")
check(LN2_HI / 1600 <= S400_HI ** 2,
      "[0] s(L) <= s(400) for every L >= 400 (s decreasing in L)")
CS_LO = Fr(5889919102, 10 ** 10)
CS_HI = Fr(5889919103, 10 ** 10)
check(LN2_LO / 800 > (CS_LO - C_THR) ** 2,
      "[0] c + s > 0.5889919102")
check(LN2_HI / 800 < (CS_HI - C_THR) ** 2,
      "[0] c + s < 0.5889919103")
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
    okrun = True
    for r in range(1, L):
        base = wd.Z[r]
        good = [d for d in range(1, L) if wd.Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
        Br = sum(Pd.get(d, Fr(0)) for d in bad)
        Gp = sum(Pd.get(d, Fr(0)) for d in good)
        mr = P - 2 * Br - Fr(1, 10)
        if mr != 2 * (P0 + Gp) - P - Fr(1, 10) or mr != mg["psi0"] + 2 * Gp:
            okdec = False
        # the two-sided run bound: m = floor((len-1)/2) gives
        # G'_r >= min(A_m, B_m), A_m = sum_{1..m} P_d, B_m = sum_{-m..-1} P_d
        s = r
        j = 0
        while j < L - 1 and wd.Z[(s - 1) % L] == base:
            s -= 1
            j += 1
        e = r
        k = 0
        while k < L - 1 and wd.Z[(e + 1) % L] == base:
            e += 1
            k += 1
        ln = j + k + 1
        m = (ln - 1) // 2
        Am = sum(Pd.get(d, Fr(0)) for d in range(1, m + 1))
        Bm = sum(Pd.get((-d) % L, Fr(0)) for d in range(1, m + 1))
        if not (Gp >= min(Am, Bm)):
            okrun = False
    check(okdec, "[A] %s w=%d: margin decomposition M_r = Psi_0 + 2G'_r at every r"
          % (truth, wt))
    check(okrun, "[A] %s w=%d: two-sided run bound min(A_m,B_m) <= G'_r" % (truth, wt))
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
    S1 = sum(f.get(s, Fr(0)) for s in range(1, L)) - sum(J.values())
    check(P - P0 <= 1 - f.get(0, Fr(0)),
          "[A] %s w=%d: P - P_0 <= 1 - p_loc" % (truth, wt))
    check(S1 >= P - P0, "[A] %s w=%d: S1 >= P - P_0" % (truth, wt))
    print("   %s w=%d: P=%.6f P_0=%.6f S1=%.6f 1-p_loc=%.6f"
          % (truth, wt, float(P), float(P0), float(S1), float(1 - f.get(0, Fr(0)))))

# Lemma 2.1 at toy scale: every read with no observed c* has N = 0, and the
# floor event has mass exactly (1/20)(59/60)^(L-1) by the product law.
for truth, wt in TOYS:
    wd = Word(truth, wt)
    L = wd.L
    Z = wd.Z
    mass_noc = Fr(0)
    bad = 0
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        if wd.c in y:
            continue
        mass_noc += pr
        origins = set()
        for tt in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(tt + i) % L] == pat[i] for i in range(wt)):
                    origins.add((tt + j) % L)
        if origins:
            bad += 1
    check(bad == 0, "[A] %s w=%d: every read with no observed c* has N = 0"
          % (truth, wt))
    check(mass_noc == Fr(1, 20) * Fr(59, 60) ** (L - 1),
          "[A] %s w=%d: P[no observed c*] = (1/20)(59/60)^(L-1)" % (truth, wt))
    Pdt, ft, Jt, wdt = toy_brute(truth, wt)
    check(sum(Pdt.values()) >= mass_noc,
          "[A] %s w=%d: P[N=0] >= P[no observed c*]" % (truth, wt))

# far-singleton lemma on toys
for truth, wt in [("AACAG", 2), ("AACAGA", 2), ("AACAAG", 2), ("ACAGT", 2)]:
    Pd, f, J, wd = toy_brute(truth, wt)
    L = wd.L
    cnt = {}
    for ch in truth:
        cnt[ch] = cnt.get(ch, 0) + 1
    p = wd.p
    far = [q for q in range(L) if cnt[truth[q]] == 1 and q != p
           and min((q - p) % L, (p - q) % L) >= wt]
    check(bool(far), "[A] %s w=%d: the far-singleton premise is nonempty"
          % (truth, wt))
    mg = margins_from_masses(wd, Pd, rmin=wt)
    if far:
        check(mg["T_exact"] == 0,
              "[A] %s w=%d: far singleton gives T_exact = 0" % (truth, wt))
        check(mg["psi"] == mg["psi0"],
              "[A] %s w=%d: far singleton gives Psi = Psi_0" % (truth, wt))

# RED_exact equivalence: some u >= 3 satisfies the union condition iff
# A = 2L Psi^2 > ln 2 (the exact threshold (I-NEXT-U) at X = Psi)
for truth, wt in TOYS:
    Pd, f, J, wd = toy_brute(truth, wt)
    L = wd.L
    mg = margins_from_masses(wd, Pd, rmin=1)
    X = mg["psi"]
    A = 2 * L * X * X
    if A > LN2_HI:
        check(any(2 * L * (u + 2) * X * X >= LN400_HI + (u + 3) * LN2_HI
                  for u in range(3, 4000)),
              "[A] %s w=%d: A > ln2 gives an admissible u" % (truth, wt))
    if A < LN2_LO:
        check(not any(2 * L * (u + 2) * X * X >= LN400_LO + (u + 3) * LN2_LO
                      for u in range(3, 4000)),
              "[A] %s w=%d: A < ln2 gives no admissible u" % (truth, wt))
# Theorem 2.1 at toy scale: Q = 1 - p_loc - P[N=0] - P[N>=2, 0 not hit].
# Theorem 2.2 at toy scale: spaced far-hit independence with the toy spacing
# 2w-1 and |e| >= 2w-1 (w = 2: E = (3,6) at L = 8).
for truth, wt, E in [("AACAAAAAG", 2, (3, 6))]:
    Pd, f, J, wd = toy_brute(truth, wt)
    L = wd.L
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    ploc = f.get(0, Fr(0))
    pN0, pN2no0, joint, wd = toy_joint(truth, wt, E)
    Q = P - P0
    check(Q == 1 - ploc - pN0 - pN2no0,
          "[A] %s: no-hit identity Q = 1 - p_loc - P[N=0] - P[N>=2, 0 not hit]"
          % truth)
    check(Q <= 1 - ploc - pN0, "[A] %s: no-hit step Q <= 1 - p_loc - P[N=0]"
          % truth)
    fE = [f.get(e, Fr(0)) for e in E]
    check(joint.get((1, 3), Fr(0)) == ploc * fE[0] * fE[1],
          "[A] %s: P(O_0 cap H_3 cap H_6) = p_loc f(3) f(6)" % truth)
    check(joint.get((0, 3), Fr(0)) == (1 - ploc) * fE[0] * fE[1],
          "[A] %s: P(O_0^c cap H_3 cap H_6) = (1-p_loc) f(3) f(6)" % truth)
    check(joint.get((1, 0), Fr(0)) == ploc * (1 - fE[0]) * (1 - fE[1]),
          "[A] %s: P(O_0 cap no hit in E) = p_loc prod (1-f)" % truth)
    check(P0 <= joint.get((1, 0), Fr(0)),
          "[A] %s: P_0 <= p_loc prod (1-f)" % truth)
    check(P <= ploc * (1 - fE[0]) * (1 - fE[1]) + 1 - ploc,
          "[A] %s: P <= p_loc prod (1-f) + 1 - p_loc" % truth)
    ple2 = sum(v for (o, m), v in joint.items() if bin(m).count("1") >= 2)
    ple1 = sum(v for (o, m), v in joint.items() if bin(m).count("1") <= 1)
    check(ple1 + ple2 == 1, "[A] %s: P(<=1 in E) + P(>=2 in E) = 1" % truth)
    check(pN2no0 >= (1 - ploc) * ple2,
          "[A] %s: P[N>=2, 0 not hit] >= (1-p_loc) P(>=2 in E)" % truth)
print("   [A] done at %s" % time.strftime("%H:%M:%S"))

# Hunter's tree inequality and the MST improvement at toy scale: the events
# A_sigma = O_0 cap H_sigma for every nonzero origin, every pair probability
# and the union by exhaustive enumeration, then the inequality for EVERY
# spanning tree of the toy and for the maximum tree.
for truth, wt in [("AACAG", 2), ("AACAGC", 3)]:
    wd = Word(truth, wt)
    L = wd.L
    PA, PP, PU = {}, {}, Fr(0)
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == wd.Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(wt)):
                    origins.add((t + j) % L)
        if 0 not in origins:
            continue
        sig = sorted(s for s in origins if s != 0)
        if not sig:
            continue
        PU += pr
        for a in sig:
            PA[a] = PA.get(a, Fr(0)) + pr
        for ia in range(len(sig)):
            for ib in range(ia + 1, len(sig)):
                key = (sig[ia], sig[ib])
                PP[key] = PP.get(key, Fr(0)) + pr
    nodes = sorted(PA)
    edges = [(a, b) for a in nodes for b in nodes if a < b]
    trees = []
    for comb in itertools.combinations(edges, len(nodes) - 1):
        par = {v: v for v in nodes}

        def find(v):
            while par[v] != v:
                v = par[v]
            return v
        ok = True
        for a, b in comb:
            ra, rb = find(a), find(b)
            if ra == rb:
                ok = False
                break
            par[ra] = rb
        if ok and len({find(v) for v in nodes}) == 1:
            trees.append(comb)
    check(len(trees) == len(nodes) ** (len(nodes) - 2),
          "[A] %s w=%d: %d spanning trees of the %d events"
          % (truth, wt, len(trees), len(nodes)))
    all_ok = all(PU <= sum(PA.values()) - sum(PP.get(e, Fr(0)) for e in tr)
                 for tr in trees)
    check(all_ok, "[A] %s w=%d: Hunter's bound for every spanning tree"
          % (truth, wt))
    mst = max(sum(PP.get(e, Fr(0)) for e in tr) for tr in trees)
    check(PU <= sum(PA.values()) - mst,
          "[A] %s w=%d: Hunter with the maximum tree" % (truth, wt))
    # the union bound is the no-tree case, and the tree strictly improves it
    check(PU <= sum(PA.values()), "[A] %s w=%d: plain union bound" % (truth, wt))
    check(mst >= 0, "[A] %s w=%d: the maximum tree weight is nonnegative"
          % (truth, wt))
    if any(PP.values()):
        check(PU < sum(PA.values()),
              "[A] %s w=%d: overlapping events make the union bound loose"
              % (truth, wt))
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
# ============================================ [B] structural RES' facts of the family words
print("== [B] structural RES' facts of the family words")
# The family stresses the frontier of the remaining band 1/3 < P <= c+s on
# three different statistics: the five-run word F5_02_151_120_16 has the
# smallest screened true margin among above-gate words found by the packet's
# float screen; F_03_151 is the four-run boundary shape A^a C G^g T^t at the
# recorded frontier g = 151; Q_16_120 has the largest screened Q = P - P_0
# above the gate (the RES''' selection criterion Q > (7/30-s)/2).  The packet
# allows at most three exact words, so the family is exactly these three.
FAMILY = [
    ("F5_02_151_120_16",
     "A" * 2 + "C" + "G" * 151 + "T" * 120 + "G" * 16 + "T" * 110),
    ("F_03_151", "A" * 3 + "C" + "G" * 151 + "T" * 245),
    ("Q_16_120", "A" * 16 + "C" + "G" * 120 + "T" * 263),
]
LEN_PIN = {name: 400 for name, _ in FAMILY}
RUN_PIN = {
    "F5_02_151_120_16": (("A", 2), ("C", 1), ("G", 151), ("T", 120), ("G", 16),
                        ("T", 110)),
    "F_03_151": (("A", 3), ("C", 1), ("G", 151), ("T", 245)),
    "Q_16_120": (("A", 16), ("C", 1), ("G", 120), ("T", 263)),
}
WORDS = dict(FAMILY)


WDS = {}
RES_STRUCT = {}
for name, S in WORDS.items():
    wd = Word(S)
    WDS[name] = wd
    L = wd.L
    p = wd.p
    check(L == LEN_PIN[name], "[B] %s has length %d" % (name, LEN_PIN[name]))
    check(wd.c == "C" and S.count("C") == 1,
          "[B] %s SING with c* = C (least singleton)" % name)
    check(p == S.index("C"), "[B] %s p = index of C = %d" % (name, p))
    check(primitive(S), "[B] %s primitive" % name)
    check(not in_h16(S), "[B] %s outside H^(16)" % name)
    check(len(set(wd.W)) == 16, "[B] %s 16 distinct anchor windows" % name)
    R = anchor_R(wd)
    wd.R = R
    check(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
    check(cyclic_runs(S) == RUN_PIN[name],
          "[B] %s exact cyclic runs %s" % (name, RUN_PIN[name]))
    alpha, beta = adj_runs(S, p)
    runs = cyclic_runs(S)
    active = [a for a in ALPH if a != wd.c and alpha[a] + beta[a] >= 15]
    for a in active:
        check(all(rl < 169 for ch, rl in runs if ch == a),
              "[B] %s ARC fails: every %s-run < 169 <= M(alpha,beta)" % (name, a))
    pairs = 0
    for a1 in ALPH:
        for a2 in ALPH:
            if a1 == wd.c or a2 == wd.c:
                continue
            if alpha[a1] < 15 or beta[a2] < 15:
                continue
            pairs += 1
            t1, t2 = S.count(a1), S.count(a2)
            check(F15[t1] * F15[t2] * 3 > 60 ** (t1 + t2),
                  "[B] %s SPLITF' fails for (%s,%s): F(%d)F(%d) > 1/3"
                  % (name, a1, a2, t1, t2))
    clean = 0
    for a in ALPH:
        if a == wd.c or not (alpha[a] == 15 and beta[a] == 15):
            continue
        clean += 1
        tot = S.count(a)
        for l1 in range(1, tot):
            check(Fclean[l1] * Fclean[tot - l1] * 3 > 60 ** tot,
                  "[B] %s SPLITCLEAN' fails at (%d,%d) of %s"
                  % (name, l1, tot - l1, a))
    RES_STRUCT[name] = dict(R=R, pairs=pairs, clean=clean)
    print("   %s: R = %.12f  SPLITF' pairs %d  SPLITCLEAN' letters %d"
          % (name, float(R), pairs, clean))
for name, S in WORDS.items():
    expected = RUN_PIN[name]
    runs = list(expected)
    big = max(range(len(runs)), key=lambda i: runs[i][1])
    small = min((i for i in range(len(runs)) if i != big and runs[i][1] >= 2),
                key=lambda i: runs[i][1])
    mut = list(runs)
    mut[big] = (mut[big][0], mut[big][1] + 1)
    mut[small] = (mut[small][0], mut[small][1] - 1)
    check(tuple(mut) != expected and all(r[1] >= 1 for r in mut)
          and cyclic_runs(S) != tuple(mut),
          "[B] %s run-length mutation %s is caught by the run pin"
          % (name, tuple(mut)))

# ================================================ [C] exact located masses
print("== [C] exact located masses by CRT over my own prime set below 2.9e6")
PRIME_TOP = 2899999
MAX_L = max(wd.L for wd in WDS.values())
NEED_BITS = (60 ** MAX_L).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** MAX_L, "[C] prime product exceeds 60^400")
check(min(PRIMES) > 2890000 and max(PRIMES) < 2900000,
      "[C] prime set in [2.89e6, 2.9e6]")
check(max(PRIMES) < 2900000,
      "[C] prime set below 2.9e6, disjoint from every other O5 prime set on "
      "record (the nearest is res13's audit set [2998313, 2999999])")
check(min(PRIMES) == 2898503 and max(PRIMES) == 2899997,
      "[C] the prime set is exactly [%d, %d]" % (min(PRIMES), max(PRIMES)))
check(PMOD.bit_length() == 2383, "[C] the prime product has exactly 2383 bits")
for name in WORDS:
    check(len(WDS[name].trans) * max(PRIMES) ** 2 < 2 ** 53,
          "[C] %s exactness bound n*p^2 < 2^53" % name)
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))

# validate the optimised modular trace against the direct dense trace at L=33
TOY_TRACE = "AAC" + "G" * 15 + "T" * 15
wd_toy = Word(TOY_TRACE)
check(len(wd_toy.trans) * max(PRIMES) ** 2 < 2 ** 53,
      "[C] toy L=33 exactness bound n*p^2 < 2^53")
for p_toy in (int(min(PRIMES)), int(max(PRIMES))):
    r_fast, W_fast = residues(wd_toy, p_toy)
    r_dir, W_dir = residues_direct(wd_toy, p_toy)
    check(r_fast == r_dir and W_fast == W_dir,
          "[C] toy L=33: optimised trace == direct dense trace mod %d" % p_toy)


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
    chunk = int(os.environ.get("O5_RES14_CHUNK", "0") or 0)
    done = 0
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        if chunk and done >= chunk:
            break
        r, Wp = residues(wd, p, fast)
        done += 1
        out[p] = (list(map(int, r)), Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": p, "W": Wp, "res": out[p][0]})
                     + "\n")
            fh.flush()
    if fh:
        fh.close()
    return name, out


WORKERS = 2
CACHE_DIR = os.environ.get("O5_RES14_CACHE")
TASKS = [(name, WORDS[name], PRIMES, CACHE_DIR) for name in WORDS]
t0 = time.time()
RAW = {}
with concurrent.futures.ProcessPoolExecutor(max_workers=WORKERS) as ex:
    for name, out in ex.map(_worker, TASKS):
        RAW[name] = out
print("   residue pass %.1fs with %d worker processes"
      % (time.time() - t0, WORKERS))
missing = [name for name in WORDS if len(RAW[name]) < len(PRIMES)]
if os.environ.get("O5_RES14_CHUNK") or missing:
    print("   chunk mode or incomplete residue pass: stopping before the CRT "
          "pass (resume with the cache)")
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    sys.exit(0 if not FAILS else 1)

EXACT = {}
for name in WORDS:
    wd = WDS[name]
    L = wd.L
    all_res = [dict(p=p, W=RAW[name][p][1], res=RAW[name][p][0]) for p in PRIMES]
    D = []
    for o in range(L):
        x, M = crt([all_res[j]["res"][o] for j in range(len(PRIMES))],
                   PRIMES, 60 ** L)
        check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^%d"
              % (name, o, L))
        check(0 <= x < 60 ** L, "[C] %s origin %d: value in range" % (name, o))
        check(all(x % p == all_res[j]["res"][o] for j, p in enumerate(PRIMES)),
              "[C] %s origin %d: x reduces to every residue" % (name, o))
        D.append(x)
    Wint, _ = crt([all_res[j]["W"] for j in range(len(PRIMES))], PRIMES, 60 ** L)
    check(Wint < 60 ** L, "[C] %s W in its a priori range" % name)
    N = sum(D)
    check(0 < N < 60 ** L, "[C] %s 0 < N < 60^L" % name)
    check(Wint + N <= 60 ** L, "[C] %s P[N=0] + P[N=1] <= 1" % name)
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
    ex = EXACT[name]
    ex["above_gate"] = 3 * N > 60 ** L
    check(ex["min_M"] >= psi0, "[C] %s min margin >= Psi_0" % name)
    check(ex["min_M"] == min(psi0 + 2 * Fr(sum(D[d % L] for d in range(1, L)
                                                    if wd.Z[(r - d) % L] == wd.Z[r]),
                                           60 ** L)
                                    for r in range(16, L - 15)),
          "[C] %s min margin = Psi_0 + 2 T_exact" % name)
    ex["RED_pos"] = psi0 > 0
    A2 = 2 * L * ex["min_M"] ** 2
    ex["u_star"] = None
    if ex["min_M"] > 0 and A2 > LN2_HI:
        # RED_exact (Theorem 2.1 of res8): the union condition is
        # u (A - ln 2) >= ln L + 3 ln 2 - 2A, so the minimal admissible u
        # (>= 3) is found exactly, and it really is the minimum:
        uu = 3
        while (uu < 10 ** 6 and 2 * L * (uu + 2) * ex["min_M"] ** 2
               < LN400_HI + (uu + 3) * LN2_HI):
            uu += 1
        ex["u_star"] = uu
        check(uu < 10 ** 6, "[C] %s the minimal admissible u is below 10^6" % name)
        check(2 * L * (uu + 2) * ex["min_M"] ** 2
              >= LN400_HI + (uu + 3) * LN2_HI,
              "[C] %s u* = %d satisfies the union condition" % (name, uu))
        if uu > 3:
            check(2 * L * (uu + 1) * ex["min_M"] ** 2
                  < LN400_LO + (uu + 2) * LN2_LO,
                  "[C] %s u* = %d is minimal (u*-1 fails)" % (name, uu))
    ex["RED_exact"] = ex["u_star"] is not None
    if A2 > LN2_HI:
        check(ex["RED_exact"], "[C] %s 2L Psi^2 > ln2 implies RED_exact" % name)
    if A2 < LN2_LO:
        check(not ex["RED_exact"],
              "[C] %s 2L Psi^2 < ln2 implies not RED_exact" % name)
        # and then the union condition fails for every u >= 0 by the algebra:
        # u (A - ln 2) < 0 < ln L + 3 ln 2 - 2A
        check(ex["min_M"] <= 0 or (A2 - LN2_LO < 0
                                   and LN400_LO + 3 * LN2_LO - 2 * A2 > 0),
              "[C] %s A < ln2: no u >= 0 satisfies the union condition" % name)
    if ex["RED_pos"]:
        check(ex["RED_exact"] or 2 * L * psi0 ** 2 <= LN2_HI,
              "[C] %s RED_pos side condition decided" % name)
    ex["far_singleton"] = any(
        wd.cnt[wd.S[q]] == 1 and q != wd.p
        and min((q - wd.p) % L, (wd.p - q) % L) >= 16 for q in range(L))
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
        check(MARG[r] == psi0 + 2 * gall, "[C] %s r=%d: M_r = Psi_0 + 2G'_r"
              % (name, r))
        gmin = gval if gmin is None or gval < gmin else gmin
        tmin = gall if tmin is None or gall < tmin else tmin
    ex["T_run"] = gmin
    ex["T_exact"] = tmin
    ex["psi_lb"] = psi0 + 2 * gmin
    if ex["far_singleton"]:
        check(ex["T_exact"] == 0, "[C] %s far singleton => T_exact = 0" % name)
        check(ex["min_M"] == psi0, "[C] %s far singleton => Psi = Psi_0" % name)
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
    check(ex["P0"] >= ex["P"] - (1 - P_LOC),
          "[D] %s P_0 >= P - (1 - p_loc)" % name)
    check(ex["P0"] <= ex["P"] and ex["P0"] <= P_LOC,
          "[D] %s 0 <= P_0 <= min(P, p_loc)" % name)
    ex["RED"] = False
    ex["u_Phi"] = None
    if Phi > 0 and 2 * L * Phi ** 2 > LN2_HI:
        uu = 3
        while (uu < 10 ** 6 and 2 * L * (uu + 2) * Phi ** 2
               < LN400_HI + (uu + 3) * LN2_HI):
            uu += 1
        ex["u_Phi"] = uu
        check(uu < 10 ** 6 and 2 * L * (uu + 2) * Phi ** 2
              >= LN400_HI + (uu + 3) * LN2_HI,
              "[D] %s Phi certificate satisfies the union condition at %d"
              % (name, uu))
        ex["RED"] = True
    if Phi > 0 and 2 * L * Phi ** 2 < LN2_LO:
        check(not ex["RED"], "[D] %s Phi > 0 but 2L Phi^2 < ln2: not RED" % name)
    check(not ex["RED"] or (Phi > 0 and ex["u_Phi"] is not None),
          "[D] %s RED membership is decided exactly" % name)
    ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
    ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
    if 2 * L * ex["min_M"] ** 2 < LN2_LO:
        check(ex["RES3"] == (ex["P"] > Fr(1, 3)),
              "[D] %s 2L Psi^2 < ln2: RES3 iff P > 1/3" % name)
    if 2 * L * ex["min_M"] ** 2 > LN2_HI:
        check(not ex["RES3"], "[D] %s 2L Psi^2 > ln2: not RES3" % name)
    if ex["RES3"]:
        check(2 * L * ex["psi0"] ** 2 <= LN2_HI, "[D] %s RES3 => Psi_0 <= s" % name)
        check(ex["P"] <= Fr(5891, 10000), "[D] %s RES3 => P <= 0.5891" % name)
        check(ex["P0"] <= Fr(3593, 10000), "[D] %s RES3 => P_0 <= 0.3593" % name)
    Q = ex["P"] - ex["P0"]
    check(Q <= 1 - P_LOC, "[D] %s Q = P - P_0 <= 1 - p_loc" % name)
    if ex["psi0"] <= 0:
        check(ex["P"] <= 2 * Q + Fr(1, 10),
              "[D] %s P_0-poor: P <= 2(P-P_0) + 1/10" % name)
        check(ex["P"] <= C_THR, "[D] %s P_0-poor: P <= c = 0.559556..." % name)
    if 0 < ex["min_M"] and 2 * L * ex["min_M"] ** 2 <= LN2_LO:
        check(ex["P"] <= 2 * Q + Fr(1, 10) + Fr(5891, 10000),
              "[D] %s small margin: P <= 0.5891" % name)
    # Sigma0 = sum_{sigma != 0} J(0,sigma) = J_near + p_loc S_far (disjoint far
    # windows), and S1 = S_sum - Sigma0; the joint-law P_0 floor p_loc - Sigma0.
    J_near = Fr(0)
    Jn = {}
    for sig in range(1, 31):
        for ss in (sig, -sig):
            both, span = joint_counts(wd, ss)
            Jn[ss] = Fr(both, 60 ** span)
            J_near += Jn[ss]
    S_far = sum(hit_prob(wd, sig, cache) for sig in range(31, L - 30))
    Sigma0 = J_near + P_LOC * S_far
    ex["Sigma0"] = Sigma0
    ex["S1"] = S_sum - Sigma0
    check(Sigma0 == sum(hit_prob(wd, 0, cache) * hit_prob(wd, sig, cache)
                        for sig in range(31, L - 30)) + J_near,
          "[D] %s Sigma0 = J_near + p_loc S_far exactly" % name)
    check(ex["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % name)
    check(ex["S1"] >= ex["P"] - ex["P0"], "[D] %s S1 >= Q = P - P_0" % name)
    check(ex["psi0"] >= ex["P"] - C_THR,
          "[D] %s Route-A floor Psi_0 >= P - c" % name)
    check(ex["min_M"] >= ex["P"] - C_THR, "[D] %s Psi >= P - c" % name)
    # Proposition 2.2: the four floors, each at most Psi_0 on the word
    floors = {
        "P-c": ex["P"] - C_THR,
        "Phi": Phi,
        "Sigma0": 2 * (P_LOC - Sigma0) - ex["P"] - Fr(1, 10),
        "S1": ex["P"] - 2 * ex["S1"] - Fr(1, 10),
    }
    check(ex["psi0"] >= max(floors.values()),
          "[D] %s Psi_0 >= every floor of Proposition 2.2" % name)
    check(ex["min_M"] >= max(floors.values()),
          "[D] %s Psi >= every floor of Proposition 2.2" % name)
    ex["floors"] = floors
    ex["best_floor"] = max(floors.values())
    if ex["RES3"]:
        check(ex["P"] <= 2 * Q + Fr(1, 10) + Fr(5891, 10000),
              "[D] %s RES3: P <= 2Q + 1/10 + 0.5891" % name)
    # ---- the no-hit step of Theorem 2.1: Q = 1 - p_loc - P[N=0]
    #      - P[N>=2, 0 not hit] <= 1 - p_loc - P[N=0]
    Wm = ex["W"]
    pn0 = Fr(Wm, 60 ** L)
    check(0 <= pn0 <= 1, "[D] %s no-hit mass P[N=0] = W/60^L in [0,1]" % name)
    check(Q <= 1 - P_LOC - pn0,
          "[D] %s no-hit step Q <= 1 - p_loc - P[N=0]" % name)
    check(1 - P_LOC - pn0 <= 1 - P_LOC,
          "[D] %s the no-hit step is at least the merged Q bound" % name)
    check(ex["P0"] >= ex["P"] - (1 - P_LOC - pn0),
          "[D] %s no-hit step P_0 >= P - (1 - p_loc - P[N=0])" % name)
    check(pn0 <= 1 - P_LOC - Q,
          "[D] %s P[N=0] <= 1 - p_loc - Q (the P[N>=2, O_0^c] mass is >= 0)" % name)
    # ---- the spaced far-hit ceiling of Theorem 2.2: choose a 32-spaced E
    #      maximizing sum f(e) by an exact DP over the cyclic positions
    #      31..L-31, then check every ceiling.
    flist = {sig: hit_prob(wd, sig, cache) for sig in range(1, L)}
    cand = [e for e in range(31, L - 30)]
    # exact DP on the line 31..L-31 with spacing 31 maximizing sum f(e);
    # the cyclic wrap (L-31 to 31) is 62 apart, so the linear spacing is the
    # cyclic one on this range.
    n = len(cand)
    dpv = [Fr(0)] * (n + 1)
    dptake = [False] * (n + 1)
    nxt = [n] * n
    for i in range(n - 1, -1, -1):
        skip = dpv[i + 1]
        j = i + 1
        while j < n and cand[j] - cand[i] < 31:
            j += 1
        nxt[i] = j
        take = flist[cand[i]] + dpv[j]
        if take >= skip:
            dpv[i] = take
            dptake[i] = True
        else:
            dpv[i] = skip
    E = []
    i = 0
    while i < n:
        if dptake[i]:
            E.append(cand[i])
            i = nxt[i]
        else:
            i += 1
    check(all(min((e - e2) % L, (e2 - e) % L) >= 31 for e in E for e2 in E
              if e != e2), "[D] %s the spaced set E is 32-separated" % name)
    check(all(31 <= abs(e) <= L - 31 for e in E),
          "[D] %s every e in E lies outside [-30,30]" % name)
    F_E = sum(flist[e] for e in E)
    fmax = max(flist.values())
    check(fmax < Fr(9, 1000), "[D] %s max_{e != 0} f(e) < 0.009" % name)
    ex["fmax"] = fmax
    # ---- the tree-improved joint-law floor (Hunter's inequality, Theorem 2.2):
    #      P_0 = p_loc - P[O_0, N >= 2] and P[O_0, N >= 2] = P(union_{s != 0} A_s)
    #      <= Sigma0 - Tree, where Tree is the maximum over spanning trees of the
    #      nonzero origins whose every edge {a,b} satisfies the cyclic spacing
    #      >= 31 (so that P(A_a cap A_b) is exactly known: J(0,a) f(b) for a
    #      near, b far; p_loc f(a) f(b) for both far); near-near edges are not
    #      exactly known and are not used.
    near_set = set(range(1, 31)) | set(range(L - 30, L))
    nodes = list(range(1, L))

    def wgt(a, b):
        ca = min((a - b) % L, (b - a) % L)
        if a in near_set and b in near_set:
            return None
        if a in near_set or b in near_set:
            nn, ff = (a, b) if a in near_set else (b, a)
            nrep = nn if nn <= 30 else nn - L
            return Jn[nrep] * flist[ff] if ca >= 31 else None
        return P_LOC * flist[a] * flist[b] if ca >= 31 else None

    nn_ = len(nodes)
    intree = [False] * nn_
    bestw = [None] * nn_
    bestp = [None] * nn_
    intree[0] = True
    for ii in range(1, nn_):
        bestw[ii] = wgt(nodes[0], nodes[ii])
        bestp[ii] = 0 if bestw[ii] is not None else None
    Tree = Fr(0)
    used_edges = []
    for _ in range(nn_ - 1):
        cand_i = [ii for ii in range(nn_) if not intree[ii] and bestw[ii] is not None]
        check(bool(cand_i), "[D] %s the allowed-edge graph is connected" % name)
        ii = max(cand_i, key=lambda t: bestw[t])
        intree[ii] = True
        Tree += bestw[ii]
        used_edges.append((nodes[bestp[ii]], nodes[ii], bestw[ii]))
        for jj in range(nn_):
            if intree[jj]:
                continue
            wv = wgt(nodes[ii], nodes[jj])
            if wv is not None and (bestw[jj] is None or wv > bestw[jj]):
                bestw[jj] = wv
                bestp[jj] = ii
    ex["Tree"] = Tree
    for a, b, wv in used_edges:
        check(wv == wgt(a, b),
              "[D] %s tree edge (%d,%d) has its exact weight" % (name, a, b))
    check(all(min((a - b) % L, (b - a) % L) >= 31 for a, b, _ in used_edges),
          "[D] %s every tree edge is 31-spaced" % name)
    floor_new = P_LOC - Sigma0 + Tree
    ex["floor_new"] = floor_new
    check(ex["P0"] >= floor_new, "[D] %s P_0 >= p_loc - Sigma0 + Tree" % name)
    check(floor_new > P_LOC - Sigma0,
          "[D] %s the tree strictly improves the floor" % name)
    check(P_LOC - ex["P0"] <= Sigma0 - Tree,
          "[D] %s P[O_0, N>=2] = p_loc - P_0 <= Sigma0 - Tree" % name)
    jstar = max(Jn.values())
    jsig = max(Jn, key=lambda t: Jn[t])
    far_spaced = [sg for sg in range(31, L - 30)
                  if min((sg - jsig) % L, (jsig - sg) % L) >= 31]
    check(Tree >= jstar * sum(flist[sg] for sg in far_spaced),
          "[D] %s Tree >= max_near J(0,s) * sum_{far spaced} f" % name)
    check(floor_new < (ex["P"] + Fr(1, 10) + S400_HI) / 2,
          "[D] %s the floor stays below the RES3 ceiling (P+1/10+s)/2" % name)
    print("       Tree = %.9f  floor = %.9f (was %.9f)  P_0 = %.9f"
          % (float(Tree), float(floor_new), float(P_LOC - Sigma0),
             float(ex["P0"])))
    prod = Fr(1)
    for e in E:
        prod *= (1 - flist[e])
    p_le1 = prod + sum(flist[e] * prod / (1 - flist[e]) for e in E)
    q_new = (1 - P_LOC) * p_le1
    check(Q <= q_new, "[D] %s spaced Q bound Q <= (1-p_loc) P(<=1 in E)" % name)
    check(ex["P0"] <= P_LOC * prod,
          "[D] %s spaced P_0 ceiling P_0 <= p_loc prod(1-f)" % name)
    check(ex["P"] <= P_LOC * prod + 1 - P_LOC,
          "[D] %s spaced P ceiling P <= p_loc prod(1-f) + 1 - p_loc" % name)
    if ex["RES3"]:
        check(prod >= (ex["P"] - 1 + P_LOC) / P_LOC,
              "[D] %s RES3 necessary condition prod(1-f) >= "
              "(P-1+p_loc)/p_loc" % name)
        check(ex["P"] <= 2 * q_new + Fr(1, 10) + Fr(5891, 10000),
              "[D] %s RES3: P <= 2q_new + 1/10 + s" % name)
    ex["pn0"] = pn0
    ex["E"] = E
    ex["F_E"] = F_E
    ex["prod"] = prod
    ex["p_le1"] = p_le1
    ex["q_new"] = q_new
    ex["cover_no_hit"] = 2 * (1 - P_LOC - pn0) + Fr(1, 10) + Fr(294352506, 10 ** 10)
    ex["cover_spaced"] = 2 * q_new + Fr(1, 10) + Fr(294352506, 10 ** 10)
    print("       P[N=0] = %.6f  |E| = %d  sum f(E) = %.6f  prod(1-f) = %.6f"
          % (float(pn0), len(E), float(F_E), float(prod)))
    print("       Q = %.6f  q_new = %.6f  cover(no-hit) = %.6f  cover(spaced) = %.6f"
          % (float(Q), float(q_new), float(ex["cover_no_hit"]),
             float(ex["cover_spaced"])))
    print("       Sigma0 = %.9f  S1 = %.9f  p_loc - Sigma0 = %.9f  P_0 = %.9f"
          % (float(Sigma0), float(ex["S1"]), float(P_LOC - Sigma0), float(ex["P0"])))
    print("       RED=%s  RES2=%s  RED_exact=%s  RES3=%s  (u*=%s)"
          % (ex["RED"], ex["RES2"], ex["RED_exact"], ex["RES3"], ex["u_star"]))

# ================================= [G] the RES''' constraint box
print("== [G] the RES''' constraint box and its satisfiability")
Z0_400 = Fr(1, 20) * Fr(59, 60) ** 399
check(Fr(611749, 10 ** 10) < Z0_400 < Fr(611750, 10 ** 10),
      "[G] z_0(400) = (1/20)(59/60)^399 = 0.00006117496...")
COVER_LO = C_THR - 2 * Z0_400 + S400_LO
COVER_HI = C_THR - 2 * Z0_400 + S400_HI
check(Fr(588869560346, 10 ** 12) < COVER_LO and COVER_HI <= Fr(588869560347, 10 ** 12),
      "[G] c - 2 z_0(400) + s in (0.588869560346, 0.588869560347]")
check(COVER_HI < CS_HI, "[G] the no-hit covering is strictly below c + s")
ZN = (C_THR + S400_HI - Fr(1, 3)) / 2
check(ZN <= Fr(127829289, 10 ** 9), "[G] z_need = (c+s-1/3)/2 <= 0.127829289")
check(Fr(127829288, 10 ** 9) < (C_THR + S400_LO - Fr(1, 3)) / 2,
      "[G] z_need > 0.127829288")
check((C_THR + 2 * S400_HI + Fr(1, 10)) / 2 <= Fr(359214, 10 ** 6),
      "[G] the RES''' P_0 ceiling (P+1/10+s)/2 <= 0.359214")
check((Fr(7, 30) - S400_HI) / 2 > Fr(1019, 10000),
      "[G] (7/30 - s)/2 > 0.1019 > 1/12")
# the exact tuple: it satisfies every recorded inequality and has Psi_0 < s,
# so no chain of the recorded inequalities proves RES''' empty.
P_t, P0_t = Fr(7, 20), Fr(1, 5)
SS_t, SG_t, S1_t, N0_t = Fr(73, 100), Fr(29, 50), Fr(3, 20), Fr(7, 100)
Q_t = P_t - P0_t
PSI0_t = 2 * P0_t - P_t - Fr(1, 10)
check(Q_t == Fr(3, 20) and PSI0_t == -Fr(1, 20), "[G] tuple Q = 3/20, Psi_0 = -1/20")
check(PSI0_t < S400_LO, "[G] tuple Psi_0 < s (strictly, with the lower s bracket)")
check(P_t > Fr(1, 3), "[G] tuple P > 1/3")
check(P_t <= C_THR - 2 * N0_t + S400_HI, "[G] tuple P <= c - 2 P[N=0] + s")
check(Q_t == (P_t - Fr(1, 10) - PSI0_t) / 2, "[G] tuple Q = (P-1/10-Psi_0)/2")
check(Q_t > (P_t - Fr(1, 10) - S400_HI) / 2, "[G] tuple Q > (P-1/10-s)/2")
check(Q_t > (Fr(7, 30) - S400_HI) / 2, "[G] tuple Q > (7/30-s)/2")
check(Q_t <= 1 - P_LOC - N0_t, "[G] tuple Q <= 1 - p_loc - P[N=0]")
check(P0_t <= (P_t + Fr(1, 10) + S400_HI) / 2, "[G] tuple P_0 <= (P+1/10+s)/2")
check(P0_t >= P_LOC - SG_t, "[G] tuple P_0 >= p_loc - Sigma0")
check(P0_t >= P_t - S1_t, "[G] tuple P_0 >= P - S1")
check(P0_t <= P_t and P0_t <= P_LOC, "[G] tuple P_0 <= min(P, p_loc)")
check(PSI0_t >= P_t - C_THR, "[G] tuple Psi_0 >= P - c")
check(PSI0_t >= P_LOC - SS_t - Fr(1, 10), "[G] tuple Psi_0 >= Phi")
check(PSI0_t >= 2 * (P_LOC - SG_t) - P_t - Fr(1, 10),
      "[G] tuple Psi_0 >= 2(p_loc-Sigma0)-P-1/10")
check(PSI0_t >= P_t - 2 * S1_t - Fr(1, 10), "[G] tuple Psi_0 >= P-2S1-1/10")
check(SG_t <= SS_t and S1_t == SS_t - SG_t, "[G] tuple Sigma0 <= S_sum, S1 = S_sum - Sigma0")
check(N0_t <= 1 - P_LOC - Q_t, "[G] tuple P[N=0] <= 1 - p_loc - Q")
check(N0_t < ZN, "[G] tuple P[N=0] < z_need")
check(P_t <= 2 * (1 - P_LOC - N0_t) + Fr(1, 10) + S400_HI,
      "[G] tuple P <= 2(1-p_loc-P[N=0])+1/10+s")
check(Fr(0) <= (S400_LO - PSI0_t) / 2, "[G] tuple T_exact = 0 <= (s-Psi_0)/2")

# ------------------------------------------------------------ summary
print("== summary")
above = sorted((ex["min_M"], nm) for nm, ex in EXACT.items() if nm in EXACT
               and EXACT[nm]["above_gate"])
print("   above-gate words ordered by true margin:")
for m, nm in above:
    print("     %-14s Psi = %+.6f  P = %.6f  Psi_0 = %+.6f  RES3 = %s"
          % (nm, float(m), float(EXACT[nm]["P"]), float(EXACT[nm]["psi0"]),
             EXACT[nm]["RES3"]))
n_res3 = sum(1 for ex in EXACT.values() if ex["RES3"])
print("   RES3 members found: %d of %d" % (n_res3, len(EXACT)))

if "--compute-only" in sys.argv:
    print("   (compute-only: exact values above; note/gap-map pins skipped)")
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    sys.exit(0 if not FAILS else 1)

# ================================================== [E] the note and the gap map
print("== [E] note tables and gap-map pins (exact parsing, real mutations)")
import re

ROOT = pathlib.Path(__file__).resolve().parent
NOTE_PATH = ROOT / "x10-o5-res14-506.md"
MAP_PATH = ROOT / "m2-gap-map-506.md"
MAP_ANCHOR = ("**Progress, not a closure (2026-12-19, O5 res14 packet; "
              "unaudited).**")


def note_rows(text, ncells):
    rows = {}
    for line in text.splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != ncells:
            continue
        nm = cells[0].strip("`")
        if nm in WORDS:
            rows[nm] = cells
    return rows


def mutate_cell(text, nm, ncells, idx, newcell):
    lines = text.splitlines()
    for j, line in enumerate(lines):
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != ncells or cells[0].strip("`") != nm:
            continue
        cells[idx] = newcell
        lines[j] = "| " + " | ".join(cells) + " |"
        return "\n".join(lines)
    raise AssertionError("row %s not found" % nm)


def map_label_ok(text):
    m = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", text, re.M | re.S)
    if not m:
        return False, "ENTRY E23 not found"
    lab = re.search(r"^LABEL: (.*)$", m.group(1), re.M)
    node = re.search(r"^NODE: (.*)$", m.group(1), re.M)
    if not lab or not node:
        return False, "E23 has no LABEL/NODE"
    return (node.group(1).strip() == "X10' slice (P-sound) at B=L"
            and lab.group(1).strip() == "OPEN"), "E23 LABEL: %s" % lab.group(1)


def gap_decimals(text):
    i = text.find(MAP_ANCHOR)
    if i < 0:
        return None
    j = text.find("\n\n", i)
    seg = text[i:j if j >= 0 else len(text)]
    return re.findall(r"-?\d+\.\d+", seg)


def mutate(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


def val(cell):
    s = cell.strip()
    sgn = 1
    if s[:1] in "+-":
        sgn = -1 if s[0] == "-" else 1
        s = s[1:]
    assert re.fullmatch(r"\d+\.\d+", s), cell
    d = len(s.split(".")[1])
    return sgn * Fr(int(s.replace(".", "")), 10 ** d), d


def dec_ok(cell, exact):
    """The cell is the rounding of exact at the cell's precision."""
    v, d = val(cell)
    return abs(v - exact) < Fr(1, 2 * 10 ** d)


def trunc_ok(cell, lo, hi):
    """The cell is a truncation display of a value in [lo, hi]."""
    v, d = val(cell)
    return v <= hi and v + Fr(1, 10 ** d) >= lo


TUP = (Fr(7, 20), Fr(1, 5), Fr(73, 100), Fr(29, 50), Fr(3, 20), Fr(7, 100))
TUP_RE = r"\(7/20, 1/5, 73/100, 29/50, 3/20, 7/100\)"


def row_ok_fam(nm, cells):
    ex = EXACT[nm]
    if cells[0] != "`%s`" % nm:
        return False, "name %r" % cells[0]
    for i, v in enumerate([ex["P"], ex["P0"], ex["psi0"]]):
        if not dec_ok(cells[1 + i], v):
            return False, "cell %d %r != %s at precision" % (1 + i, cells[1 + i], v)
    m = re.fullmatch(r"([+-]\d+\.\d+) \((\d+)\)", cells[4])
    if not m or not dec_ok(m.group(1), ex["min_M"]) or int(m.group(2)) != ex["min_r"]:
        return False, "Psi cell %r" % cells[4]
    if not dec_ok(cells[5], ex["T_run"]) or not dec_ok(cells[6], ex["T_exact"]):
        return False, "T cells %r %r" % (cells[5], cells[6])
    u = "none" if ex["u_star"] is None else str(ex["u_star"])
    if cells[7] != u:
        return False, "u* %r != %r" % (cells[7], u)
    res2 = "no (`RED`)" if ex["RED"] else ("yes" if ex["RES2"] else "no")
    exp = [res2, "yes" if ex["RED_exact"] else "no", "yes" if ex["RES3"] else "no"]
    if cells[8:11] != exp:
        return False, "classification %r != %r" % (cells[8:11], exp)
    return True, "row %s" % nm


def table_ok(text):
    rows = note_rows(text, 11)
    if set(rows) != set(WORDS):
        return False, "table rows %s != family" % sorted(rows)
    for nm in WORDS:
        ok, msg = row_ok_fam(nm, rows[nm])
        if not ok:
            return False, msg
    return True, "every table cell of %d rows at printed precision" % len(rows)


def display_ok(text):
    rows = note_rows(text, 7)
    if set(rows) != set(WORDS):
        return False, "display rows %s != family" % sorted(rows)
    for nm in WORDS:
        ex = EXACT[nm]
        if rows[nm][0] != "`%s`" % nm:
            return False, "display name %r" % rows[nm][0]
        vals = [ex["S_sum"], ex["Phi"], ex["Sigma0"], ex["S1"],
                P_LOC - ex["Sigma0"], ex["P0"]]
        if not all(dec_ok(rows[nm][1 + i], v) for i, v in enumerate(vals)):
            return False, "display row %s" % nm
    return True, "every display cell of %d rows at printed precision" % len(rows)


note_text = NOTE_PATH.read_text()

ok, msg = table_ok(note_text)
check(ok, "[E] note family table: " + msg)
ok, msg = display_ok(note_text)
check(ok, "[E] note display table: " + msg)

# ---- real mutations of the pinned tables
n_first = sorted(WORDS)[0]
bad = mutate_cell(note_text, n_first, 11, 1,
                  "%.15f" % (float(EXACT[n_first]["P"]) + 1e-15))
check(not table_ok(bad)[0], "[E] M1 a one-digit mutation of a P cell is caught")
bad = mutate_cell(note_text, n_first, 11, 0, "`%sZ`" % n_first)
check(not table_ok(bad)[0], "[E] M2 a renamed family table row is caught")
bad = mutate_cell(note_text, n_first, 11, 4,
                  "%+.6f (%d)" % (float(EXACT[n_first]["min_M"]) + 1e-6,
                                  EXACT[n_first]["min_r"] + 1))
check(not table_ok(bad)[0],
      "[E] M3 a mutation of the Psi cell and its argmin is caught")
bad = mutate_cell(note_text, n_first, 7, 1,
                  "%.9f" % (float(EXACT[n_first]["S_sum"]) + 1e-9))
check(not display_ok(bad)[0],
      "[E] M4 a one-digit mutation of a display S_sum cell is caught")

# ---- prose pins by exact token parsing
flat = re.sub(r"\s+", " ", note_text)
m = re.search(r"s = sqrt\(ln 2/\(2L\)\) = ([0-9.]+)\.\.\.", flat)
check(m is not None and trunc_ok(m.group(1), S400_LO, S400_HI),
      "[E] P1 note token s is the truncation of s = 0.0294352505...")
m = re.search(r"c = 2 - 2 p_loc \+ 1/10 = ([0-9.]+)\.\.\.", flat)
check(m is not None and trunc_ok(m.group(1), C_THR, C_THR),
      "[E] P2 note token c is the truncation of c = 0.559556659718820...")
m = re.search(r"c - 2 z_0\(L\) \+ s <= ([0-9.]+)", flat)
check(m is not None and m.group(1) == "0.588869560347"
      and COVER_HI <= Fr(588869560347, 10 ** 12),
      "[E] P3 note token 0.588869560347 bounds the covering end")
m = re.search(r"\(7/30 - s\)/2 > ([0-9.]+)", flat)
check(m is not None and Fr(7, 30) - S400_HI > 2 * Fr(m.group(1))
      if m else False,
      "[E] P4 note token 0.1019 is below (7/30 - s)/2")
m = re.search(r"\(c \+ 2 s \+ 1/10\)/2 <= ([0-9.]+)", flat)
check(m is not None and (C_THR + 2 * S400_HI + Fr(1, 10)) / 2
      <= Fr(int(m.group(1).replace(".", "")), 10 ** 6) if m else False,
      "[E] P5 note token 0.359214 bounds the P_0 ceiling")
m = re.search(r"z_need <= ([0-9.]+)", flat)
check(m is not None and ZN <= Fr(int(m.group(1).replace(".", "")), 10 ** 9),
      "[E] P6 note token 0.127829289 bounds z_need")
check(len(re.findall(TUP_RE, flat)) >= 2,
      "[E] P7 the exact tuple appears in the note (theorem and ledger)")
check(re.search(r"Psi_0 = -1/20 < s", flat) is not None,
      "[E] P8 the tuple's Psi_0 = -1/20 < s is displayed")

ORDER = ["F5_02_151_120_16", "F_03_151", "Q_16_120"]


def seq_pin(text, prefix, vals, kind="dec"):
    """A displayed a / b / c sequence at its printed precision, exactly."""
    pat = (re.escape(prefix)
           + r"([+-]?[0-9.]+) / ([+-]?[0-9.]+) / ([+-]?[0-9.]+)")
    m = re.search(pat, text)
    if not m:
        return False
    for i in range(3):
        if kind == "dec":
            if not dec_ok(m.group(1 + i), vals[i]):
                return False
        elif kind == "trunc":
            lo, hi = vals[i]
            if not trunc_ok(m.group(1 + i), lo, hi):
                return False
        else:  # "brk": within one unit of the last place of the bracket
            lo, hi = vals[i]
            v, dd = val(m.group(1 + i))
            if not (v <= hi + Fr(1, 10 ** dd) and v >= lo - Fr(1, 10 ** dd)):
                return False
    return True


COV_NH = [(2 * (1 - P_LOC - EXACT[nm]["pn0"]) + Fr(1, 10) + S400_LO,
           2 * (1 - P_LOC - EXACT[nm]["pn0"]) + Fr(1, 10) + S400_HI)
          for nm in ORDER]
COV_SP = [(2 * EXACT[nm]["q_new"] + Fr(1, 10) + S400_LO,
           2 * EXACT[nm]["q_new"] + Fr(1, 10) + S400_HI) for nm in ORDER]
SEQS = [
    ("P9 no-hit masses", "`P[N = 0] = ",
     [EXACT[nm]["pn0"] for nm in ORDER], "dec"),
    ("P10 spaced products", "maximum `sum f` is `",
     [EXACT[nm]["prod"] for nm in ORDER], "dec"),
    ("P11 no-hit covers", "the no-hit covers are `P <= ", COV_NH, "brk"),
    ("P12 spaced covers", "the spaced covers `P <= ", COV_SP, "brk"),
    ("P13 tree weights", "`Tree = ", [EXACT[nm]["Tree"] for nm in ORDER], "dec"),
    ("P14 tree floors", "Tree` is `",
     [EXACT[nm]["floor_new"] for nm in ORDER], "dec"),
    ("P15 Q values", "`Q` values are `",
     [EXACT[nm]["P"] - EXACT[nm]["P0"] for nm in ORDER], "dec"),
]
for label, prefix, vals, kind in SEQS:
    check(seq_pin(flat, prefix, vals, kind), "[E] %s pinned exactly" % label)
for label, prefix, vals in [("no-hit", "the no-hit covers are `P <= ", COV_NH),
                           ("spaced", "the spaced covers `P <= ", COV_SP)]:
    m = re.search(re.escape(prefix)
                  + r"([+-]?[0-9.]+) / ([+-]?[0-9.]+) / ([+-]?[0-9.]+)", flat)
    check(m is not None and all(val(m.group(1 + i))[0] >= vals[i][1]
                               for i in range(3)),
          "[E] the displayed %s covers are valid upper ends" % label)
bad_flat = flat.replace("0.062014", "0.062015")
check(bad_flat != flat
      and not seq_pin(bad_flat, "`P[N = 0] = ",
                      [EXACT[nm]["pn0"] for nm in ORDER]),
      "[E] M9 a mutation of a pinned no-hit mass is caught")
for nm, fac in [("F5_02_151_120_16", 1460), ("F_03_151", 1574),
                ("Q_16_120", 4092)]:
    X = EXACT[nm]["min_M"]
    check(Fr(fac, 1000) ** 2 * LN2_LO / 800 < X * X
          < Fr(fac + 1, 1000) ** 2 * LN2_HI / 800,
          "[E] %s Psi/s in [%.3f, %.3f)" % (nm, fac / 1000, (fac + 1) / 1000))
    tok = (r"`(?:Psi = )?([+-][0-9.]+)` \(`%d\.%03d` times `s`\)"
           % (fac // 1000, fac % 1000))
    mm = re.search(tok, flat)
    check(mm is not None and dec_ok(mm.group(1), X),
          "[E] %s factor %d.%03d appears with its exact Psi"
          % (nm, fac // 1000, fac % 1000))
# real mutations of the prose pins
bad = mutate(note_text, "(7/30 - s)/2 > 0.1019", "(7/30 - s)/2 > 0.1018")
check(not (re.search(r"\(7/30 - s\)/2 > ([0-9.]+)", re.sub(r"\s+", " ", bad)).group(1)
           == "0.1019"),
      "[E] M5 a mutation of the pinned 0.1019 token is caught")
bad_flat = flat.replace("(7/20, 1/5, 73/100, 29/50, 3/20, 7/100)",
                        "(7/20, 1/5, 73/101, 29/50, 3/20, 7/100)")
check(bad_flat != flat and not re.search(TUP_RE, bad_flat),
      "[E] M6 a mutation of a fraction in the pinned tuple is caught")

# ---- the O5 gap-map entry and its res14 progress paragraph
map_text = MAP_PATH.read_text()
ok, msg = map_label_ok(map_text)
check(ok, "[E] gap map O5 entry: " + msg)
bad = mutate(map_text, "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: OPEN",
             "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: CLOSED")
ok, _ = map_label_ok(bad)
check(not ok, "[E] M7 the O5 LABEL OPEN -> CLOSED mutation is caught")

decimals = gap_decimals(map_text)
expected = [
    ("0.588869560347", "ub", COVER_HI),
    ("0.1019", "lt", (Fr(7, 30) - S400_HI) / 2),
    ("0.359214", "ub", (C_THR + 2 * S400_HI + Fr(1, 10)) / 2),
    ("0.127829289", "ub", ZN),
    ("0.042988", "dec", EXACT["F5_02_151_120_16"]["min_M"]),
    ("0.046337", "dec", EXACT["F_03_151"]["min_M"]),
    ("0.120455", "dec", EXACT["Q_16_120"]["min_M"]),
    ("0.097659", "dec", EXACT["Q_16_120"]["P"] - EXACT["Q_16_120"]["P0"]),
]
check(decimals == [e[0] for e in expected],
      "[E] gap-map res14 paragraph decimals %r == expected" % (decimals,))
for tok, kind, arg in expected:
    if kind == "dec":
        check(dec_ok(tok, arg),
              "[E] gap-map token %s is the rounding of its exact value" % tok)
    elif kind == "ub":
        check(Fr(int(tok.replace(".", "")), 10 ** len(tok.split(".")[1])) >= arg,
              "[E] gap-map token %s is a valid upper bound" % tok)
    else:
        check(Fr(int(tok.replace(".", "")), 10 ** len(tok.split(".")[1])) < arg,
              "[E] gap-map token %s is strictly below its exact value" % tok)
bad = mutate(map_text, expected[4][0], "0.999999")
check(gap_decimals(bad) != [e[0] for e in expected],
      "[E] M8 a mutation of a gap-map decimal is caught")

print("%d checks, %d failed" % (CHECKS, len(FAILS)))
print("OK" if not FAILS else "FAILED")
sys.exit(0 if not FAILS else 1)
