#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res10-506.md.

#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400.

Written for the audit from the definitions and the audited imports; no code is
shared with the packet's verify_506_x10_o5_res10.py.  My own Aho-Corasick
construction, my own dense step matrices and exhaustive toy enumeration, my own
modular trace product (prefix/suffix factorisation), my own prime set (disjoint
from every O5 prime set on record), my own CRT, my own 31-window hit DP and
two-window joint DP, my own F_J automaton.

The audit checks:
  [0] the exact constants p_loc (three ways), c, s, c+s, the sliver width and
      the P_0 ceiling, all with rigorous rational log/square-root brackets;
  [A] my trace machinery against exhaustive enumeration of the literal read
      law on small toys, and the identities used by the packet
      (M_r = Psi_0 + 2G'_r, Psi = Psi_0 + 2T_exact, T_run <= T_exact,
      Q <= 1-p_loc, S1 >= Q, the two-sided run bound, the far-singleton lemma);
  [B] the structural RES' facts of the family words (SING, c*, primitivity,
      H^(16), exact cyclic runs, exact R > 3/8, ARC / SPLITF' / SPLITCLEAN');
  [C] the exact located masses of the family words by CRT over my own primes
      (default: F_02_151; --full: all three), every residue re-checked, every
      reconstructed value certified in range by the sum bound;
  [D] exact S_sum / Sigma0 / S1 / Phi by my own DPs, the four floors, the
      Route-B refutation and the frontier threshold;
  [E] exact parsing of the note's tables and prose tokens and of the O5
      gap-map paragraph, with mutations shown to be caught.

Usage: python3 verify_506_x10_o5_res10_audit.py [--full] [--skip-crt]
       --full     compute all three words (the longer run; default is F_02_151)
       --skip-crt reuse no masses: only structural / constant blocks
Standard library + numpy.  float64 is only an exact integer carrier in the
modular matrix products, under the per-word bound n p^2 < 2^53 checked here.
"""

import sys
import os
import re
import json
import time
import itertools
import pathlib
from collections import deque
from fractions import Fraction as Fr

import numpy as np

ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}

CHECKS = 0
FAILS = []


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------------------ log brackets
def atanh_bounds(z, terms):
    """Rigorous lower/upper bounds of atanh(z), 0 <= z < 1."""
    lo = Fr(0)
    hi = Fr(0)
    pw = z
    for k in range(terms):
        term = pw / (2 * k + 1)
        if k < terms - 1:
            lo += term
        hi += term
        pw *= z * z
    hi += pw / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def ln_bounds(x, terms=90):
    """Rigorous lower/upper bounds of ln(x), x > 0, by the atanh series."""
    x = Fr(x)
    e = 0
    m = x
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    lo, hi = atanh_bounds((m - 1) / (m + 1), terms)
    l2lo, l2hi = atanh_bounds(Fr(1, 3), terms)
    return 2 * lo + e * 2 * l2lo, 2 * hi + e * 2 * l2hi


def sqrt_bracket(x, lo_num, hi_num, den=10 ** 12, iters=90):
    """Rigorous rational brackets of sqrt(x): returns (a, b) with a^2 < x < b^2.

    Bisection on the integer scale den; x is a Fraction.
    """
    a, b = Fr(lo_num), Fr(hi_num)
    for _ in range(iters):
        mid = (a + b) / 2
        if mid * mid <= x:
            a = mid
        else:
            b = mid
    return a, b


LN2_LO, LN2_HI = ln_bounds(2)
LN400_LO, LN400_HI = ln_bounds(400)
LN60_LO, LN60_HI = ln_bounds(60)


# ------------------------------------------------------------------ the word model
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
        ch, ln = runs.pop()
        runs[0] = (ch, ln + runs[0][1])
    return tuple(runs)


def primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            return False
    return True


def outside_h16(S):
    L = len(S)
    seen = set()
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in seen:
            return True
        seen.add(w)
    return False


def adj_runs(S, p):
    L = len(S)
    alpha = {}
    beta = {}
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


class Word:
    """A SING truth in Z coordinates Z[t] = S[(p+t) % L], W_j = Z[i-j]."""

    def __init__(self, S, w=16):
        L = len(S)
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not ones:
            raise ValueError("not SING")
        self.S = S
        self.L = L
        self.w = w
        self.cnt = cnt
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % L] for t in range(L)]
        self.W = ["".join(self.Z[(i - j) % L] for i in range(w)) for j in range(w)]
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
        trans = [[0] * len(ALPH) for _ in range(n)]
        outs = [frozenset() for _ in range(n)]
        dq = deque()
        for ci, ch in enumerate(ALPH):
            w = goto[0].get(ch, 0)
            trans[0][ci] = w
            if w:
                dq.append(w)
        while dq:
            v = dq.popleft()
            outs[v] = frozenset(out[v]) | outs[fail[v]]
            for ci, ch in enumerate(ALPH):
                w = goto[v].get(ch)
                if w is not None:
                    fail[w] = trans[fail[v]][ci]
                    trans[v][ci] = w
                    dq.append(w)
                else:
                    trans[v][ci] = trans[fail[v]][ci]
        outs[0] = frozenset(out[0])
        return trans, outs


def step_dense(trans, outs, truth_letter, allow, match_w=57, mis_w=1, alph=ALPH):
    """Dense integer step matrix; allow None = no output, else exactly {allow}."""
    n = len(trans)
    M = [[0] * n for _ in range(n)]
    for s in range(n):
        for ci, ch in enumerate(alph):
            t = trans[s][ci]
            ob = outs[t]
            ok = (not ob) or (allow is not None and ob == frozenset({allow}))
            if ok:
                M[s][t] += match_w if ch == truth_letter else mis_w
    return M


def mm(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def build_ac(patterns, alph):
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
    trans = [[0] * len(alph) for _ in range(n)]
    outs = [frozenset() for _ in range(n)]
    dq = deque()
    for ci, ch in enumerate(alph):
        w = goto[0].get(ch, 0)
        trans[0][ci] = w
        if w:
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = frozenset(out[v]) | outs[fail[v]]
        for ci, ch in enumerate(alph):
            w = goto[v].get(ch)
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = frozenset(out[0])
    return trans, outs


def trace_all(Z, w=16, match_w=57, mis_w=1, alph=ALPH):
    """Exact integer (T_d - W) for every origin, the no-hit trace W, den."""
    L = len(Z)
    pats = ["".join(Z[(i - j) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(pats, alph)
    n = len(trans)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        Wm = mm(Wm, step_dense(trans, outs, Z[v], None, match_w, mis_w, alph))
    Wtr = tr(Wm)
    D = []
    for d in range(L):
        M = I
        for v in range(L):
            o = (v - d) % L
            allow = (w - 1 - o) if o <= w - 1 else None
            M = mm(M, step_dense(trans, outs, Z[v], allow, match_w, mis_w, alph))
        D.append(tr(M) - Wtr)
    return D, Wtr, match_w + (len(alph) - 1) * mis_w


def brute_reads(Z, w=16, match_w=57, mis_w=1, alph=ALPH):
    """Exhaustive literal read law in the Z frame: unnormalised masses."""
    L = len(Z)
    pats = ["".join(Z[(i - j) % L] for i in range(w)) for j in range(w)]
    Pd = {}
    f = {}
    J = {}
    for y in itertools.product(alph, repeat=L):
        pr = 1
        for i in range(L):
            pr *= match_w if y[i] == Z[i] else mis_w
        origins = set()
        for t in range(L):
            for j, pat in enumerate(pats):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        for o in origins:
            f[o] = f.get(o, 0) + pr
        if 0 in origins:
            for o in origins:
                if o != 0:
                    J[o] = J.get(o, 0) + pr
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, 0) + pr
    return Pd, f, J


def margins(Z, mass, rmin=16):
    """Psi_0, T_exact, T_run, Psi, P, P_0 from a mass function d -> Fraction."""
    L = len(Z)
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
    return dict(P=P, P0=P0, psi0=psi0, M=M, psi=min(M.values()),
                T_exact=min(gex.values()), T_run=min(grun.values()),
                Gex=gex, Grun=grun)


# ------------------------------------------------------------------ primes / CRT
def is_prime(n):
    if n < 2:
        return False
    for q in range(2, int(n ** 0.5) + 1):
        if n % q == 0:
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


def crt(residues, primes):
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# ------------------------------------------------------------------ F_J automaton
def fj_seq(mmax, J):
    """F_J(m) as integer numerators over 60^m, m = 0..mmax (my own states).

    State (run, pend, found): run = trailing truth-a count capped at 15,
    pend = length of the a-run before a pending observed c* (15 cap, -1 none),
    found = J-active pairs seen, capped at 2.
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


def M_threshold(J, mmax=400):
    seq = fj_seq(mmax, J)
    for m in range(mmax):
        if Fr(seq[m], 60 ** m) <= Fr(1, 3):
            return m
    return None


# ------------------------------------------------------------------ the fast trace
def prep_steps(wd):
    """Dense integer step matrices: NO[ch] (no output) and SP[i][ch] (exactly
    the anchor {w-1-i} allowed), for every letter ch."""
    trans, outs = wd.trans, wd.outs
    n = len(trans)
    NO = {}
    for ch in range(4):
        M = np.zeros((n, n), dtype=np.int64)
        for s in range(n):
            for ci in range(4):
                t = trans[s][ci]
                if not outs[t]:
                    M[s, t] += 57 if ci == ch else 1
        NO[ch] = M
    SP = {}
    for i in range(wd.w):
        for ch in range(4):
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                for ci in range(4):
                    t = trans[s][ci]
                    ob = outs[t]
                    if not ob or ob == frozenset({wd.w - 1 - i}):
                        M[s, t] += 57 if ci == ch else 1
            SP[(i, ch)] = M
    return dict(NO=NO, SP=SP)


def prep_groups(wd):
    """Grouping structures for the sparse special steps.

    For each letter ch, perm sorts the source states s by target t = trans[s][ch];
    starts are the group starts of equal targets, uniq the distinct targets and
    spec[i] marks the groups whose target has output exactly {w-1-i}.
    """
    trans, outs = wd.trans, wd.outs
    n = len(trans)
    groups = []
    for ch in range(4):
        tgt = np.array([trans[s][ch] for s in range(n)], dtype=np.int64)
        perm = np.argsort(tgt, kind="stable")
        ts = tgt[perm]
        starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        uniq = ts[starts]
        noout = np.array([len(outs[t]) == 0 for t in uniq], dtype=bool)
        spec = {}
        for i in range(wd.w):
            spec[i] = noout | np.array([outs[t] == frozenset({wd.w - 1 - i})
                                        for t in uniq], dtype=bool)
        groups.append(dict(perm=perm, starts=starts, uniq=uniq, spec=spec))
    return groups


def apply_special_T(X, groups, i, zi):
    """A_i^T @ X for the special step (exactly the anchor {w-1-i} allowed)."""
    out = np.zeros_like(X)
    for ch in range(4):
        g = groups[ch]
        keep = g["spec"][i]
        if not keep.any():
            continue
        Y = np.add.reduceat(X[g["perm"]], g["starts"], axis=0)
        out[g["uniq"][keep]] += (57 if ch == zi else 1) * Y[keep]
    return out


def trace_residues(wd, p, steps):
    """(T_d - W) mod p for every origin d, W mod p.

    Dense float64 products: every partial sum is an integer below n p^2 < 2^53
    (checked in [C]), so each BLAS product is exact.  PRE[d] = N_0..N_{d-1},
    SUF[a] = N_a..N_{L-1}; T_d = trace(SUF[d+w] @ PRE[d] @ Seg_d) with
    Seg_d = A_d..A_{d+w-1}, evaluated as sum(SUF[d+w] * (Seg_d^T @ PRE[d]).T);
    the special block Seg_d is cached by its w-letter window.  For wrapped
    origins (d + w > L) the middle noout block [d+w-L, d-1] is a product of
    aligned 32-blocks with partial ends, and T_d = trace(Mid @ Seg_d).
    """
    L = wd.L
    Z = wd.Z
    n = len(wd.trans)
    w = wd.w
    NO = steps["NO"]
    SP = steps["SP"]
    Nm = {}
    for z in ALPH:
        Nm[z] = (NO[AID[z]] % p).astype(np.float64)
    PRE = np.empty((L + 1, n, n))
    PRE[0] = np.eye(n)
    for d in range(L):
        PRE[d + 1] = np.mod(PRE[d] @ Nm[Z[d]], p)
    SUF = np.empty((L + 1, n, n))
    SUF[L] = np.eye(n)
    for a in range(L - 1, -1, -1):
        SUF[a] = np.mod(Nm[Z[a]] @ SUF[a + 1], p)
    Wp = int(np.trace(SUF[0])) % p
    seg_cache = {}

    def seg_T(d):
        key = "".join(Z[(d + i) % L] for i in range(w))
        S = seg_cache.get(key)
        if S is None:
            S = np.eye(n)
            for i in range(w - 1, -1, -1):
                A = (SP[(i, AID[key[i]])] % p).astype(np.float64)
                S = np.mod(S @ A.T, p)
            seg_cache[key] = S
        return S

    BLK = {}
    for b in range(0, L, 32):
        M = np.eye(n)
        for v in range(b, min(b + 32, L)):
            M = np.mod(M @ Nm[Z[v]], p)
        BLK[b] = M
    out = []
    for d in range(L):
        S = seg_T(d)
        if d + w <= L:
            X = np.mod(S @ PRE[d].T, p)
            val = int(np.mod(np.sum(SUF[d + w].astype(np.int64)
                                   * X.astype(np.int64)), p))
        else:
            lo, hi = d + w - L, d - 1
            Mid = np.eye(n)
            v = lo
            while v <= hi and v % 32:
                Mid = np.mod(Mid @ Nm[Z[v]], p)
                v += 1
            while v + 31 <= hi:
                Mid = np.mod(Mid @ BLK[v], p)
                v += 32
            while v <= hi:
                Mid = np.mod(Mid @ Nm[Z[v]], p)
                v += 1
            val = int(np.mod(np.sum(Mid.astype(np.int64) * S.astype(np.int64)), p))
        out.append((val - Wp) % p)
    return out, Wp


# ------------------------------------------------------------------ DPs for S_sum
def hit_prob(wd, sigma, cache):
    """Exact f(sigma) = P[some hit has origin sigma] as a Fraction."""
    L = wd.L
    Z = wd.Z
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans, outs = wd.trans, wd.outs
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for st in range(31):
        a = AID[key[st]]
        ndp = [0] * n
        jn = 30 - st
        for v in range(n):
            base = dp[v]
            if base == 0:
                continue
            Tr = trans[v]
            if st >= 15:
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
    """Integer (both, span) with P[hit at 0 and hit at s] = both / 60^span."""
    L = wd.L
    trans, outs = wd.trans, wd.outs
    Zi = [AID[ch] for ch in wd.Z]
    n = len(trans)
    lo = min(0, s) - 15
    hi = max(0, s) + 15
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        a = Zi[zpos % L]
        wstart = zpos - 15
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
                        j0 = 0 - wstart
                        if 0 <= j0 <= 15 and j0 in outs[nv]:
                            nmask |= 1
                    if not (nmask & 2):
                        js = s - wstart
                        if 0 <= js <= 15 and js in outs[nv]:
                            nmask |= 2
                    ndp[nv][nmask] += base * (57 if ci == a else 1)
        dp = ndp
    both = sum(dp[v][3] for v in range(n))
    return both, hi - lo + 1


def anchor_R(wd):
    S, L, p = wd.S, wd.L, wd.p
    num = 0
    for d in range(1, L):
        for j in range(16):
            m = sum(1 for i in range(16) if S[(p - j - d + i) % L] == wd.W[j][i])
            num += 57 ** m
    return Fr(num, 60 ** 16)


# ================================================================ [0] constants
print("== [0] constants")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
ck(P_LOC == (Fr(19, 20) ** 16) * Fr(7, 4), "[0] p_loc = (19/20)^16 * 7/4 exactly")
ck(P_LOC == 16 * Fr(19, 20) ** 16 - 15 * Fr(19, 20) ** 17,
   "[0] p_loc = 16 q^16 - 15 q^17 exactly")
ck(Fr(7702, 10000) < P_LOC < Fr(7703, 10000), "[0] p_loc in (0.7702, 0.7703)")
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
ck(Fr(559556659718820, 10 ** 15) < C_THR < Fr(559556659718821, 10 ** 15),
   "[0] c in (0.559556659718820, 0.559556659718821)")
ck(LN2_LO < LN2_HI and LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
   "[0] ln 2 bracket pins 0.693147")
ck(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
   "[0] ln 400 bracket pins 5.991...")
S_MAX_LO, S_MAX_HI = sqrt_bracket(LN2_HI / 800, Fr(29435250, 10 ** 9),
                                  Fr(29435251, 10 ** 9))
S_MIN_LO, _ = sqrt_bracket(LN2_LO / 800, Fr(29435250, 10 ** 9),
                           Fr(29435251, 10 ** 9))
ck(S_MAX_LO * S_MAX_LO < LN2_HI / 800 < S_MAX_HI * S_MAX_HI,
   "[0] sqrt(ln 2/800) in (0.029435250, 0.029435251) (upper bracket)")
ck(S_MIN_LO * S_MIN_LO < LN2_LO / 800,
   "[0] sqrt(ln 2/800) > 0.029435250 (lower bracket from the lower ln 2 bound)")
CS_LO = C_THR + S_MIN_LO
CS_HI = C_THR + S_MAX_HI
ck(CS_LO < CS_HI, "[0] c + s bracket ordered")
ck(CS_HI < Fr(588991910282, 10 ** 12),
   "[0] c + s < 0.588991910282 (12 digits; the note's display)")
ck(CS_LO > Fr(588991910281, 10 ** 12),
   "[0] c + s > 0.588991910281")
ck(CS_HI < Fr(5891, 10000), "[0] c + s < 0.5891")
ck(Fr(5891, 10000) - CS_HI > Fr(108089718, 10 ** 12)
   and Fr(5891, 10000) - CS_LO < Fr(108089719, 10 ** 12),
   "[0] 0.5891 - (c+s) in (0.000108089718, 0.000108089719)")
ck(CS_LO > Fr(5889, 10000), "[0] 0.5889 would not suffice (c+s > 0.5889)")
ck((Fr(5891, 10000) + Fr(1, 10) + S_MAX_HI) / 2 < Fr(3593, 10000),
   "[0] P_0 <= (0.5891 + 1/10 + s)/2 < 0.3593 on RES'''")
# the ceiling tuple (repaired Q form)
P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
S1_T = SS_T - SG_T
ck(P0_T >= P_LOC - SG_T and P0_T >= P_T - S1_T and P_T <= P_LOC + S1_T
   and 2 * P0_T - P_T >= P_LOC - SS_T and P0_T <= min(P_T, P_LOC),
   "[0] ceiling tuple satisfies every located bound")
ck(P_T > Fr(1, 3) and 2 * P0_T - P_T - Fr(1, 10) == 0 and P_T - P0_T <= 1 - P_LOC,
   "[0] ceiling tuple: P > 1/3, Psi_0 = 0, Q <= 1 - p_loc")
print("   p_loc = %.15f  c = %.15f  s <= %.12f  c+s = %.12f"
      % (float(P_LOC), float(C_THR), float(S_MAX_HI), float(CS_HI)))

# ===================================================== [A] toys vs brute force
print("== [A] trace machinery vs exhaustive read enumeration")
TOYS = [("AACA", 2, "AC"), ("AACAC", 2, "AC"), ("AACAGC", 3, "AC"),
        ("ACACCG", 2, "AC"), ("AACAG", 2, "ACG"), ("AACAGA", 2, "ACGT")]
for Z, w, alph in TOYS:
    Pd, f, J = brute_reads(Z, w, alph=alph)
    D, Wtr, den = trace_all(Z, w, alph=alph)
    L = len(Z)
    ck(all(D[o] == Pd.get(o, 0) for o in range(L)),
       "[A] %s w=%d: (T_d-W) = located mass, all origins" % (Z, w))
    ck(sum(D) == sum(Pd.values()), "[A] %s w=%d: total located mass" % (Z, w))
    mass = {o: Fr(D[o], den) for o in range(L)}
    mg = margins(Z, mass, rmin=w)
    P = sum(mass.values())
    P0 = mass.get(0, Fr(0))
    ck(P == Fr(sum(Pd.values()), den), "[A] %s w=%d: P agrees" % (Z, w))
    okdec = okrun = True
    for r in range(1, L):
        base = Z[r]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        Br = sum(mass.get(d, Fr(0)) for d in bad)
        Gp = sum(mass.get(d, Fr(0)) for d in good)
        if P - 2 * Br - Fr(1, 10) != mg["psi0"] + 2 * Gp:
            okdec = False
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
        m = (ln - 1) // 2
        Am = sum(mass.get(d, Fr(0)) for d in range(1, m + 1))
        Bm = sum(mass.get((-d) % L, Fr(0)) for d in range(1, m + 1))
        if not (Gp >= min(Am, Bm)):
            okrun = False
    ck(okdec, "[A] %s w=%d: M_r = Psi_0 + 2 G'_r at every counter" % (Z, w))
    ck(okrun, "[A] %s w=%d: two-sided run bound min(A_m,B_m) <= G'_r" % (Z, w))
    ck(mg["T_run"] <= mg["T_exact"], "[A] %s w=%d: T_run <= T_exact" % (Z, w))
    ck(mg["psi"] == mg["psi0"] + 2 * mg["T_exact"],
       "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (Z, w))
    ck(P - P0 <= den ** L - f.get(0, Fr(0)),
       "[A] %s w=%d: Q <= 1 - p_loc" % (Z, w))
    S1 = sum(f.get(x, Fr(0)) for x in range(1, L)) - sum(J.values())
    ck(S1 >= P - P0, "[A] %s w=%d: S1 >= Q" % (Z, w))
print("   [A] done")

# ============================================ [B] structural facts of the family
print("== [B] structural RES' facts")
FAMILY = [
    ("F_02_151", "A" * 2 + "C" + "G" * 151 + "T" * 246),
    ("F_02_160", "A" * 2 + "C" + "G" * 160 + "T" * 237),
    ("F_02_161", "A" * 2 + "C" + "G" * 161 + "T" * 236),
]
RUN_PIN = {
    "F_02_151": (("A", 2), ("C", 1), ("G", 151), ("T", 246)),
    "F_02_160": (("A", 2), ("C", 1), ("G", 160), ("T", 237)),
    "F_02_161": (("A", 2), ("C", 1), ("G", 161), ("T", 236)),
}
WDS = {}
for name, S in FAMILY:
    wd = Word(S)
    WDS[name] = wd
    ck(len(S) == 400, "[B] %s length 400" % name)
    ck(wd.c == "C" and S.count("C") == 1 and wd.p == S.index("C"),
       "[B] %s SING with least singleton c* = C at p = 2" % name)
    ck(primitive(S), "[B] %s primitive" % name)
    ck(outside_h16(S), "[B] %s outside H^(16)" % name)
    ck(len(set(wd.W)) == 16, "[B] %s 16 distinct anchor windows" % name)
    ck(cyclic_runs(S) == RUN_PIN[name], "[B] %s exact cyclic runs" % name)
    R = anchor_R(wd)
    wd.R = R
    ck(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
    alpha, beta = adj_runs(S, wd.p)
    # ARC: the only letter with alpha+beta >= 15 is G, with (alpha,beta) = (0,15)
    active = [a for a in ALPH if a != wd.c and alpha[a] + beta[a] >= 15]
    ck(active == ["G"], "[B] %s active ARC letters = [G]" % name)
    M_G = M_threshold(frozenset({0}), 400)
    ck(M_G == 292, "[B] M(0,15) = 292 by my own F_J DP")
    ck(max(rl for ch, rl in cyclic_runs(S) if ch == "G") < M_G,
       "[B] %s ARC fails: G-runs < 292" % name)
    ck(not any(alpha[a] >= 15 for a in ALPH if a != wd.c),
       "[B] %s SPLITF' premise vacuous (no alpha = 15)" % name)
    ck(not any(alpha[a] == 15 and beta[a] == 15 for a in ALPH if a != wd.c),
       "[B] %s SPLITCLEAN' premise vacuous" % name)
print("   R values: " + ", ".join("%s %.12f" % (nm, float(WDS[nm].R))
                                for nm, _ in FAMILY))

# ================================================ [C] exact located masses
print("== [C] exact located masses by CRT over my own prime set")
FULL = "--full" in sys.argv
SKIP_CRT = "--skip-crt" in sys.argv
# my prime set: no O5 verifier on record uses any prime in this decade
PRIME_TOP = 5349999
NAMES = [nm for nm, _ in FAMILY] if FULL else ["F_02_151"]
MAX_L = max(WDS[nm].L for nm in NAMES)
NEED_BITS = (60 ** MAX_L).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
ck(PMOD > 60 ** MAX_L, "[C] my prime product exceeds 60^%d" % MAX_L)
ck(min(PRIMES) > 5340000 and max(PRIMES) <= PRIME_TOP,
   "[C] my primes in (5.34e6, 5.35e6], a range used by no O5 verifier")
for nm in NAMES:
    wd = WDS[nm]
    ck(len(wd.trans) * max(PRIMES) ** 2 < 2 ** 53,
       "[C] %s exactness bound n p^2 < 2^53" % nm)
print("   %d primes in [%d, %d] (%d bits)" % (len(PRIMES), min(PRIMES), max(PRIMES),
                                             PMOD.bit_length()))

# validate the sparse modular trace against my dense exact trace at a small L
TOY_TRACE = "AACAGC"
wd_toy = Word(TOY_TRACE, 3)
steps_toy = prep_steps(wd_toy)
groups_toy = prep_groups(wd_toy)
p_toy = int(PRIMES[0])
r_fast, W_fast = trace_residues(wd_toy, p_toy, steps_toy)
D_toy, W_dense, den_toy = trace_all(wd_toy.Z, wd_toy.w)
ck(len(wd_toy.trans) * p_toy ** 2 < 2 ** 53, "[C] toy L=6 exactness bound")
ck(W_fast == W_dense % p_toy and all(r_fast[o] == D_toy[o] % p_toy
                                    for o in range(wd_toy.L)),
   "[C] toy L=6 w=3: sparse modular trace == dense exact trace mod %d" % p_toy)

EXACT = {}
if not SKIP_CRT:
    for nm in NAMES:
        wd = WDS[nm]
        L = wd.L
        steps = prep_steps(wd)
        t0 = time.time()
        RES = []
        WRES = []
        # optional development cache: one json line per (word, prime); a cached
        # record is reused only after two fresh spot primes agree with it
        cdir = os.environ.get("O5R10A_CACHE")
        cpath = os.path.join(cdir, nm + ".jsonl") if cdir else None
        known = {}
        if cpath and os.path.exists(cpath):
            for line in open(cpath):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == wd.S:
                    known[int(rec["p"])] = rec
            for p in sorted(known)[:2]:
                r, Wp = trace_residues(wd, p, steps)
                if Wp != known[p]["W"] or list(map(int, r)) != known[p]["res"]:
                    known = {}
                    break
        fh = None
        if cpath:
            os.makedirs(cdir, exist_ok=True)
            fh = open(cpath, "a")
        chunk = int(os.environ.get("O5R10A_CHUNK", "0") or 0)
        done = 0
        for pi, p in enumerate(PRIMES):
            if p in known:
                RES.append(known[p]["res"])
                WRES.append(known[p]["W"])
                continue
            if chunk and done >= chunk:
                break
            r, Wp = trace_residues(wd, p, steps)
            RES.append(r)
            WRES.append(Wp)
            done += 1
            if fh:
                fh.write(json.dumps({"word": wd.S, "p": int(p), "W": int(Wp),
                                     "res": list(map(int, r))}) + "\n")
                fh.flush()
            if done % 10 == 0:
                print("   %s prime %d/%d (%.1fs)"
                      % (nm, pi + 1, len(PRIMES), time.time() - t0), flush=True)
        if fh:
            fh.close()
        if len(RES) < len(PRIMES):
            print("   %s chunk mode: %d of %d primes done; resume with the cache"
                  % (nm, len(RES), len(PRIMES)))
            print()
            print("%d checks, %d failed" % (CHECKS, len(FAILS)))
            print("OK" if not FAILS else "FAILED")
            sys.exit(0 if not FAILS else 1)
        print("   %s residue pass %.1fs" % (nm, time.time() - t0), flush=True)
        D = []
        for o in range(L):
            x, M = crt([RES[j][o] for j in range(len(PRIMES))], PRIMES)
            ck(M > 60 ** L, "[C] %s origin %d: CRT modulus > 60^%d" % (nm, o, L))
            ck(0 <= x < 60 ** L, "[C] %s origin %d: value in range" % (nm, o))
            ck(all(x % p == RES[j][o] for j, p in enumerate(PRIMES)),
               "[C] %s origin %d: reduces to every residue" % (nm, o))
            D.append(x)
        Wint, _ = crt(WRES, PRIMES)
        N = sum(D)
        ck(0 < N < 60 ** L, "[C] %s 0 < sum_d D_d < 60^L (certifies no wrap)" % nm)
        P = Fr(N, 60 ** L)
        P0 = Fr(D[0], 60 ** L)
        psi0 = 2 * P0 - P - Fr(1, 10)
        mass = {o: Fr(D[o], 60 ** L) for o in range(L)}
        mg = margins(wd.Z, mass, rmin=16)
        ck(mg["P"] == P and mg["P0"] == P0 and mg["psi0"] == psi0,
           "[C] %s margin recomputation consistent" % nm)
        ustar = None
        A2 = 2 * L * mg["psi"] ** 2
        if mg["psi"] > 0 and A2 > LN2_HI:
            uu = 3
            while (uu < 10 ** 6 and 2 * L * (uu + 2) * mg["psi"] ** 2
                   < LN400_HI + (uu + 3) * LN2_HI):
                uu += 1
            ck(uu < 10 ** 6 and 2 * L * (uu + 2) * mg["psi"] ** 2
               >= LN400_HI + (uu + 3) * LN2_HI,
               "[C] %s u* satisfies the union condition" % nm)
            if uu > 3:
                ck(2 * L * (uu + 1) * mg["psi"] ** 2
                   < LN400_LO + (uu + 2) * LN2_LO,
                   "[C] %s u*-1 fails the union condition" % nm)
            ustar = uu
        if A2 < LN2_LO:
            ck(ustar is None, "[C] %s A < ln 2: no admissible u" % nm)
        EXACT[nm] = dict(D=D, P=P, P0=P0, psi0=psi0, mg=mg, ustar=ustar,
                         W=Wint)
        print("   %s: P = %.15f  P_0 = %.15f  Psi_0 = %+.9f  Psi = %+.9f (r=%d)"
              % (nm, float(P), float(P0), float(psi0), float(mg["psi"]),
                 min(mg["M"], key=mg["M"].get)), flush=True)
        print("       T_run = %.9f  T_exact = %.9f  u* = %s"
              % (float(mg["T_run"]), float(mg["T_exact"]), ustar), flush=True)
else:
    print("   --skip-crt: exact mass blocks skipped")

# ============================================ [D] S_sum / Sigma0 / S1 / Phi
print("== [D] exact S_sum / Sigma0 / S1 / Phi and the floors")
for nm in (NAMES if not SKIP_CRT else []):
    wd = WDS[nm]
    L = wd.L
    cache = {}
    fl = hit_prob(wd, 0, cache)
    ck(fl == P_LOC, "[D] %s f(0) = p_loc exactly" % nm)
    S_sum = sum((hit_prob(wd, sig, cache) for sig in range(1, L)), Fr(0))
    Phi = P_LOC - S_sum - Fr(1, 10)
    J_near = Fr(0)
    for sig in range(1, 31):
        for ss in (sig, -sig):
            both, span = joint_counts(wd, ss)
            J_near += Fr(both, 60 ** span)
    S_far = sum(hit_prob(wd, sig, cache) for sig in range(31, L - 30))
    Sigma0 = J_near + P_LOC * S_far
    S1 = S_sum - Sigma0
    ex = EXACT[nm]
    ex.update(S_sum=S_sum, Phi=Phi, Sigma0=Sigma0, S1=S1)
    ck(ex["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % nm)
    ck(ex["P0"] >= ex["P"] - S1, "[D] %s P_0 >= P - S1" % nm)
    ck(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi (joint law)" % nm)
    ck(ex["P0"] <= ex["P"] and ex["P0"] <= P_LOC,
       "[D] %s 0 <= P_0 <= min(P, p_loc)" % nm)
    Q = ex["P"] - ex["P0"]
    ck(Q <= 1 - P_LOC, "[D] %s Q = P - P_0 <= 1 - p_loc" % nm)
    floors = {
        "P-c": ex["P"] - C_THR,
        "Phi": Phi,
        "Sigma0": 2 * (P_LOC - Sigma0) - ex["P"] - Fr(1, 10),
        "S1": ex["P"] - 2 * S1 - Fr(1, 10),
    }
    ck(ex["psi0"] >= max(floors.values()),
       "[D] %s Psi_0 >= every floor of Proposition 2.2" % nm)
    ck(ex["mg"]["psi"] >= max(floors.values()),
       "[D] %s Psi >= every floor of Proposition 2.2" % nm)
    ex["floors"] = floors
    ex["best_floor"] = max(floors.values())
    print("   %s: S_sum = %.9f  Phi = %+.9f  Sigma0 = %.9f  S1 = %.9f"
          % (nm, float(S_sum), float(Phi), float(Sigma0), float(S1)))
    if nm == "F_02_151":
        half = (ex["P"] + Fr(1, 10)) / 2
        ck(ex["P0"] > half, "[D] F_02_151 P_0 > (P+1/10)/2: Route-B bound false")
        ck(ex["P0"] - half > Fr(23040126, 10 ** 9),
           "[D] F_02_151 Route-B excess > 0.023040126")
        ck(ex["P0"] - half < Fr(23040127, 10 ** 9),
           "[D] F_02_151 Route-B excess < 0.023040127")
        ck(ex["psi0"] > 0, "[D] F_02_151 Psi_0 > 0")
        ck(ex["mg"]["psi"] ** 2 > LN2_HI / 800, "[D] F_02_151 Psi > s")
        ck(ex["P"] > Fr(1, 3), "[D] F_02_151 above the gate P > 1/3")
        ck(ex["P"] - C_THR == ex["floors"]["P-c"],
           "[D] F_02_151 binding floor is P - c")
        ck(ex["best_floor"] == ex["floors"]["P-c"],
           "[D] F_02_151 best floor = P - c = %.6f" % float(ex["floors"]["P-c"]))
        ck(ex["psi0"] - ex["best_floor"] > Fr(271183, 10 ** 6)
           and ex["psi0"] - ex["best_floor"] < Fr(271186, 10 ** 6),
           "[D] F_02_151 floor-to-truth gap in (0.271183, 0.271186)")
        thr_lo = (ex["P"] + Fr(1, 10) + S_MAX_LO) / 2
        thr_hi = (ex["P"] + Fr(1, 10) + S_MAX_HI) / 2
        ck(Fr(231943, 10 ** 6) < thr_lo and thr_hi < Fr(231944, 10 ** 6),
           "[D] F_02_151 threshold (P+1/10+s)/2 in (0.231943, 0.231944)")
        ck(ex["P0"] > thr_hi, "[D] F_02_151 P_0 exceeds the threshold")
        best_p0 = max(P_LOC - Sigma0, ex["P"] - S1)
        ck(Fr(72101, 10 ** 6) < best_p0 and best_p0 < Fr(72102, 10 ** 6),
           "[D] F_02_151 best located P_0 floor in (0.072101, 0.072102)")
        ck(thr_lo - best_p0 > Fr(159841, 10 ** 6)
           and thr_hi - best_p0 < Fr(159842, 10 ** 6),
           "[D] F_02_151 threshold - best floor in (0.159841, 0.159842)")
        ck((S_MAX_LO - ex["psi0"]) / 2 < 0,
           "[D] F_02_151 (s - Psi_0)/2 < 0")
    if nm == "F_02_160":
        ck(ex["P"] < Fr(1, 3), "[D] F_02_160 below the gate P < 1/3")
        ck(ex["mg"]["psi"] ** 2 > LN2_HI / 800, "[D] F_02_160 Psi > s")
    if nm == "F_02_161":
        ck(ex["P"] < Fr(1, 3), "[D] F_02_161 below the gate P < 1/3")
        ck(ex["mg"]["psi"] ** 2 < LN2_LO / 800, "[D] F_02_161 Psi < s")

# ================================================== [E] note pins and mutations
if SKIP_CRT:
    print("== [E] skipped with --skip-crt")
else:
    print("== [E] note and gap-map pins")
    ROOT = pathlib.Path(__file__).resolve().parent
    NOTE = (ROOT / "x10-o5-res10-506.md").read_text()
    MAP = (ROOT / "m2-gap-map-506.md").read_text()

    def dec_ok(cell, exact):
        s = cell.strip()
        sgn = 1
        if s[:1] in "+-":
            sgn = -1 if s[0] == "-" else 1
            s = s[1:]
        if not re.fullmatch(r"\d+\.\d+", s):
            return False
        d = len(s.split(".")[1])
        val = sgn * Fr(int(s.replace(".", "")), 10 ** d)
        return abs(val - exact) < Fr(1, 2 * 10 ** d)

    def rows(text, ncells):
        out = {}
        for line in text.splitlines():
            if not line.strip().startswith("|"):
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) != ncells:
                continue
            nm = cells[0].strip("`")
            if nm in EXACT:
                out[nm] = cells
        return out

    def row_ok(nm, cells):
        ex = EXACT[nm]
        if cells[0] != "`%s`" % nm:
            return False
        if not all(dec_ok(cells[1 + i], v) for i, v in
                   enumerate([ex["P"], ex["P0"], ex["psi0"]])):
            return False
        m = re.fullmatch(r"([+-]\d+\.\d+) \((\d+)\)", cells[4])
        if not m or not dec_ok(m.group(1), ex["mg"]["psi"]):
            return False
        if int(m.group(2)) != min(ex["mg"]["M"], key=ex["mg"]["M"].get):
            return False
        if not dec_ok(cells[5], ex["mg"]["T_run"]) or not dec_ok(cells[6], ex["mg"]["T_exact"]):
            return False
        if cells[7] != ("none" if ex["ustar"] is None else str(ex["ustar"])):
            return False
        RED = ex["Phi"] > 0 and ex["ustar"] is not None
        RES2 = (not RED) and ex["P"] > Fr(1, 3)
        REDE = ex["ustar"] is not None
        RES3 = RES2 and not REDE
        exp = ["no (`RED`)" if RED else ("yes" if RES2 else "no"),
               "yes" if REDE else "no", "yes" if RES3 else "no"]
        return cells[8:11] == exp

    def table_ok(text):
        rr = rows(text, 11)
        if set(rr) != set(EXACT):
            return False
        return all(row_ok(nm, rr[nm]) for nm in EXACT)

    def display_ok(text):
        rr = rows(text, 7)
        if set(rr) != set(EXACT):
            return False
        for nm, cells in rr.items():
            ex = EXACT[nm]
            vals = [ex["S_sum"], ex["Phi"], ex["Sigma0"], ex["S1"],
                    P_LOC - ex["Sigma0"], ex["P0"]]
            if cells[0] != "`%s`" % nm or not all(dec_ok(cells[1 + i], v)
                                                 for i, v in enumerate(vals)):
                return False
        return True

    ck(table_ok(NOTE), "[E] note family table matches my exact masses at printed precision")
    ck(display_ok(NOTE), "[E] note display table matches my exact DPs")
    # mutations of the note are caught by the same parsers
    def first_row(text, ncells, nm):
        lines = text.splitlines()
        for j, line in enumerate(lines):
            if line.strip().startswith("|"):
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                if len(cells) == ncells and cells[0].strip("`") == nm:
                    return lines, j, cells
        return None, None, None

    nm = sorted(EXACT)[0]
    lines, j, cells = first_row(NOTE, 11, nm)
    cells2 = list(cells)
    cells2[1] = "%.15f" % (float(EXACT[nm]["P"]) + 1e-15)
    lines2 = list(lines)
    lines2[j] = "| " + " | ".join(cells2) + " |"
    ck(not table_ok("\n".join(lines2)), "[E] M1 a one-digit P mutation is caught")
    lines2 = list(lines)
    cells2 = list(cells)
    cells2[0] = "`%sZ`" % nm
    lines2[j] = "| " + " | ".join(cells2) + " |"
    ck(not table_ok("\n".join(lines2)), "[E] M2 a renamed row is caught")
    # gap-map label: exact ENTRY parse
    def e23_label(text):
        m = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", text, re.M | re.S)
        if not m:
            return None
        lab = re.search(r"^LABEL: (.*)$", m.group(1), re.M)
        node = re.search(r"^NODE: (.*)$", m.group(1), re.M)
        if not lab or not node:
            return None
        return node.group(1).strip(), lab.group(1).strip()

    ck(e23_label(MAP) == ("X10' slice (P-sound) at B=L", "OPEN"),
       "[E] O5 gap-map entry E23 is OPEN on the X10' slice")
    bad = MAP.replace("ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: OPEN",
                      "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: CLOSED", 1)
    ck(e23_label(bad) != ("X10' slice (P-sound) at B=L", "OPEN"),
       "[E] M3 the E23 OPEN -> CLOSED mutation is caught")
    # the res10 paragraph: every decimal must match my exact quantities
    m = re.search(r"\*\*Progress, not a closure \(2026-12-19, O5 res10 packet; "
                  r"unaudited\)\.\*\*(.*?)(?=\n\n)", MAP, re.S)
    ck(m is not None, "[E] the res10 gap-map paragraph exists")
    para = m.group(1) if m else ""
    decs = re.findall(r"-?\d+\.\d+", para)
    ex = EXACT["F_02_151"]
    exp_decs = ["%.9f" % float(C_THR), "0.588991910282", "0.5891",
                "%.6f" % float(ex["P"]), "%.6f" % float(ex["P0"]),
                "%.6f" % float((ex["P"] + Fr(1, 10)) / 2),
                "%.6f" % float(ex["psi0"])]
    if FULL:
        exp_decs += ["%.6f" % float(ex["mg"]["psi"]),
                     "%.6f" % float(EXACT["F_02_160"]["P"]),
                     "%.6f" % float(EXACT["F_02_160"]["mg"]["psi"]),
                     "%.6f" % float(EXACT["F_02_161"]["P"]),
                     "%.6f" % float(EXACT["F_02_161"]["mg"]["psi"])]
    if FULL:
        ck(decs == exp_decs, "[E] gap-map res10 paragraph decimals == my exact values")
    else:
        ck(len(decs) >= len(exp_decs) and decs[:len(exp_decs)] == exp_decs,
           "[E] gap-map res10 paragraph decimals (F_02_151 part) == my exact values")
    # prose tokens of the note
    flat = re.sub(r"\s+", " ", NOTE)
    m = re.search(r"sqrt\(ln 2/800\) = ([0-9.]+)\.\.\.", flat)
    ck(m is not None and m.group(1) == "0.029435250",
       "[E] P1 s token == 0.029435250")
    m = re.search(r"c = 2 - 2 p_loc \+ 1/10 = ([0-9.]+)\.\.\.", flat)
    ck(m is not None and m.group(1) == "0.559556659718820",
       "[E] P2 c token == 0.559556659718820")
    m = re.search(r"c \+ s <= ([0-9.]+)\.\.\.", flat)
    ck(m is not None and m.group(1) == "0.588991910282",
       "[E] P3 c+s token == 0.588991910282")
    m = re.search(r"width to the res7 constant is `?([0-9.]+)\.\.\.", flat)
    ck(m is not None and m.group(1) == "0.000108089718",
       "[E] P4 sliver width token == 0.000108089718")
    m = re.search(r"It is false at `F_02_151`: `P = ([0-9.]+)`, `P_0 = ([0-9.]+) > "
                  r"([0-9.]+) = \(P \+ 1/10\)/2` by `([0-9.]+)`, with "
                  r"`Psi_0 = ([+-][0-9.]+) > 0`", flat)
    ck(m is not None and dec_ok(m.group(1), ex["P"]) and dec_ok(m.group(2), ex["P0"])
       and dec_ok(m.group(3), (ex["P"] + Fr(1, 10)) / 2)
       and dec_ok(m.group(4), ex["P0"] - (ex["P"] + Fr(1, 10)) / 2)
       and dec_ok(m.group(5), ex["psi0"]),
       "[E] P5 Route-B refutation tokens parse to my exact values")
    m = re.search(r"`F_02_151` has `Psi = ([+-][0-9.]+)` at `r = (\d+)` \("
                  r"`([0-9.]+)` times `s`\)", flat)
    ck(m is not None and dec_ok(m.group(1), ex["mg"]["psi"])
       and int(m.group(2)) == min(ex["mg"]["M"], key=ex["mg"]["M"].get)
       and m.group(3) == "1.5726", "[E] P6 Psi, argmin and 1.5726 s")
    m = re.search(r"P - c\s+= ([+-][0-9.]+)\.\.\.\s+\(the binding floor\)\s+"
                  r"Phi\s+= ([+-][0-9.]+)\.\.\.\s+"
                  r"2\(p_loc - Sigma0\) - P - 1/10 = ([+-][0-9.]+)\.\.\.\s+"
                  r"P - 2 S1 - 1/10\s+= ([+-][0-9.]+)\.\.\.", flat)
    ck(m is not None and all(dec_ok(m.group(i + 1), v) for i, v in
                            enumerate([ex["floors"]["P-c"], ex["floors"]["Phi"],
                                       ex["floors"]["Sigma0"], ex["floors"]["S1"]])),
       "[E] P7 the four floors of F_02_151 parse to my exact values")
    bad = NOTE.replace("0.029435250...", "0.029435251...", 1)
    m = re.search(r"sqrt\(ln 2/800\) = ([0-9.]+)\.\.\.", re.sub(r"\s+", " ", bad))
    ck(m is not None and m.group(1) != "0.029435250",
       "[E] M4 a mutation of the s token is caught")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
print("OK" if not FAILS else "FAILED")
sys.exit(0 if not FAILS else 1)
