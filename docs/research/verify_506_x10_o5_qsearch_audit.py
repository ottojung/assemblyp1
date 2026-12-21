#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-qsearch-506.md (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O5, slice B = L, L >= 400).

Written for the audit from the definitions; it shares no code with the packet's
verifier verify_506_x10_o5_qsearch.py or with the O5 machinery it imports.  My
own Aho-Corasick construction, my own dense integer trace, my own sparse step
application, my own sliding-window product, my own prime set, my own CRT, my own
F_J automaton DP, my own exhaustive enumeration of the literal read law for the
toys, and my own parser of the note and the gap map.

Blocks:
  [0] constants at L = 400: p_loc two ways, ln 2 brackets, s(400) brackets,
      c, z_need, the identity 1 - p_loc - z_need = (7/30 - s)/2 and the gate
      constant in (0.101949, 0.101950);
  [A] exact toys against exhaustive enumeration of the literal read law
      (dense trace == brute force P_d, Psi_0 = P - 2Q - 1/10, the target
      equivalence, the far-singleton reduction) and the Q-at-gate algebra on
      a rational grid;
  [F] the F_J thresholds M(15,15) = 169, M(15,0) = M(0,15) = 292,
      M(1,15) = 278, M(2,15) = 265;
  [V] the fast modular trace against the dense integer trace at a toy;
  [B] the structural RES' facts of the three family words;
  [C] the exact located masses by CRT over my own prime set in
      [2698xxx, 2699999], with every origin range- and residue-checked,
      P[N=0] + P[N=1] <= 1, and the exact P, P_0, Q, Psi_0, margins, T_exact;
  [D] the exact decisions and the imported controls;
  [E] the note table, the note statements and the O5 gap-map paragraph pinned
      by exact parsing, with semantic mutations shown to be caught.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the modular products, under the per-word bound n p^2 < 2^53 checked in [C].
No randomness.  Options (development aid only, off by default):
O5QSA_CACHE=<dir> resumable residue cache (cached primes re-validated by fresh
spot residues), O5QSA_CHUNK=<k> stop after k new primes per word,
O5QSA_JOBS=<j> residue workers (default 2, at most 2), --quick (a three-prime
smoke run without the note pins), --mutations (print the mutation record).
"""

import itertools
import json
import math
import os
import sys
from fractions import Fraction as Fr

import numpy as np

ALPH = "ACGT"
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-qsearch-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# ------------------------------------------------------- rigorous brackets
def atanh_bounds(z, terms):
    """Rigorous lo <= atanh(z) <= hi for 0 <= z < 1 (geometric tail)."""
    z = Fr(z)
    assert 0 <= z < 1
    z2 = z * z
    term = z
    lo = Fr(0)
    for k in range(terms):
        lo += term / (2 * k + 1)
        term *= z2
    hi = lo + (term / (2 * terms + 1)) / (1 - z2)
    return lo, hi


def ln2_bounds(terms=100):
    lo, hi = atanh_bounds(Fr(1, 3), terms)
    return 2 * lo, 2 * hi


def sqrt_bracket(x, digits=30):
    """(lo, hi) with lo^2 <= x <= hi^2, from an integer square root."""
    x = Fr(x)
    assert x >= 0
    scale = 10 ** digits
    q = x.numerator * scale * scale // x.denominator
    t = math.isqrt(q)
    return Fr(t, scale), Fr(t + 1, scale)


LN2_LO, LN2_HI = ln2_bounds()
P_LOC = Fr(19, 20) ** 16 * Fr(7, 4)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)


def s_bracket(L):
    lo, _ = sqrt_bracket(LN2_LO / (2 * L))
    _, hi = sqrt_bracket(LN2_HI / (2 * L))
    return lo, hi


S_LO, S_HI = s_bracket(400)
GATE_LO = (Fr(7, 30) - S_HI) / 2      # <= (7/30 - s)/2
GATE_HI = (Fr(7, 30) - S_LO) / 2      # >= (7/30 - s)/2


def z_need(s):
    return (C_THR + s - Fr(1, 3)) / 2


# --------------------------------------------------------------- the word
class Word:
    """A SING truth in Z coordinates: Z[t] = S[(p+t) % L], W_j = Z[-j..-j+w-1]."""

    def __init__(self, S, w=16):
        self.S = S
        self.L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not ones:
            raise ValueError("not SING")
        self.cnt = cnt
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.W = ["".join(self.Z[(i - j) % self.L] for i in range(w))
                  for j in range(w)]
        self.trans, self.outs = self._ac()

    def _ac(self):
        goto = [{}]
        out = [set()]
        for idx, pat in enumerate(self.W):
            node = 0
            for ch in pat:
                if ch not in goto[node]:
                    goto[node][ch] = len(goto)
                    goto.append({})
                    out.append(set())
                node = goto[node][ch]
            out[node].add(idx)
        n = len(goto)
        fail = [0] * n
        trans = [[0] * 4 for _ in range(n)]
        outs = [set() for _ in range(n)]
        dq = []
        for ci, ch in enumerate(ALPH):
            v = goto[0].get(ch, 0)
            trans[0][ci] = v
            if v:
                fail[v] = 0
                dq.append(v)
        head = 0
        while head < len(dq):
            v = dq[head]
            head += 1
            outs[v] = set(out[v]) | outs[fail[v]]
            for ci, ch in enumerate(ALPH):
                u = goto[v].get(ch)
                if u is not None:
                    fail[u] = trans[fail[v]][ci]
                    trans[v][ci] = u
                    dq.append(u)
                else:
                    trans[v][ci] = trans[fail[v]][ci]
        outs[0] = set(out[0])
        return trans, [frozenset(o) for o in outs]


def cyclic_runs(S):
    """Maximal cyclic runs as (letter, start, length), starting at position 0."""
    L = len(S)
    if len(set(S)) == 1:
        return [(S[0], 0, L)]
    cut = next(i for i in range(L) if S[i] != S[i - 1])
    runs = []
    i = 0
    while i < L:
        ch = S[(cut + i) % L]
        j = i
        while j < L and S[(cut + j) % L] == ch:
            j += 1
        runs.append((ch, (cut + i) % L, j - i))
        i = j
    return runs


def primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and S == S[:d] * (L // d):
            return False
    return True


def in_h16(S):
    L = len(S)
    wins = ["".join(S[(t + i) % L] for i in range(16)) for t in range(L)]
    return len(set(wins)) == L


def adjacent_runs(S, p):
    L = len(S)
    alpha = {}
    beta = {}
    for a in set(S):
        j = 0
        while j < 15 and S[(p - 1 - j) % L] == a:
            j += 1
        alpha[a] = j
        j = 0
        while j < 15 and S[(p + 1 + j) % L] == a:
            j += 1
        beta[a] = j
    return alpha, beta


def R_value(wd):
    """R(S) = sum_{d != 0} sum_j K(W_j^(d), W_j), exact."""
    L, w, p = wd.L, wd.w, wd.p
    S = wd.S
    R = Fr(0)
    for d in range(1, L):
        for j in range(w):
            dist = sum(1 for i in range(w)
                       if S[(p - j + i + d) % L] != S[(p - j + i) % L])
            R += Fr(19, 20) ** (w - dist) * Fr(1, 60) ** dist
    return R


def far_singleton(wd):
    for t in range(wd.L):
        if wd.cnt[wd.Z[t]] == 1 and min(t, wd.L - t) >= wd.w:
            return t
    return None


# ------------------------------------------------------------ dense trace
def matmul_int(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def dense_trace(wd):
    """(D[o], Wtr) with D[o] = T_o - W as integers (denominator 60^L)."""
    L, n, w = wd.L, len(wd.trans), wd.w

    def step(X, v, allow):
        out = [[0] * n for _ in range(n)]
        for s in range(n):
            row = out[s]
            for ci, ch in enumerate(ALPH):
                t = wd.trans[s][ci]
                ob = wd.outs[t]
                if ob and (allow is None or ob != frozenset({allow})):
                    continue
                wt = 57 if ch == wd.Z[v] else 1
                xt = X[t]
                for j in range(n):
                    row[j] += wt * xt[j]
        return out

    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    X = I
    for v in range(L - 1, -1, -1):
        X = step(X, v, None)
    Wtr = sum(X[i][i] for i in range(n))
    D = []
    for o in range(L):
        X = I
        for v in range(L - 1, -1, -1):
            d = (v - o) % L
            allow = (w - 1 - d) if d <= w - 1 else None
            X = step(X, v, allow)
        D.append(sum(X[i][i] for i in range(n)) - Wtr)
    return D, Wtr


# ------------------------------------------------------- brute-force toys
def brute(wd):
    """P_d by exhaustive enumeration of the literal read law."""
    L, w = wd.L, wd.w
    Pd = {}
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == wd.Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j in range(w):
                if all(y[(t + i) % L] == wd.W[j][i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return Pd


def toy_margins(wd, Pd):
    L, w = wd.L, wd.w
    Z = wd.Z
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    M = {}
    G = {}
    for r in range(w, L - w + 1):
        base = Z[r]
        G[r] = sum(Pd.get(d, Fr(0)) for d in range(1, L) if Z[(r - d) % L] == base)
        M[r] = P - 2 * (P - P0 - G[r]) - Fr(1, 10)
    return dict(P=P, P0=P0, psi0=2 * P0 - P - Fr(1, 10), M=M, G=G,
                T=min(G.values()) if G else None,
                psi=min(M.values()) if M else None)


# --------------------------------------------------------------- F_J DP
def first_m_le_third(J, mmax=380):
    """Least m with F_J(m) <= 1/3, by the exact automaton of the gen note.

    Weights over 60: truth letter a: 57; observed c*: 1; any other observed
    letter: 2 in aggregate (the gen-note convention; the four pinned thresholds
    of the note are reproduced with it).
    """
    J = frozenset(J)
    active = [[any(pend >= j and run >= 15 - j for j in J) for run in range(16)]
              for pend in range(17)]   # active[pend][run], pend = -1 is index 0
    states = {(0, -1, 0): 1}
    for m in range(1, mmax + 1):
        nxt = {}
        for (run, pend, found), wt in states.items():
            key = (min(15, run + 1), pend, found)          # observed a
            nxt[key] = nxt.get(key, 0) + 57 * wt
            act = 1 if pend >= 0 and active[pend][run] else 0
            f2 = min(2, found + act)
            key = (0, run, f2)                             # observed c*
            nxt[key] = nxt.get(key, 0) + wt
            key = (0, -1, f2)                              # other letters
            nxt[key] = nxt.get(key, 0) + 2 * wt
        states = nxt
        tot = 0
        for (run, pend, found), wt in states.items():
            act = 1 if pend >= 0 and active[pend][run] else 0
            if min(2, found + act) <= 1:
                tot += wt
        if 3 * tot <= 60 ** m:
            return m
    return None


MVAL_MEMO = {}


def Mval(alpha, beta, mmax=380):
    """Least m with F_{J(alpha,beta)}(m) <= 1/3, exact integer comparisons."""
    if (alpha, beta) in MVAL_MEMO:
        return MVAL_MEMO[(alpha, beta)]
    J = frozenset(range(15 - beta, alpha + 1))
    assert J
    res = first_m_le_third(J, mmax)
    MVAL_MEMO[(alpha, beta)] = res
    return res


# ------------------------------------------------------ fast modular trace
class Fast:
    def __init__(self, wd, p):
        self.wd = wd
        self.p = p
        self.n = n = len(wd.trans)
        self.idx = np.array(wd.trans, dtype=np.int64)
        self.allowed = {}
        for allow in list(range(wd.w)) + [None]:
            self.allowed[allow] = []
            for ch in range(4):
                self.allowed[allow].append(np.array([
                    (not wd.outs[wd.trans[s][ch]]) or
                    (allow is not None
                     and wd.outs[wd.trans[s][ch]] == frozenset({allow}))
                    for s in range(n)], dtype=bool))
        self.wcache = {}
        self.entries = {}
        self.right = {}
        for allow in list(range(wd.w)) + [None]:
            row = []
            for ch in range(4):
                tgt = self.idx[:, ch]
                perm = np.argsort(tgt, kind="stable")
                ts = tgt[perm]
                starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
                row.append((perm, starts, ts[starts]))
            self.right[allow] = row

    def weights(self, zv, allow, ch):
        key = (zv, allow, ch)
        wt = self.wcache.get(key)
        if wt is None:
            mask = self.allowed[allow][ch]
            wt = np.where(mask, 57 if ALPH[ch] == zv else 1, 0).astype(np.float64)
            self.wcache[key] = wt
        return wt

    def steps(self, zv, allow):
        key = (zv, allow)
        ent = self.entries.get(key)
        if ent is None:
            ent = [(ch, self.weights(zv, allow, ch)) for ch in range(4)]
            ent = [(ch, wt) for ch, wt in ent if wt.any()]
            self.entries[key] = ent
        return ent

    def step_raw(self, X, v, allow):
        out = None
        for ch, wt in self.steps(self.wd.Z[v], allow):
            term = wt[:, None] * X[self.idx[:, ch]]
            out = term if out is None else out + term
        return out

    def step(self, X, v, allow):
        return np.mod(self.step_raw(X, v, allow), self.p)

    def step_right(self, Y, v, allow):
        """Y @ A at position v, A the step matrix, by grouped column sums."""
        n = self.n
        out = np.zeros((n, n), dtype=np.float64)
        zv = self.wd.Z[v]
        for ch, (perm, starts, uniq) in enumerate(self.right[allow]):
            wt = self.weights(zv, allow, ch)
            if not wt.any():
                continue
            cols = (Y * wt[None, :])[:, perm]
            out[:, uniq] += np.add.reduceat(cols, starts, axis=1)
        return np.mod(out, self.p)

    def matmod(self, A, B):
        C = A @ B
        return np.mod(C, self.p)


def noout_mat(fast, v):
    """The no-output step matrix at v, built directly from its four entries."""
    n = fast.n
    M = np.zeros((n, n), dtype=np.float64)
    rows = np.arange(n)
    for ch, wt in fast.steps(fast.wd.Z[v], None):
        M[rows, fast.idx[:, ch]] += wt
    return np.mod(M, fast.p)


def residues(fast):
    """(T_o - W) mod p for every origin, and W mod p.

    Prefix and suffix products of the L no-output steps: for o in [0, L-w] the
    complement segment is the cyclic rotation SUF[o+w] @ PRE[o]; the 15
    wrapped origins o > L-w are the linear segments [o+w-L, o-1], assembled
    from the short left parts LP[a] = N_a...N_{w-1} and right parts
    RP[b] = N_w...N_b.
    """
    wd = fast.wd
    L, w, n = wd.L, wd.w, fast.n
    PRE = [None] * (L + 1)
    X = np.eye(n)
    for b in range(L + 1):
        PRE[b] = X
        if b < L:
            X = fast.step_right(X, b, None)
    SUF = [None] * (L + 1)
    X = np.eye(n)
    for a in range(L, -1, -1):
        SUF[a] = X
        if a >= 1:
            X = fast.step(X, a - 1, None)
    Wp = int(np.sum(np.diagonal(SUF[0]).astype(np.int64), dtype=np.int64)) % fast.p
    # short left/right parts for the wrapped origins
    LP = [None] * (w + 1)
    LP[w] = np.eye(n)
    for a in range(w - 1, -1, -1):
        LP[a] = fast.step(LP[a + 1], a, None)
    RP = {}
    X = np.eye(n)
    for b in range(w, L - 1):
        X = fast.step_right(X, b, None)
        RP[b] = X
    out = []
    segcache = {}
    for o in range(L):
        if o + w <= L:
            R = fast.matmod(SUF[o + w], PRE[o])
        else:
            a = o + w - L
            b = o - 1
            R = fast.matmod(LP[a], RP[b])
        key = "".join(wd.Z[(o + i) % L] for i in range(w))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n)
            for i in range(w - 1, -1, -1):
                Seg = fast.step_raw(Seg, (o + i) % L, w - 1 - i)
                if (w - 1 - i) % 4 == 3:
                    Seg = np.mod(Seg, fast.p)
            Seg = np.mod(Seg, fast.p)
            segcache[key] = Seg
        tr = int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64))
        out.append((tr - Wp) % fast.p)
    return out, Wp


# ----------------------------------------------------------- primes, CRT
def is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3):
        if nn % q == 0:
            return nn == q
    d = 5
    while d * d <= nn:
        if nn % d == 0 or nn % (d + 2) == 0:
            return False
        d += 6
    return True


def my_primes(top, bound):
    ps = []
    prod = 1
    nn = top if top % 2 == 1 else top - 1
    while prod <= bound:
        if nn < 2:
            raise RuntimeError("prime range exhausted")
        if is_prime(nn):
            ps.append(nn)
            prod *= nn
        nn -= 2
    return ps


def crt(rs, primes):
    x = 0
    M = 1
    for r, p in zip(rs, primes):
        inv = pow(M % p, -1, p)
        x += ((r - x) % p) * inv % p * M
        M *= p
    return x % M, M


# ------------------------------------------------------ exact word masses
PRIME_TOP = 2699999
PRIME_FLOOR = 2698300
# every O5 prime set on record (range, source); mine must be disjoint
RECORDED_PRIME_RANGES = [
    ((2796223, 2797961), "x10-o5-fs-506.md"),
    ((2798611, 2799991), "x10-o5-res14-506.md"),
    ((2598367, 2599999), "x10-o5-far2-506.md"),
    ((2398391, 2399993), "x10-o5-far2-506.md"),
    ((2098351, 2099963), "x10-o5-qsearch-506.md"),
    ((1997939, 1999993), "x10-o5-qbound-506.md"),
    ((1798133, 1799999), "x10-o5-qbound-506-review.md"),
    ((5348263, 5349997), "x10-o5-res10-506-review.md"),
    ((3498487, 3499999), "x10-o5-res11-506-review.md"),
    ((3198421, 3199997), "x10-o5-res12-506-review.md"),
    ((2998313, 2999999), "x10-o5-res13-506-review.md"),
    ((999000, 999983), "x10-o5-res4-506-review.md (descends from 999983)"),
]

FAMILY = [
    ("Y105", "A" * 2 + "C" + "A" * 105 + "G" + "T" * 291),
    ("Y110", "A" * 2 + "C" + "A" * 110 + "G" + "T" * 286),
    ("Y120", "A" * 2 + "C" + "A" * 120 + "G" + "T" * 276),
]
FAR_DIST = {"Y105": 106, "Y110": 111, "Y120": 121}
EXACT = {}
CACHE_SPOTS = [0]


def margins_from_origins(wd, xd, Wint):
    """Exact margins from integer origin masses xd over 60^L."""
    L = wd.L
    Z = wd.Z
    den = 60 ** L
    X = sum(xd.values())
    P0 = xd.get(0, 0)
    xarr = [xd.get(i, 0) for i in range(L)]
    pref = [0] * (L + 1)
    for i in range(L):
        pref[i + 1] = pref[i] + xarr[i]
    runs_by_letter = {}
    for ch, start, ln in cyclic_runs(Z):
        runs_by_letter.setdefault(ch, []).append((start, ln))

    def circ(start, ln):
        start %= L
        if ln <= 0:
            return 0
        if start + ln <= L:
            return pref[start + ln] - pref[start]
        return (pref[L] - pref[start]) + pref[(start + ln) % L]

    M = {}
    G = {}
    for r in range(wd.w, L - wd.w + 1):
        # Good(r) = {d != 0 : Z[r-d] = Z[r]}, over every position of that letter
        g = -xarr[0]
        for start, ln in runs_by_letter[Z[r]]:
            g += circ(r - (start + ln - 1), ln)
        G[r] = g
        M[r] = X - 2 * (X - P0 - g) - den // 10
    return dict(P=Fr(X, den), P0=Fr(P0, den),
                psi0=Fr(2 * P0 - X - den // 10, den),
                M={r: Fr(M[r], den) for r in M},
                G={r: Fr(G[r], den) for r in G},
                T=Fr(min(G.values()), den), psi=Fr(min(M.values()), den),
                W=Fr(Wint, den), X=X)


def _job(job):
    nm, S, primes, saved, limit, quick, path = job
    wd = Word(S)
    fast = Fast(wd, primes[0])
    out = dict(saved)
    done = 0
    for p in primes:
        if p in out:
            continue
        fast.p = p
        r, wp = residues(fast)
        out[p] = [r, wp]
        done += 1
        if path:
            # durable progress: the cache survives an external kill
            tmp = path + ".tmp"
            json.dump({str(k): v for k, v in out.items()}, open(tmp, "w"))
            os.replace(tmp, path)
        if limit and done >= limit:
            break
    return nm, out


def run_family(primes, quick=False):
    cache_dir = os.environ.get("O5QSA_CACHE")
    chunk = int(os.environ.get("O5QSA_CHUNK", "0"))
    jobs_n = 1 if quick else min(2, max(1, int(os.environ.get("O5QSA_JOBS", "2"))))
    tasks = []
    for nm, S in FAMILY:
        wd = Word(S)
        check(wd.L == 400, "[C] %s has length 400" % nm)
        check(far_singleton(wd) is not None,
              "[C] %s is a far-singleton word" % nm)
        check(len(wd.trans) == 178, "[C] %s has 178 AC states" % nm)
        check(len(wd.trans) * max(primes) ** 2 < 2 ** 53,
              "[C] %s exactness bound n p^2 < 2^53" % nm)
        saved = {}
        path = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
            path = os.path.join(cache_dir, nm + ".json")
            if os.path.exists(path):
                saved = {int(k): v for k, v in json.load(open(path)).items()}
        tasks.append((nm, S, primes, saved, path))
    # fresh re-validation of cached residues
    for nm, S, primes, saved, path in tasks:
        if saved:
            wd = Word(S)
            for p in primes[:2]:
                if p in saved:
                    fast = Fast(wd, p)
                    r, wp = residues(fast)
                    check(saved[p] == [r, wp],
                          "[C] %s cached residue at %d revalidated" % (nm, p))
                    CACHE_SPOTS[0] += 1
    jobs = [(nm, S, primes, saved, chunk, quick, path)
            for nm, S, primes, saved, path in tasks]
    results = {}
    if jobs_n == 2 and len(jobs) == 3:
        import concurrent.futures
        with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
            for nm, out in ex.map(_job, jobs):
                results[nm] = out
    else:
        for job in jobs:
            nm, out = _job(job)
            results[nm] = out
    incomplete = False
    for nm, S, primes, saved, path in tasks:
        out = results[nm]
        if path:
            tmp = path + ".tmp"
            json.dump({str(k): v for k, v in out.items()}, open(tmp, "w"))
            os.replace(tmp, path)
        if any(p not in out for p in primes):
            incomplete = True
    if incomplete:
        return False
    prod = 1
    for p in primes:
        prod *= p
    for nm, S, primes, saved, path in tasks:
        out = results[nm]
        wd = Word(S)
        xd = {}
        for o in range(400):
            x, _ = crt([out[p][0][o] for p in primes], primes)
            check(x < 60 ** 400, "[C] %s origin %d in a priori range" % (nm, o))
            check(all(x % p == out[p][0][o] for p in primes),
                  "[C] %s origin %d residue re-check" % (nm, o))
            if x:
                xd[o] = x
        Wex, _ = crt([out[p][1] for p in primes], primes)
        check(Wex < 60 ** 400, "[C] %s no-hit trace in range" % nm)
        check(all(Wex % p == out[p][1] for p in primes),
              "[C] %s no-hit residue re-check" % nm)
        check(len(xd) <= 400, "[C] %s at most L nonzero origin masses" % nm)
        m = margins_from_origins(wd, xd, Wex)
        check(m["P"] + m["W"] <= 1, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
              "[C] %s margin identity" % nm)
        check(m["T"] == 0 and m["psi"] == m["psi0"],
              "[C] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        EXACT[nm] = dict(wd=wd, xd=xd, **m)
    return True


# ------------------------------------------------------------- constants
def block_constants():
    check(P_LOC == Fr(19, 20) ** 16 * Fr(7, 4), "[0] p_loc definition")
    check(P_LOC == 16 * Fr(19, 20) ** 16 - 15 * Fr(19, 20) ** 17,
          "[0] p_loc two ways")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI < Fr(693148, 10 ** 6), "[0] ln 2 brackets")
    check(S_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S_HI ** 2,
          "[0] s(400) bracket by squaring")
    check(Fr(29435, 10 ** 6) < S_LO < S_HI < Fr(29436, 10 ** 6),
          "[0] s(400) in (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
          "[0] c = 0.559556...")
    for s in (S_LO, S_HI):
        check(1 - P_LOC - z_need(s) == (Fr(7, 30) - s) / 2,
              "[0] identity 1 - p_loc - z_need = (7/30 - s)/2")
    check(Fr(127829, 10 ** 6) < z_need(S_LO) < z_need(S_HI) < Fr(127830, 10 ** 6),
          "[0] z_need = 0.127829... at L = 400")
    check(Fr(101949, 10 ** 6) < GATE_LO < GATE_HI < Fr(101950, 10 ** 6),
          "[0] gate constant in (0.101949, 0.101950)")
    check(GATE_LO > Fr(1, 10), "[0] the gate constant exceeds 1/10")
    check(Fr(13, 60) + S_HI / 2 < Fr(2314, 10 ** 4),
          "[0] the P_0 line at the gate is below 0.2314")


# ----------------------------------------------------------------- toys
TOYS = [("AACGA", 2), ("AACGAA", 2), ("AACGTAC", 2), ("AACGTACG", 3)]


def block_toys():
    for S, w in TOYS:
        wd = Word(S, w)
        D, Wtr = dense_trace(wd)
        den = 60 ** wd.L
        Pd_tr = {o: Fr(D[o], den) for o in range(wd.L) if D[o]}
        Pd = brute(wd)
        tag = "[A] toy %s w=%d" % (S, w)
        check(Pd_tr == Pd, tag + " dense trace == brute force P_d")
        m = toy_margins(wd, Pd)
        s_toy = Fr(1, 50)
        Q = m["P"] - m["P0"]
        check(m["psi0"] == m["P"] - 2 * Q - Fr(1, 10),
              tag + " Psi_0 = P - 2Q - 1/10")
        check((m["psi0"] > s_toy) == (Q < (m["P"] - Fr(1, 10) - s_toy) / 2),
              tag + " target equivalence")
        if far_singleton(wd) is not None:
            check(m["T"] == 0 and m["psi"] == m["psi0"],
                  tag + " far singleton: T_exact = 0, Psi = Psi_0")
    # exact algebra of the Q-at-gate criterion on a rational grid
    for P in (Fr(1, 3), Fr(1, 3) + Fr(1, 100), Fr(7, 20), Fr(3, 5)):
        for P0 in (Fr(1, 5), Fr(1, 4), Fr(3, 10), Fr(1, 2)):
            if P0 > P:
                continue
            for s in (Fr(1, 50), Fr(29, 1000)):
                Q = P - P0
                psi0 = 2 * P0 - P - Fr(1, 10)
                check(psi0 == P - 2 * Q - Fr(1, 10), "[A] Q form on the grid")
                check((psi0 > s) == (Q < (P - Fr(1, 10) - s) / 2),
                      "[A] equivalence on the grid")
                if psi0 <= s and P > Fr(1, 3):
                    check(Q >= (P - Fr(1, 10) - s) / 2,
                          "[A] Psi_0 <= s gives Q >= (P-1/10-s)/2")
                    check(Q > (Fr(7, 30) - s) / 2, "[A] box lower end")
                    check((P - Fr(1, 10) - s) / 2 - (Fr(7, 30) - s) / 2
                          == (P - Fr(1, 3)) / 2, "[A] window width")
                if P > Fr(1, 3) and Q <= (Fr(7, 30) - s) / 2:
                    check(psi0 > s, "[A] Q <= gate at P > 1/3 implies Psi_0 > s")
                if Q > (Fr(7, 30) - s) / 2 and P > Fr(1, 3):
                    check(P0 < P - (Fr(7, 30) - s) / 2,
                          "[A] Q > gate forces P_0 below the line")
    check((Fr(7, 30) - Fr(1, 50)) / 2 == (Fr(1, 3) - Fr(1, 10) - Fr(1, 50)) / 2,
          "[A] the window collapses at P = 1/3")


def block_fj():
    check(Mval(15, 15) == 169, "[F] M(15,15) = 169")
    check(Mval(15, 0) == 292 and Mval(0, 15) == 292,
          "[F] M(15,0) = M(0,15) = 292")
    check(Mval(1, 15) == 278, "[F] M(1,15) = 278")
    check(Mval(2, 15) == 265, "[F] M(2,15) = 265")


def block_validate():
    """The fast modular trace against the dense integer trace at a toy, and the
    full pipeline (fast residues -> CRT -> margins) against brute force."""
    primes = [2699999, 2699989, 2699981]
    for S, w in (("AACGTAC", 2), ("AACGTACG", 3), ("AACGAA", 2)):
        wd = Word(S, w)
        D, Wtr = dense_trace(wd)
        for p in primes[:2]:
            fast = Fast(wd, p)
            r, wp = residues(fast)
            check([x % p for x in D] == r,
                  "[V] %s fast == dense mod %d origins" % (S, p))
            check(Wtr % p == wp, "[V] %s fast == dense mod %d no-hit" % (S, p))
        prod = 1
        for p in primes:
            prod *= p
        if prod > 60 ** wd.L:
            res = []
            ws = []
            for p in primes:
                r, wp = residues(Fast(wd, p))
                res.append(r)
                ws.append(wp)
            xd = {}
            for o in range(wd.L):
                x, _ = crt([r[o] for r in res], primes)
                if x:
                    xd[o] = x
            Wex, _ = crt(ws, primes)
            mg = margins_from_origins(wd, xd, Wex)
            tb = toy_margins(wd, brute(wd))
            check(mg["psi0"] == tb["psi0"] and mg["psi"] == tb["psi"]
                  and mg["T"] == tb["T"] and mg["P"] == tb["P"],
                  "[V] %s residues + CRT + margins == brute force" % S)


# ------------------------------------------------------------- structure
def block_structure():
    expect_runs = {
        "Y105": [("A", 2), ("C", 1), ("A", 105), ("G", 1), ("T", 291)],
        "Y110": [("A", 2), ("C", 1), ("A", 110), ("G", 1), ("T", 286)],
        "Y120": [("A", 2), ("C", 1), ("A", 120), ("G", 1), ("T", 276)],
    }
    for nm, S in FAMILY:
        wd = Word(S)
        tag = "[B] %s" % nm
        check(wd.cnt[wd.c] == 1 and wd.c == "C" and wd.p == 2,
              tag + " SING with c* = C at p = 2")
        check(primitive(S), tag + " primitive")
        check(not in_h16(S), tag + " outside H^(16)")
        runs = [(ch, ln) for ch, _, ln in cyclic_runs(S)]
        check(runs == expect_runs[nm], tag + " exact cyclic runs")
        q = far_singleton(wd)
        check(q is not None and min(q, wd.L - q) == FAR_DIST[nm],
              tag + " far singleton at distance %d" % FAR_DIST[nm])
        R = R_value(wd)
        check(R > Fr(3, 8), tag + " R > 3/8 exactly")
        alpha, beta = adjacent_runs(S, wd.p)
        check(alpha["A"] == 2 and beta["A"] == 15,
              tag + " alpha_A = 2, beta_A = 15")
        check(alpha["T"] == 0 and beta["T"] == 0 and alpha["G"] == 0
              and beta["G"] == 0, tag + " T, G not adjacent to p")
        active = [a for a in "ACGT" if a != wd.c and alpha[a] + beta[a] >= 15]
        check(active == ["A"], tag + " only A is ARC-active")
        maxrun = {}
        for ch, _, ln in cyclic_runs(S):
            maxrun[ch] = max(maxrun.get(ch, 0), ln)
        check(Mval(alpha["A"], beta["A"]) == 265, tag + " M(2,15) = 265")
        check(maxrun["A"] < 265, tag + " ARC fails (A-runs below M(2,15))")
        check(len(set(wd.W[15][:15])) > 1, tag + " W_15 is not a constant 15-run")
        any_a1 = any(set(wd.W[15][:15]) == {a1} for a1 in "ACGT")
        check(not any_a1, tag + " W_15 != a1^15 c* for every a1")
        clean = any(a != wd.c and alpha[a] == 15 and beta[a] == 15
                    for a in "ACGT")
        check(not clean, tag + " SPLITCLEAN premise empty")


# -------------------------------------------------------------- decisions
CONTROLS = [
    ("F1_139", Fr("0.337649816806154"), Fr("0.243783612145615"), 400),
    ("F1_140", Fr("0.335228692430462"), Fr("0.241562960123128"), 400),
    ("F1_141", Fr("0.332823659837399"), Fr("0.239362536266766"), 400),
    ("W_hi", Fr("0.382081604771662"), Fr("0.285308776230073"), 400),
    ("W_lo", Fr("0.303814505127024"), Fr("0.213282980106512"), 400),
    ("X6080", Fr("0.410281486946032"), Fr("0.313971852066425"), 400),
    ("B_139", Fr("0.333930279088679"), Fr("0.240493682408931"), 500),
    ("B_151", Fr("0.306209681913897"), Fr("0.215483337656947"), 500),
]


def gate_lo_at(Lx):
    if Lx == 400:
        return GATE_LO
    _, shi = s_bracket(Lx)
    return (Fr(7, 30) - shi) / 2


def block_decisions():
    for nm, _ in FAMILY:
        e = EXACT[nm]
        tag = "[D] %s" % nm
        check(e["P"] > Fr(1, 3), tag + " above the gate")
        check(e["psi0"] > S_HI, tag + " Psi_0 > s")
        Q = e["P"] - e["P0"]
        check(Q < GATE_LO, tag + " Q below (7/30 - s)/2")
        check(GATE_LO - Q > Fr(4, 1000), tag + " Q below the gate by > 0.004")
        check(not (e["P"] > Fr(1, 3) and e["psi"] <= S_LO),
              tag + " not a RES''' member")
    qs = {nm: EXACT[nm]["P"] - EXACT[nm]["P0"] for nm, _ in FAMILY}
    check(qs["Y105"] > qs["Y110"] > qs["Y120"],
          "[D] exact Q strictly ordered Y105 > Y110 > Y120")
    for nm, P, P0, Lx in CONTROLS:
        Q = P - P0
        check(Q < gate_lo_at(Lx), "[D] control %s below its gate constant" % nm)
        if P > Fr(1, 3):
            check(Q < GATE_LO,
                  "[D] control %s (above gate) below the L = 400 gate" % nm)


# ------------------------------------------------------------- note pins
def dec_ok(cell, exact):
    tok = cell.strip().replace("`", "").lstrip("+")
    if "." not in tok:
        return False
    neg = tok.startswith("-")
    if neg:
        tok = tok[1:]
    ip, fp = tok.split(".")
    if not (ip.isdigit() and fp.isdigit() and fp):
        return False
    k = len(fp)
    val = Fr(int(ip + fp), 10 ** k)
    if neg:
        val = -val
    return val == Fr(round(exact * 10 ** k), 10 ** k)


def note_rows(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        rows.setdefault(cells[0].strip().strip("`"), []).append(cells)
    return rows


def gap_para(text, marker):
    idx = text.find(marker)
    if idx < 0:
        return None
    start = text.rfind("\n\n", 0, idx)
    start = 0 if start < 0 else start + 2
    end = text.find("\n\n", idx)
    return text[start:] if end < 0 else text[start:end]


def decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:()[]")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def norm(text):
    return " ".join(text.split())


STATEMENTS = {
    "Y105 = A^2 C A^105 G T^291": 2,
    "Y110 = A^2 C A^110 G T^286": 2,
    "Y120 = A^2 C A^120 G T^276": 2,
    "no word is a `RES'''` member and no word has `Q > (7/30 - s)/2`": 1,
    "The exact range of this packet is the three-word family of Definition 3.1": 1,
    "`Y120` is exactly the audited `W_hi` of [x10-o5-fs-506.md](x10-o5-fs-506.md)": 1,
    "O5 stays **OPEN**": 3,
}


def statements_ok(text):
    nt = norm(text)
    return {st: (nt.count(st) == k) for st, k in STATEMENTS.items()}


def table_ok(text):
    rows = note_rows(text)
    keys = set(rows)
    if keys != {"Y105", "Y110", "Y120"}:
        return False
    for nm, _ in FAMILY:
        e = EXACT[nm]
        cells = rows[nm][0]
        if len(cells) != 10:
            return False
        Q = e["P"] - e["P0"]
        if not (dec_ok(cells[1], e["P"]) and dec_ok(cells[2], e["P0"])
                and dec_ok(cells[3], Q) and dec_ok(cells[4], e["psi0"])
                and dec_ok(cells[5], e["T"]) and dec_ok(cells[6], e["W"])):
            return False
        if cells[7] != "yes" or cells[8] != "yes" or cells[9] != "no":
            return False
    return True


def gappara_ok(gtext):
    para = gap_para(gtext, "x10-o5-qsearch-506.md")
    if para is None:
        return False
    decs = decimals(para)
    exp = [EXACT[nm]["P"] - EXACT[nm]["P0"] for nm, _ in FAMILY]
    if len(decs) != len(exp):
        return False
    if not all(dec_ok(tok, ex) for tok, ex in zip(decs, exp)):
        return False
    if para.count("stays **OPEN**") != 2:
        return False
    if "unaudited" not in para or "Progress, not a closure" not in para:
        return False
    return True


def mutate(text, old, new):
    assert text.count(old) >= 1, "mutation target absent: %r" % old
    return text.replace(old, new, 1)


def block_note(quick=False):
    text = open(NOTE).read()
    gtext = open(GAPMAP).read()
    check(table_ok(text), "[E] note table pinned cell by cell")
    check(gappara_ok(gtext), "[E] gap-map paragraph pinned (decimals, OPEN, unaudited)")
    st = statements_ok(text)
    for key, val in st.items():
        check(val, "[E] statement pinned: %s" % key[:60])
    if quick:
        return
    rows = note_rows(text)
    line105 = next(ln for ln in text.splitlines() if ln.startswith("| `Y105` |"))
    line110 = next(ln for ln in text.splitlines() if ln.startswith("| `Y110` |"))
    cell_q = rows["Y105"][0][3]
    para = gap_para(gtext, "x10-o5-qsearch-506.md")
    pdec = decimals(para)[0]
    mutations = [
        ("M1 row label", text, "| `Y105` |", "| `Y106` |", lambda t: not table_ok(t)),
        ("M2 P cell", text, rows["Y105"][0][1],
         rows["Y105"][0][1][:-1] + ("0" if rows["Y105"][0][1][-1] != "0" else "1"),
         lambda t: not table_ok(t)),
        ("M3 Q cell", text, line105,
         line105.replace(cell_q, cell_q[:-1] + ("0" if cell_q[-1] != "0" else "1"), 1),
         lambda t: not table_ok(t)),
        ("M4 Psi_0 cell", text, rows["Y105"][0][4],
         rows["Y105"][0][4][:-1] + ("0" if rows["Y105"][0][4][-1] != "0" else "1"),
         lambda t: not table_ok(t)),
        ("M5 T_exact cell", text, "| 0.000000 |", "| 0.000001 |",
         lambda t: not table_ok(t)),
        ("M6 P[N=0] cell", text, rows["Y105"][0][6],
         rows["Y105"][0][6][:-1] + ("0" if rows["Y105"][0][6][-1] != "0" else "1"),
         lambda t: not table_ok(t)),
        ("M7 decision cell", text, line105,
         line105.replace("| yes | yes | no |", "| yes | no | no |", 1),
         lambda t: not table_ok(t)),
        ("M8 gap OPEN label", gtext, para,
         mutate(para, "stays **OPEN**", "stays **CLOSED**"),
         lambda t: not gappara_ok(t)),
        ("M9 gap decimal", gtext, pdec,
         pdec[:-1] + ("0" if pdec[-1] != "0" else "1"),
         lambda t: not gappara_ok(t)),
        ("M10 gap unaudited", gtext, para,
         mutate(para, "unaudited", "audited"),
         lambda t: not gappara_ok(t)),
        ("M11 statement RES'''", text,
         "no word is a `RES'''` member and no word has `Q > (7/30 - s)/2`",
         "every word is a `RES'''` member and some word has `Q > (7/30 - s)/2`",
         lambda t: not statements_ok(t)["no word is a `RES'''` member and no word has `Q > (7/30 - s)/2`"]),
        ("M12 statement O5 OPEN", text, "O5 stays **OPEN**", "O5 stays **CLOSED**",
         lambda t: not statements_ok(t)["O5 stays **OPEN**"]),
        ("M13 word definition", text, "A^105 G T^291", "A^106 G T^291",
         lambda t: not statements_ok(t)["Y105 = A^2 C A^105 G T^291"]),
        ("M14 range statement", text, "the three-word family",
         "the four-word family",
         lambda t: not statements_ok(t)["The exact range of this packet is the three-word family of Definition 3.1"]),
    ]
    caught = 0
    for name, base, old, new, detector in mutations:
        bad = mutate(base, old, new)
        ok = detector(bad)
        check(ok, "[E] mutation %s is caught" % name)
        caught += 1
        print("mutation %-22s caught=%s" % (name, ok))
    print("mutations: %d of %d caught" % (caught, len(mutations)))


# ------------------------------------------------------------------ main
def main():
    quick = "--quick" in sys.argv
    block_constants()
    block_toys()
    block_fj()
    block_validate()
    block_structure()
    primes = my_primes(PRIME_TOP, 60 ** 400)
    if quick:
        primes = primes[:3]
    # the prime set
    prod = 1
    for p in primes:
        prod *= p
    check(min(primes) >= PRIME_FLOOR and max(primes) <= PRIME_TOP,
          "[C] my prime set lies in [%d, %d]" % (PRIME_FLOOR, PRIME_TOP))
    check(len(set(primes)) == len(primes), "[C] primes distinct")
    check(all(is_prime(p) for p in primes), "[C] primality of every prime")
    for (lo, hi), src in RECORDED_PRIME_RANGES:
        check(max(primes) < lo or min(primes) > hi,
              "[C] disjoint from the recorded O5 set %s" % src)
    check((60 ** 400).bit_length() == 2363, "[C] 60^400 needs 2363 bits")
    if not quick:
        check(len(primes) == 111, "[C] exactly 111 primes")
        check(min(primes) == 2698303, "[C] smallest prime pinned at 2698303")
        check(max(primes) == 2699999, "[C] largest prime pinned at 2699999")
        check(prod > 60 ** 400, "[C] prime product exceeds 60^400")
        check(prod.bit_length() == 2372, "[C] prime product is 2372 bits")
        # the packet's prime set, regenerated from its stated rule (descend
        # from 2099999 until the product exceeds 60^400)
        pps = my_primes(2099999, 60 ** 400)
        pprod = 1
        for p in pps:
            pprod *= p
        check(len(pps) == 113 and min(pps) == 2098351 and max(pps) == 2099963,
              "[C] the packet's 113-prime set regenerates exactly")
        check(pprod.bit_length() == 2374 and pprod > 60 ** 400,
              "[C] the packet's prime product is 2374 bits above 60^400")
    ok = run_family(primes, quick)
    if not ok:
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        print("INCOMPLETE (residue pass stopped early; rerun to continue)")
        return 2
    if not quick:
        block_decisions()
        block_note()
        if CHECKS != 2695 + CACHE_SPOTS[0]:
            FAILS.append("[all] total check count %d != %d"
                         % (CHECKS, 2695 + CACHE_SPOTS[0]))
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
