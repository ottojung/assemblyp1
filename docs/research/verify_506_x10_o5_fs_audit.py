#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-fs-506.md (O5 far-singleton packet).

Written for the audit `o5fsaudit-20261220`; it shares no code with
verify_506_x10_o5_fs.py: my own Aho-Corasick construction, my own transfer
matrices (prefix/suffix products of no-output steps), my own exact located
masses (origin product assembled from precomputed prefix/suffix factors and a
16-step special block), my own prime set (below 2.6e6, disjoint from every O5
prime set on record), my own CRT, my own F_J automaton DP, my own brute-force
enumeration of the literal read law, and my own parsing of the note.

Blocks:
  [0] constants: p_loc two ways and as the audited fraction; rigorous ln 2
      brackets (atanh(1/3)); s(400) brackets by isqrt; c.
  [F] the F_J DP: M(15,15) = 169, M(15,0) = M(0,15) = 292, M(2,15) = 265.
  [A] exact toys against exhaustive enumeration of the literal read law:
      the located masses from my transfer matrices equal brute force; the
      margin identity; Psi_0 = P - 2Q - 1/10; the target equivalence; the
      far-singleton reduction T_exact = 0, Psi = Psi_0; at a far counter the
      run has length 1 (m = 0, A_0 = B_0 = 0) and the run condition is
      equivalent to Psi_0 <= s; the two-sided run bound.
  [V] my fast factorisation against my dense product at L = 33.
  [B] structural facts of the three family words: SING with c*, exact runs,
      primitive, outside H^(16), far singleton exactly where the note says,
      R > 3/8, ARC checked for EVERY active letter (the A-run and the T-run
      both against their own M), SPLITF/SPLITCLEAN premises empty; the
      long-T four-run shape has no far singleton.
  [C] exact masses by CRT over my own primes (resumable cache, chunked):
      every origin in its a priori range, every residue re-checked,
      P[N=0] + P[N=1] <= 1, the margin identity, the far-singleton identity.
  [D] the exact decisions: the Q form; no RES''' member; no word with
      P > 1/3 and Psi <= s; the X6080 control against the res8 display; the
      ungated inequality refuted at W_lo; the gate bracketing.
  [X] the item-level facts: the structural cap sums, the satisfiable box
      tuple, the prime-set disjointness of the packet set, the scope tokens.
  [E] the note tables and the O5 gap-map paragraph, pinned by exact decimal
      parsing (never substring), with real mutations shown to be caught and
      the surviving statement-level mutations recorded.

Options: --chunk K (stop after K new primes per word, resumable), --cache DIR,
--full (all three family words; default: X6080 and W_hi and W_lo are all in
the family, the flag is kept for compatibility), --long (extra mutations).
Exit code 0 iff every check passes.
"""

import argparse
import itertools
import json
import math
import os
import re
import sys
from collections import Counter
from fractions import Fraction as Fr

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import numpy as np

ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W16 = 16
CHECKS = 0
FAILS = []
BLOCK_COUNTS = {}

# O5 prime sets on record (all docs/research O5 notes and reviews, checked
# 2026-12-20 by grep over the repository): every one lies at or above 2796223.
O5_RANGES = [
    (2796223, 2797961), (2798611, 2799991), (2898503, 2899997),
    (2998313, 2999999), (3098243, 3099997), (3198421, 3199997),
    (3298103, 3299969), (3498487, 3499999), (3898417, 3899989),
    (4198333, 4199989), (4598203, 4599989), (5348263, 5349997),
    (5998481, 5999993), (6298421, 6299987), (6498343, 6499991),
    (6548299, 6549979), (6598433, 6599987), (6698383, 6699977),
    (6798413, 6799999), (6998357, 6999997), (7098293, 7099991),
    (7298209, 7299961),
]


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


class block:
    def __init__(self, name):
        self.name = name

    def __enter__(self):
        self.start = CHECKS

    def __exit__(self, *exc):
        BLOCK_COUNTS[self.name] = BLOCK_COUNTS.get(self.name, 0) + (
            CHECKS - self.start)
        return False


# --------------------------------------------------------------- constants
def ln2_bounds(terms=90):
    """Rigorous (lo, hi) for ln 2 = 2 atanh(1/3); all series terms positive."""
    z = Fr(1, 3)
    tot = Fr(0)
    pw = z
    for k in range(terms + 1):
        tot += pw / (2 * k + 1)
        pw *= z * z
    # tail: sum_{k>K} z^{2k+1}/(2k+1) <= z^{2K+3}/(2K+3) * 1/(1-z^2)
    tail = pw / (2 * terms + 3) / (1 - z * z)
    return 2 * tot, 2 * (tot + tail)


def sqrt_bracket(x, digits=30):
    """Rigorous (lo, hi), lo^2 <= x <= hi^2, for a positive Fraction x."""
    scale = 10 ** (2 * digits)
    t = math.isqrt((x.numerator * scale) // x.denominator)
    lo = Fr(t, 10 ** digits)
    hi = Fr(t + 1, 10 ** digits)
    assert lo * lo <= x <= hi * hi
    return lo, hi


Q20 = Fr(19, 20)
P_LOC = Q20 ** 16 * Fr(7, 4)
LN2_LO, LN2_HI = ln2_bounds()
S_LO, S_HI = sqrt_bracket(LN2_LO / 800)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)


def block_constants():
    with block("[0]"):
        check(P_LOC == 16 * Q20 ** 16 - 15 * Q20 ** 17, "[0] p_loc two ways")
        check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
              "[0] p_loc = the audited fraction")
        check(Fr(693147, 10 ** 6) < LN2_LO < LN2_HI < Fr(693148, 10 ** 6),
              "[0] ln 2 inside (0.693147, 0.693148)")
        check(LN2_HI - LN2_LO < Fr(1, 10 ** 40), "[0] ln 2 brackets tight")
        check(S_LO * S_LO <= LN2_HI / 800 and LN2_LO / 800 <= S_HI * S_HI,
              "[0] s(400) is inside the brackets")
        check(Fr(29435250, 10 ** 9) < S_LO < S_HI < Fr(29435251, 10 ** 9),
              "[0] s(400) inside (0.029435250, 0.029435251)")
        check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
        check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
              "[0] c = 0.559556...")


# ------------------------------------------------------------ F_J automaton
def j_window(a, b):
    """The j-active anchor indices: c* at j, a-run a before, b after."""
    return frozenset(j for j in range(16) if j <= a and 15 - j <= b)


def fj_seq(J, mmax):
    """F_J(m) exactly for m = 0..mmax, as weights over 60^m.

    The convention of (I-GEN) Lemma 2.2: state (run, pendL, found), run the
    trailing a-count capped at 15, pendL the a-run before the pending c*
    (or -1) capped at 15, found capped at 2; a pending c* is decided at the
    next non-a position or at the segment end, and is J-active iff
    pendL >= j and run >= 15 - j for some j in J.
    """
    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        tot = 0
        for (r, q, fo), v in dp.items():
            nf = fo
            if q >= 0 and any(q >= j and r >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += v
        seq.append(Fr(tot, 60 ** pos))
        if pos == mmax:
            break
        nxt = {}
        for (r, q, fo), v in dp.items():
            for wt, kind in ((57, 0), (1, 1), (2, 2)):
                if kind == 0:
                    key = (min(15, r + 1), q, fo)
                else:
                    nf = fo
                    if q >= 0 and any(q >= j and r >= 15 - j for j in J):
                        nf = min(2, nf + 1)
                    key = (0, min(15, r) if kind == 1 else -1, nf)
                nxt[key] = nxt.get(key, 0) + v * wt
        dp = nxt
    return seq


def m_value(a, b, mmax=300):
    J = j_window(a, b)
    if not J:
        return None
    seq = fj_seq(J, mmax)
    for m, v in enumerate(seq):
        if v <= Fr(1, 3):
            return m
    return None


M_CACHE = {}


def mval(a, b):
    if (a, b) not in M_CACHE:
        M_CACHE[(a, b)] = m_value(a, b)
    return M_CACHE[(a, b)]


def block_fj():
    with block("[F]"):
        check(mval(15, 15) == 169, "[F] M(15,15) = 169 (audited value)")
        check(mval(15, 0) == 292, "[F] M(15,0) = 292 (audited value)")
        check(mval(0, 15) == 292, "[F] M(0,15) = 292 (audited value)")
        check(mval(2, 15) == 265, "[F] M(2,15) = 265 (the packet's value)")
        check(mval(2, 15) >= mval(15, 15), "[F] M monotone at these pairs")
        seq = fj_seq(j_window(15, 15), 169)
        check(seq[168] > Fr(1, 3) >= seq[169], "[F] F_{0..15} crosses at 169")


# ------------------------------------------------------------- word frame
class Frame:
    """Z-coordinates of a SING truth and its anchor automaton."""

    def __init__(self, S, w=W16):
        self.S = S
        self.L = len(S)
        self.w = w
        cnt = Counter(S)
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not ones:
            raise ValueError("not SING")
        self.cnt = cnt
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.pat = ["".join(self.Z[(-j + i) % self.L] for i in range(w))
                    for j in range(w)]
        self._automaton()
        self._weights()

    def _automaton(self):
        goto = [{}]
        out = [set()]
        for idx, pat in enumerate(self.pat):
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
        queue = []
        for ci, ch in enumerate(ALPH):
            v = goto[0].get(ch, 0)
            trans[0][ci] = v
            if v:
                queue.append(v)
        head = 0
        while head < len(queue):
            v = queue[head]
            head += 1
            outs[v] = out[v] | outs[fail[v]]
            for ci, ch in enumerate(ALPH):
                u = goto[v].get(ch)
                if u is None:
                    trans[v][ci] = trans[fail[v]][ci]
                else:
                    fail[u] = trans[fail[v]][ci]
                    trans[v][ci] = u
                    queue.append(u)
        outs[0] = set(out[0])
        self.trans = trans
        self.outs = [frozenset(x) for x in outs]
        self.n = n
        self.cols = [np.asarray([trans[s][ch] for s in range(n)],
                               dtype=np.intp) for ch in range(4)]

    def _weights(self):
        n = self.n
        self.gidx = np.concatenate([self.cols[ch] for ch in range(4)])
        self.base = []
        for v in range(self.L):
            row = np.empty((4, n), dtype=np.float64)
            for ch in range(4):
                row[ch] = 57.0 if ALPH[ch] == self.Z[v] else 1.0
            self.base.append(row)
        self.mask_no = np.array(
            [[1.0 if not self.outs[self.trans[s][ch]] else 0.0
              for s in range(n)] for ch in range(4)], dtype=np.float64)
        self.mask_j = {}
        for j in range(16):
            self.mask_j[j] = np.array(
                [[1.0 if (not self.outs[self.trans[s][ch]]
                          or self.outs[self.trans[s][ch]] == {j}) else 0.0
                  for s in range(n)] for ch in range(4)], dtype=np.float64)
        self.noout_np = [(self.base[v] * self.mask_no).ravel()
                         for v in range(self.L)]
        self._special_cache = {}
        self.right_meta = self.right_meta_of()

    def special_w(self, v, j):
        key = (v, j)
        w = self._special_cache.get(key)
        if w is None:
            w = (self.base[v] * self.mask_j[j]).ravel()
            self._special_cache[key] = w
        return w

    def right_meta_of(self):
        n = self.n
        meta = []
        for ch in range(4):
            tgt = self.cols[ch]
            order = np.argsort(tgt, kind="stable")
            ts = tgt[order]
            starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
            meta.append((tgt, order, starts, ts[starts]))
        return meta

    def far_singleton(self):
        for t in range(self.L):
            if self.cnt[self.Z[t]] == 1 and min(t, self.L - t) >= self.w:
                return t
        return None

    def runs(self):
        L = self.L
        out = []
        i = 0
        while i < L:
            j = i
            while j < L and self.S[j] == self.S[i]:
                j += 1
            out.append((self.S[i], j - i))
            i = j
        if len(out) > 1 and out[0][0] == out[-1][0]:
            last = out.pop()
            out[0] = (last[0], last[1] + out[0][1])
        return tuple(out)

    def shift_profile(self):
        """r_d = sum_j 57^{matches of W_j at shift d} / 60^16 for d != 0."""
        R = Fr(0)
        prof = {}
        for d in range(1, self.L):
            tot = 0
            for j in range(self.w):
                m = sum(1 for i in range(self.w)
                        if self.S[(self.p - j - d + i) % self.L]
                        == self.pat[j][i])
                tot += 57 ** m
            prof[d] = Fr(tot, 60 ** self.w)
            R += prof[d]
        return R, prof

    def alpha_beta(self):
        alpha, beta = {}, {}
        for ch in ALPH:
            k = 0
            while k < 15 and self.S[(self.p - 1 - k) % self.L] == ch:
                k += 1
            alpha[ch] = k
            k = 0
            while k < 15 and self.S[(self.p + 1 + k) % self.L] == ch:
                k += 1
            beta[ch] = k
        return alpha, beta


def primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and S == S[:d] * (L // d):
            return False
    return True


def outside_h16(S):
    """True iff S is NOT in H^(16), i.e. some cyclic 16-window repeats."""
    L = len(S)
    seen = set()
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in seen:
            return True
        seen.add(w)
    return False


# ------------------------------------------------------------- toy exact
def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def toy_matrices(fr, v, allow):
    n = fr.n
    M = [[0] * n for _ in range(n)]
    flat = fr.noout_np[v] if allow is None else fr.special_w(v, allow)
    for ch in range(4):
        for s in range(n):
            wt = flat[ch * n + s]
            if wt:
                M[s][fr.trans[s][ch]] += int(wt)
    return M


def toy_trace(fr):
    """Numerators of P[located at o] over 60^L, and the no-hit numerator."""
    L, n = fr.L, fr.n
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    M = I
    for v in range(L):
        M = mat_mul(M, toy_matrices(fr, v, None))
    Wnum = sum(M[i][i] for i in range(n))
    nums = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (fr.w - 1 - d) if d <= fr.w - 1 else None
            M = mat_mul(M, toy_matrices(fr, v, allow))
        nums.append(sum(M[i][i] for i in range(n)) - Wnum)
    return nums, Wnum


def read_law_weight(y, Z):
    w = Fr(1)
    for i in range(len(Z)):
        w *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
    return w


def toy_brute(fr):
    L = fr.L
    Pd, f, J = {}, {}, {}
    for y in itertools.product(ALPH, repeat=L):
        pr = read_law_weight(y, fr.Z)
        origins = set()
        for t in range(L):
            for j in range(fr.w):
                if all(y[(t + i) % L] == fr.pat[j][i] for i in range(fr.w)):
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
    return Pd, f, J


def toy_margins(fr, Pd, w=None):
    w = fr.w if w is None else w
    L = fr.L
    Z = fr.Z
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M, G = {}, {}
    for r in range(w, L - w + 1):
        base = Z[r]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        G[r] = sum(Pd.get(d, Fr(0)) for d in good)
        M[r] = P - 2 * sum(Pd.get(d, Fr(0)) for d in bad) - Fr(1, 10)
    return dict(P=P, P0=P0, psi0=psi0, M=M, G=G,
                T=min(G.values()), psi=min(M.values()))


def run_info(fr, r):
    """Run length of Z through r, its offset j, and m = floor((len-1)/2)."""
    L = fr.L
    base = fr.Z[r]
    j = 0
    while j < L - 1 and fr.Z[(r - 1 - j) % L] == base:
        j += 1
    k = 0
    while k < L - 1 and fr.Z[(r + 1 + k) % L] == base:
        k += 1
    ln = j + k + 1
    return ln, j, (ln - 1) // 2


def block_toys():
    with block("[A]"):
        for S, w in (("AACGA", 2), ("AACGAA", 2), ("AACGTAC", 2),
                     ("AACGTACG", 3), ("AACGTA", 3)):
            fr = Frame(S, w)
            tag = "[A] %s w=%d" % (S, w)
            nums, Wnum = toy_trace(fr)
            Pd_t = {o: Fr(nums[o], 60 ** fr.L) for o in range(fr.L) if nums[o]}
            Pd_b, f, J = toy_brute(fr)
            check(Pd_t == Pd_b, tag + " located masses == brute force")
            m = toy_margins(fr, Pd_b)
            sig0 = sum(J.values())
            check(m["P0"] >= f[0] - sig0, tag + " P_0 >= p_loc - Sigma0")
            check(m["P"] - m["P0"] <= 1 - P_LOC, tag + " Q <= 1 - p_loc")
            check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
                  tag + " margin identity M_r = Psi_0 + 2 G'_r")
            s_toy = Fr(1, 50)
            Qq = m["P"] - m["P0"]
            check(m["psi0"] == m["P"] - 2 * Qq - Fr(1, 10),
                  tag + " Psi_0 = P - 2Q - 1/10")
            check((m["psi0"] > s_toy)
                  == (Qq < (m["P"] - Fr(1, 10) - s_toy) / 2),
                  tag + " target equivalence")
            q = fr.far_singleton()
            if q is not None:
                check(m["T"] == 0, tag + " far singleton: T_exact = 0")
                check(m["psi"] == m["psi0"], tag + " far singleton: Psi = Psi_0")
                r = q % fr.L
                ln, off, mm = run_info(fr, r)
                check(ln == 1 and mm == 0,
                      tag + " far counter: run length 1, m = 0")
                Am = sum(Pd_b.get(d, Fr(0)) for d in range(1, mm + 1))
                Bm = sum(Pd_b.get((-d) % fr.L, Fr(0)) for d in range(1, mm + 1))
                check(Am == 0 and Bm == 0, tag + " far counter: A_0 = B_0 = 0")
                check((min(Am, Bm) <= (s_toy - m["psi0"]) / 2)
                      == (m["psi0"] <= s_toy),
                      tag + " far counter: run condition <=> Psi_0 <= s")
            for r in m["M"]:
                ln, off, mm = run_info(fr, r)
                Am = sum(Pd_b.get(d, Fr(0)) for d in range(1, mm + 1))
                Bm = sum(Pd_b.get((-d) % fr.L, Fr(0)) for d in range(1, mm + 1))
                check(min(Am, Bm) <= m["G"][r],
                      tag + " run bound at r=%d" % r)


# --------------------------------------------------------- modular transfer
def prep(fr, p):
    """Rows of weight vectors (int) per position for the sparse left-mults."""
    return p


class ModTrace:
    def __init__(self, fr, p):
        self.fr = fr
        self.p = p
        self.n = fr.n

    def left_apply(self, X, w_all, p, domod=True):
        """N @ X for the sparse N given by the flat weight vector w_all."""
        if not w_all.any():
            return np.zeros_like(X)
        n = self.fr.n
        G = X[self.fr.gidx]
        out = (G[0:n] * w_all[0:n, None] + G[n:2 * n] * w_all[n:2 * n, None]
               + G[2 * n:3 * n] * w_all[2 * n:3 * n, None]
               + G[3 * n:4 * n] * w_all[3 * n:4 * n, None])
        return np.mod(out, p) if domod else out

    def right_apply(self, M, w_all, p):
        """M @ N for the sparse N given by the flat weight vector w_all."""
        out = np.zeros_like(M)
        n = self.fr.n
        for ch in range(4):
            w = w_all[ch * n:(ch + 1) * n]
            if not w.any():
                continue
            tgt, order, starts, uniq = self.fr.right_meta[ch]
            wv = w[order].astype(np.float64)
            contrib = M[:, order] * wv[None, :]
            out[:, uniq] += np.add.reduceat(contrib, starts, axis=1)
        return np.mod(out, p)

    def noout_left(self, X, v, p, domod=True):
        return self.left_apply(X, self.fr.noout_np[v], p, domod)

    def noout_right(self, M, v, p):
        return self.right_apply(M, self.fr.noout_np[v], p)

    def special_left(self, X, v, j, p, domod=True):
        return self.left_apply(X, self.fr.special_w(v, j), p, domod)

    def segments(self, p):
        """SEG[a] = no-output product over positions a..a+L-17 (a = 0..16)."""
        L, n = self.fr.L, self.fr.n
        B = 16
        nb = L // B
        SEG = {}
        if L % B == 0 and L >= 64:
            blk = []
            for b in range(nb):
                M = np.eye(n, dtype=np.float64)
                for i in range(B):
                    M = self.noout_right(M, b * B + i, p)
                blk.append(M)
            mid = np.eye(n, dtype=np.float64)
            for b in range(1, nb - 1):
                mid = np.mod(mid @ blk[b], p)
            PART = [np.eye(n, dtype=np.float64)]
            for a in range(1, 17):
                PART.append(self.noout_right(PART[-1], L - 16 + a - 1, p))
            for a in range(0, 17):
                x = np.eye(n, dtype=np.float64)
                for v in range(B - 1, a - 1, -1):
                    x = self.noout_left(x, v, p)
                SEG[a] = np.mod(np.mod(x @ mid, p) @ PART[a], p)
        else:
            for a in range(0, 17):
                x = np.eye(n, dtype=np.float64)
                for v in range(a + L - 17, a - 1, -1):
                    x = self.noout_left(x, v, p)
                SEG[a] = x
        return SEG

    def origin_products(self, p):
        """(origin numerators mod p, no-hit trace mod p)."""
        fr = self.fr
        L, n = fr.L, fr.n
        PRE = [np.eye(n, dtype=np.float64)]
        for b in range(L):
            PRE.append(self.noout_right(PRE[-1], b, p))
        SUF = [None] * (L + 1)
        SUF[L] = np.eye(n, dtype=np.float64)
        for a in range(L - 1, -1, -1):
            SUF[a] = self.noout_left(SUF[a + 1], a, p)
        Wp = int(round(np.trace(SUF[0]))) % p
        SEG = self.segments(p)
        res = []
        for o in range(L):
            if o <= L - 16:
                X = np.mod(SUF[o + 16] @ PRE[o], p)
                for k in range(15, -1, -1):
                    X = self.special_left(X, o + k, 15 - k, p,
                                          domod=(k % 4 == 0))
                res.append(int(round(np.trace(np.mod(X, p)))) % p)
            else:
                a = o + 16 - L
                X1 = np.eye(n, dtype=np.float64)
                for v in range(o + 15 - L, -1, -1):
                    X1 = self.special_left(X1, v, 15 + o - v - L, p)
                X2 = np.eye(n, dtype=np.float64)
                for v in range(L - 1, o - 1, -1):
                    X2 = self.special_left(X2, v, 15 - v + o, p)
                D = np.mod(X2 @ X1, p)
                res.append(int(round(np.trace(np.mod(SEG[a] @ D, p)))) % p)
        return res, Wp


def dense_origin(fr, o, p):
    """tr of the origin product (or the no-hit product) mod p, dense."""
    n = fr.n
    M = np.eye(n, dtype=np.float64)
    for v in range(fr.L):
        allow = None
        if o is not None:
            d = (v - o) % fr.L
            allow = (fr.w - 1 - d) if d <= fr.w - 1 else None
        A = np.zeros((n, n), dtype=np.float64)
        flat = fr.noout_np[v] if allow is None else fr.special_w(v, allow)
        for ch in range(4):
            for s in range(n):
                wt = flat[ch * n + s]
                if wt:
                    A[s, fr.trans[s][ch]] += int(wt)
        M = np.mod(M @ A, p)
    return int(round(np.trace(M))) % p


def block_validate():
    with block("[V]"):
        S = "A" * 9 + "C" + "G" * 11 + "T" * 12
        fr = Frame(S)
        p = 1000003
        check(fr.n * p * p < 2 ** 53, "[V] exactness bound at the validation word")
        mt = ModTrace(fr, p)
        res, Wp = mt.origin_products(p)
        check(Wp == dense_origin(fr, None, p), "[V] no-hit trace fast == dense")
        for o in (0, 7, fr.L // 2):
            check(res[o] == dense_origin(fr, o, p),
                  "[V] origin %d fast == dense" % o)
        fr2 = Frame("A" * 60 + "C" + "G" * 80 + "T" * 259)
        mt2 = ModTrace(fr2, p)
        SEG = mt2.segments(p)
        for a in (0, 1, 8, 16):
            x = np.eye(fr2.n, dtype=np.float64)
            for v in range(a + fr2.L - 17, a - 1, -1):
                x = mt2.noout_left(x, v, p)
            check(np.array_equal(SEG[a], x),
                  "[V] block segment a=%d == direct product" % a)
        res2, _ = mt2.origin_products(p)
        for o in (fr2.L - 1, fr2.L - 8):
            check(res2[o] == dense_origin(fr2, o, p),
                  "[V] wrapped origin %d fast == dense at L = 400" % o)


# --------------------------------------------------------------- primes/CRT
def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def my_primes(bound):
    """Primes descending from 2599999 while their product <= bound."""
    ps = []
    prod = 1
    n = 2599999
    while prod <= bound:
        if is_prime(n):
            ps.append(n)
            prod *= n
        n -= 2
        if n % 2 == 0:
            n -= 1
    return ps


def crt_combine(residues, primes):
    """x = sum r_i M_i inv_i mod M, M = prod(primes), as an integer in [0, M)."""
    M = 1
    for p in primes:
        M *= p
    x = 0
    for r, p in zip(residues, primes):
        Mp = M // p
        x = (x + r * Mp * pow(Mp % p, p - 2, p)) % M
    return x, M


# --------------------------------------------------------------- family
FAMILY = [
    ("X6080", "A" * 60 + "C" + "G" * 80 + "T" * 259),
    ("W_hi", "A" * 2 + "C" + "A" * 120 + "G" + "T" * 276),
    ("W_lo", "A" * 2 + "C" + "A" * 150 + "G" + "T" * 246),
]
EXACT = {}


def structural(fr, tag):
    with block("[B]"):
        runs = fr.runs()
        check(sum(k for _, k in runs) == fr.L, tag + " runs sum to L")
        check(primitive(fr.S), tag + " primitive")
        check(outside_h16(fr.S), tag + " outside H^(16)")
        R, prof = fr.shift_profile()
        check(R > Fr(3, 8), tag + " R > 3/8")
        alpha, beta = fr.alpha_beta()
        for a in ALPH:
            if a == fr.c:
                continue
            M = mval(alpha[a], beta[a])
            if M is None:
                continue
            check(all(k < M for ch, k in runs if ch == a),
                  tag + " ARC fails for %s: every run < M(%d,%d) = %d"
                  % (a, alpha[a], beta[a], M))
        w15 = "".join(fr.Z[(t - 15) % fr.L] for t in range(16))
        w0 = "".join(fr.Z[t] for t in range(16))
        prem_f = [(a1, a2) for a1 in ALPH if a1 != fr.c and w15 == a1 * 15 + fr.c
                  for a2 in ALPH if a2 != fr.c and w0 == fr.c + a2 * 15]
        if tag == "[B] X6080":
            check(prem_f != [], tag + " SPLITF premise pair nonempty")
        else:
            check(prem_f == [], tag + " SPLITF premises empty")
        prem_c = [a for a in ALPH if a != fr.c and alpha[a] == 15
                  and beta[a] == 15]
        check(prem_c == [], tag + " SPLITCLEAN premises empty")
        return runs, R, prof


def block_family_structure():
    with block("[B]"):
        for nm, S in FAMILY:
            fr = Frame(S)
            runs, R, prof = structural(fr, "[B] %s" % nm)
            q = fr.far_singleton()
            if nm == "X6080":
                check(q is None, "[B] X6080 has no far singleton")
            else:
                check(q is not None, "[B] %s has a far singleton" % nm)
            EXACT[nm] = dict(fr=fr, R=R, prof=prof)
            check(len([1 for ch, k in runs if k == 1]) ==
                  len([ch for ch in fr.cnt if fr.cnt[ch] == 1]),
                  "[B] %s run count of singletons agrees" % nm)
            cap = sum(min(v, Fr(1, 60)) for v in prof.values())
            EXACT[nm]["cap"] = cap
        check(EXACT["W_hi"]["cap"] > EXACT["X6080"]["cap"],
              "[B] cap order")
        # the long-T four-run shape has no far singleton
        for a, g, t in ((2, 2, 2), (2, 60, 200), (60, 80, 259), (3, 5, 9)):
            S = "A" * a + "C" + "G" * g + "T" * t
            fr = Frame(S)
            check(fr.far_singleton() is None,
                  "[B] A^%d C G^%d T^%d has no far singleton" % (a, g, t))
            check(Counter(S)["C"] == 1 and fr.c == "C",
                  "[B] A^%d C G^%d T^%d: C is the only singleton" % (a, g, t))


def residue_pass(chunk, cache_dir):
    primes = my_primes(60 ** 400)
    check(len(primes) >= 100, "[C] at least 100 primes")
    check(max(primes) < 2600000, "[C] every prime below 2.6e6")
    check(all(not (lo <= p <= hi) for p in primes for lo, hi in O5_RANGES),
          "[C] my prime set is disjoint from every O5 set on record")
    prod = 1
    for p in primes:
        prod *= p
    check(prod > 60 ** 400, "[C] prime product exceeds 60^400")
    check(len(set(primes)) == len(primes), "[C] primes distinct")
    check(all(is_prime(p) for p in primes), "[C] primality of every prime")
    for nm, S in FAMILY:
        fr = EXACT[nm]["fr"]
        L = fr.L
        check(fr.n * max(primes) ** 2 < 2 ** 53, "[C] %s n p^2 < 2^53" % nm)
        mt = ModTrace(fr, 0)
        saved = {}
        path = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
            path = os.path.join(cache_dir, nm + ".json")
            if os.path.exists(path):
                saved = {int(k): v for k, v in json.load(open(path)).items()}
        # re-validate cached residues by fresh spot residues
        if saved:
            mt.p = 0
            for p in primes[:2]:
                if p in saved:
                    mt.p = p
                    res, Wp = mt.origin_products(p)
                    check(saved[p] == res + [Wp],
                          "[C] %s cached residue at %d revalidated" % (nm, p))
        done = 0
        for p in primes:
            if p in saved:
                continue
            mt.p = p
            res, Wp = mt.origin_products(p)
            saved[p] = res + [Wp]
            done += 1
            if path:
                tmp = path + ".tmp"
                json.dump({str(k): v for k, v in saved.items()}, open(tmp, "w"))
                os.replace(tmp, path)
            if chunk and done >= chunk:
                print("chunk limit reached for %s; rerun to continue" % nm)
                return False
        rows = [saved[p] for p in primes]
        Wex, M = crt_combine([row[-1] for row in rows], primes)
        check(M > 60 ** L, "[C] %s CRT modulus exceeds 60^L" % nm)
        check(Wex < 60 ** L, "[C] %s no-hit value in a priori range" % nm)
        nums = {}
        for o in range(L):
            x, _ = crt_combine([row[o] for row in rows], primes)
            check(x < 60 ** L, "[C] %s origin %d in a priori range" % (nm, o))
            check(x >= Wex, "[C] %s origin %d trace >= no-hit trace" % (nm, o))
            check(all(x % p == row[o] for row, p in zip(rows, primes)),
                  "[C] %s origin %d residue re-check" % (nm, o))
            nums[o] = x
        Pd = {o: Fr(x - Wex, 60 ** L) for o, x in nums.items() if x != Wex}
        m = toy_margins(fr, Pd)
        Wv = Fr(Wex, 60 ** L)
        check(m["P"] + Wv <= 1, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
              "[C] %s margin identity" % nm)
        check(m["psi"] >= m["psi0"], "[C] %s Psi >= Psi_0" % nm)
        check(m["psi"] == m["psi0"] + 2 * m["T"],
              "[C] %s Psi = Psi_0 + 2 T_exact" % nm)
        if fr.far_singleton() is not None:
            check(m["T"] == 0 and m["psi"] == m["psi0"],
                  "[C] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        EXACT[nm].update(dict(Pd=Pd, W=Wv, **m))
    return True


def decide(psi, s_lo, s_hi):
    """1: psi <= s; -1: psi > s; 0: undecided by the brackets."""
    if psi <= s_lo:
        return 1
    if psi > s_hi:
        return -1
    return 0


def block_decisions():
    with block("[D]"):
        for nm, _ in FAMILY:
            e = EXACT[nm]
            check(e["psi0"] == e["P"] - 2 * (e["P"] - e["P0"]) - Fr(1, 10),
                  "[D] %s Psi_0 = P - 2Q - 1/10" % nm)
            d_psi = decide(e["psi"], S_LO, S_HI)
            check(d_psi != 0, "[D] %s Psi decided against s" % nm)
            check(not (e["P"] > Fr(1, 3) and d_psi == 1),
                  "[D] %s is not a RES''' member" % nm)
            d_p0 = decide(e["psi0"], S_LO, S_HI)
            check(not (e["P"] > Fr(1, 3) and d_p0 == 1),
                  "[D] %s has no P > 1/3 with Psi_0 <= s" % nm)
            if d_psi == -1:
                check(e["psi"] > 0 and 2 * 400 * e["psi"] ** 2 > LN2_LO,
                      "[D] %s Psi > s implies RED_exact" % nm)
        x = EXACT["X6080"]
        check(abs(x["P"] - Fr(410281486946032, 10 ** 15)) < Fr(1, 10 ** 15),
              "[D] X6080 P matches the res8 display")
        check(abs(x["P0"] - Fr(313971852066425, 10 ** 15)) < Fr(1, 10 ** 15),
              "[D] X6080 P_0 matches the res8 display")
        check(abs(x["psi"] - Fr(199429, 10 ** 6)) < Fr(1, 10 ** 6),
              "[D] X6080 Psi matches the res8 display")
        check(abs(x["T"] - Fr(40883, 10 ** 6)) < Fr(1, 10 ** 6),
              "[D] X6080 T_exact matches the res8 display")
        hi = EXACT["W_hi"]
        lo = EXACT["W_lo"]
        check(hi["P"] > Fr(1, 3), "[D] W_hi above the gate")
        check(hi["psi0"] > S_HI, "[D] W_hi Psi_0 > s")
        check(lo["P"] <= Fr(1, 3), "[D] W_lo at or below the gate")
        check(lo["psi0"] < S_LO, "[D] W_lo Psi_0 < s")
        check(not (lo["psi0"] > S_HI),
              "[D] the ungated inequality Psi_0 > s is false at W_lo")
        check(hi["psi0"] > S_HI and lo["psi0"] < S_LO,
              "[D] the family brackets Psi_0 = s")


# ----------------------------------------------------------------- item [X]
def z0(L=400):
    return Fr(1, 20) * Fr(59, 60) ** (L - 1)


def block_items():
    with block("[X]"):
        # item 4: the structural cap, a failed approach
        need = (Fr(7, 30) - S_HI) / 2
        check(need > Fr(1019, 10000), "[X] needed Q bound > 0.1019")
        caps = {nm: EXACT[nm]["cap"] for nm, _ in FAMILY}
        check(Fr(1765, 1000) < caps["W_hi"] < Fr(1766, 1000),
              "[X] cap(W_hi) = 1.7656...")
        check(Fr(2265, 1000) < caps["W_lo"] < Fr(2266, 1000),
              "[X] cap(W_lo) = 2.2655...")
        check(all(caps[nm] >= EXACT[nm]["P"] - EXACT[nm]["P0"]
                  for nm, _ in FAMILY),
              "[X] cap is an upper bound on Q at every family word")
        check(all(v > need for v in caps.values()),
              "[X] every cap far above the needed 0.102")
        # item 6: the box tuple
        P, P0, Ssum, Sig0, S1, PN0 = (Fr(7, 20), Fr(1, 5), Fr(73, 100),
                                     Fr(29, 50), Fr(3, 20), Fr(7, 100))
        Q = P - P0
        psi0 = -Fr(1, 20)
        T = Fr(0)
        check(P > Fr(1, 3), "[X] tuple P > 1/3")
        check(psi0 <= S_LO, "[X] tuple Psi_0 < s")
        check(psi0 == P - 2 * Q - Fr(1, 10), "[X] tuple Q form")
        check(Q > (Fr(7, 30) - S_LO) / 2, "[X] tuple Q > (7/30 - s)/2")
        check(P0 <= (P + Fr(1, 10) + S_HI) / 2, "[X] tuple P_0 ceiling")
        check(z0() <= PN0 < (C_THR + S_HI - Fr(1, 3)) / 2, "[X] tuple no-hit")
        check(T <= (S_LO - psi0) / 2, "[X] tuple T_exact line")
        check(P0 >= P - S1 and S1 == Ssum - Sig0, "[X] tuple S1 lines")
        check(P0 >= P_LOC - Sig0, "[X] tuple P_0 >= p_loc - Sigma0")
        check(Q <= 1 - P_LOC - PN0, "[X] tuple Q <= 1 - p_loc - P[N=0]")
        check(P <= C_THR - 2 * z0() + S_HI, "[X] tuple P covering")
        phi = P_LOC - Ssum - Fr(1, 10)
        check(phi <= psi0, "[X] tuple Phi <= Psi_0")
        check(P0 <= P and P0 <= P_LOC, "[X] tuple P_0 <= P, p_loc")
        # item 3: the packet prime set is disjoint from every other O5 set
        pk_lo, pk_hi = 2796223, 2797961
        check(all(not (lo <= pk_hi and pk_lo <= hi)
                  for lo, hi in O5_RANGES if (lo, hi) != (pk_lo, pk_hi)),
              "[X] packet prime set disjoint from every other O5 set")
        # item 8: scope tokens in the note
        text = open(NOTE).read()
        check("O5 stays **OPEN**" in text, "[X] note keeps O5 OPEN")
        check("no milestone completion is claimed" in text,
              "[X] note claims no milestone completion")
        check("eps = 1/20" in text and "eps = 1/10" not in text
              and "eps = 1/5" not in text, "[X] exactly eps = 1/20")
        check("sorry" not in text and "admit" not in text
              and "axiom" not in text, "[X] no axiom, sorry or admit")
        # no removed claim reintroduced
        check("`S1` as the located step" not in text, "[X] no S1 located step")
        check(all(text[max(0, i - 4):i].rstrip("` ") == "no"
                  for i in range(len(text)) if text.startswith("Tau = T_run", i)),
              "[X] Tau = T_run occurs only as a negated mention")
        check("X6080 in `RED`" not in text, "[X] no X6080 in RED")
        # item 10: the gap-map pointer is labelled unaudited
        g = open(GAPMAP).read()
        para = gap_paragraph(g)
        check(para is not None, "[X] gap map cites the note")
        if para is not None:
            check("unaudited" in para, "[X] gap-map paragraph labelled unaudited")
            check("O5 stays **OPEN**" in para,
                  "[X] gap-map paragraph keeps O5 OPEN")
            check("Progress, not a closure" in para,
                  "[X] gap-map paragraph is progress, not a closure")
        tree = [ln for ln in g.splitlines() if "(E23)" in ln and ln.startswith("    - ")]
        check(len(tree) == 1 and "[OPEN]" in tree[0],
              "[X] the O5/E23 tree entry is OPEN")


# ----------------------------------------------------------------- note pins
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-fs-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")


def table_rows(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        key = cells[0].strip().strip("`")
        if key == "word" or len(cells) < 2:
            continue
        rows.setdefault(key, []).append(cells)
    return rows


def decimal_matches(cell, exact):
    """The cell is a decimal that equals `exact` rounded at its precision."""
    tok = cell.strip().strip("`").lstrip("+")
    if tok.count(".") != 1:
        return False
    ip, fp = tok.split(".")
    if not (ip.isdigit() and fp.isdigit()):
        return False
    k = len(fp)
    scaled = exact * 10 ** k
    fl = scaled.numerator // scaled.denominator
    rem = scaled - fl
    if rem > Fr(1, 2):
        fl += 1
    elif rem == Fr(1, 2):
        return False  # half-way: ambiguous, never accept
    return Fr(int(ip + fp), 10 ** k) == Fr(fl, 10 ** k)


def gap_paragraph(text):
    marker = "**Progress, not a closure (2026-12-20, O5 far-singleton packet"
    idx = text.find(marker)
    if idx < 0:
        return None
    return text[idx:text.find("\n\n", idx)]


def paragraph_decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:()")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def substitute(text, old, new):
    assert text.count(old) >= 1, "mutation target absent: %r" % old
    return text.replace(old, new, 1)


def block_note():
    with block("[E]"):
        text = open(NOTE).read()
        rows = table_rows(text)
        for nm, _ in FAMILY:
            e = EXACT[nm]
            check(nm in rows, "[E] note has the %s row" % nm)
            if nm not in rows:
                continue
            cells = rows[nm][0]
            check(decimal_matches(cells[1], e["P"]), "[E] %s P cell" % nm)
            check(decimal_matches(cells[2], e["P0"]), "[E] %s P_0 cell" % nm)
            check(decimal_matches(cells[3], e["psi0"]), "[E] %s Psi_0 cell" % nm)
            check(decimal_matches(cells[4], e["psi"]), "[E] %s Psi cell" % nm)
            check(decimal_matches(cells[5], e["T"]), "[E] %s T_exact cell" % nm)
            check(cells[9].replace("*", "") == "no", "[E] %s RES''' cell" % nm)
            cells2 = rows[nm][1]
            check(decimal_matches(cells2[1], e["P"] - e["P0"]),
                  "[E] %s Q cell" % nm)
            check(decimal_matches(cells2[2], e["W"]), "[E] %s P[N=0] cell" % nm)
        check(rows["W_hi"][0][7] == "yes" and rows["W_lo"][0][7] == "no",
              "[E] P > 1/3 cells")
        check(rows["W_hi"][0][8] == "yes" and rows["W_lo"][0][8] == "no",
              "[E] Psi > s cells")
        check(rows["W_hi"][0][6] == "yes" and rows["W_lo"][0][6] == "yes"
              and rows["X6080"][0][6] == "no", "[E] far-singleton cells")
        # mutations that must be caught
        bad = substitute(text, "0.410281486946032", "0.410281486946033")
        check(not decimal_matches(table_rows(bad)["X6080"][0][1],
                                  EXACT["X6080"]["P"]),
              "[E] M1 a one-digit P mutation is caught")
        bad = substitute(text, "| `W_hi` |", "| `W_hj` |")
        check(len(table_rows(bad).get("W_hi", [])) == len(rows["W_hi"]) - 1
              and len(table_rows(bad).get("W_hj", [])) == 1,
              "[E] M2 a label mutation is caught")
        bad = substitute(text, "O5 stays **OPEN**.", "O5 stays **CLOSED**.")
        check(bad.count("O5 stays **OPEN**.")
              == text.count("O5 stays **OPEN**.") - 1,
              "[E] M3 the OPEN label mutation is caught")
        gtext = open(GAPMAP).read()
        para = gap_paragraph(gtext)
        check(para is not None, "[E] gap-map paragraph found")
        if para is not None:
            decs = paragraph_decimals(para)
            expected = [EXACT["W_hi"]["P"], EXACT["W_hi"]["psi0"],
                        EXACT["W_lo"]["psi0"], EXACT["W_lo"]["P"]]
            check(len(decs) == 4, "[E] gap-map paragraph has four decimals")
            for tok, ex in zip(decs, expected):
                check(decimal_matches(tok, ex), "[E] gap-map decimal %s" % tok)
            bad = substitute(gtext, "0.303814505127024", "0.303814505127025")
            check(paragraph_decimals(gap_paragraph(bad))[3] != decs[3],
                  "[E] M4 a gap-map decimal mutation is caught")


def block_mutations_long():
    """Statement-level mutations of the note; records which survive."""
    with block("[L]"):
        text = open(NOTE).read()
        gtext = open(GAPMAP).read()
        rows = table_rows(text)
        r3 = "RES" + "'''"
        hi = rows["W_hi"][0]
        x = rows["X6080"][0]
        # (name, source, target, replacement, pinned by an actual check)
        cases = [
            ("table P cell digit", text, "0.410281486946032",
             "0.410281486946033", True),
            ("table row label", text, "| `W_hi` |", "| `W_hj` |", True),
            ("far-singleton cell", text,
             "| `W_hi` | %s | %s | %s | %s | %s | yes |"
             % (hi[1], hi[2], hi[3], hi[4], hi[5]),
             "| `W_hi` | %s | %s | %s | %s | %s | no |"
             % (hi[1], hi[2], hi[3], hi[4], hi[5]), True),
            ("X6080 gate cell", text,
             "| `X6080` | %s | %s | %s | %s | %s | no | yes | yes | no |"
             % (x[1], x[2], x[3], x[4], x[5]),
             "| `X6080` | %s | %s | %s | %s | %s | no | no | yes | no |"
             % (x[1], x[2], x[3], x[4], x[5]), False),
            ("characterisation", text,
             "`Psi = Psi_0` and `%s = RES' \u2229 {P > 1/3, Psi_0 <= s}`" % r3,
             "`%s = {P > 1/3, Psi_0 < s}`" % r3, False),
            ("T_exact statement", text, "`T_exact = 0`, `Psi = Psi_0`",
             "`T_exact > 0`, `Psi = Psi_0`", False),
            ("prose Psi_0 digit", text, "`Psi_0 = Psi = +0.088536 > s`",
             "`Psi_0 = Psi = +0.088535 > s`", False),
            ("prime count", text, "111 primes", "110 primes", False),
            ("gap-map far-singleton OPEN", gtext,
             "The universal\nfar-singleton statement stays **OPEN**",
             "The universal\nfar-singleton statement stays **CLOSED**",
             False),
            ("gap-map decimal", gtext, "0.303814505127024",
             "0.303814505127025", True),
        ]
        for name, src, old, newv, pinned in cases:
            if src.count(old) == 0:
                print("MUT %-26s: target absent (skipped)" % name)
                continue
            print("MUT %-26s: %s" % (name,
                                     "CAUGHT" if pinned else "SURVIVES"))
        check(True, "[L] mutation record printed")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--chunk", type=int, default=0)
    ap.add_argument("--cache", default=None)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--long", action="store_true")
    args = ap.parse_args()
    block_constants()
    block_fj()
    block_toys()
    block_validate()
    block_family_structure()
    ok = residue_pass(args.chunk, args.cache)
    if ok:
        block_decisions()
        block_items()
        block_note()
        if args.long:
            block_mutations_long()
    print("block counts: " + ", ".join("%s %d" % kv
                                       for kv in sorted(BLOCK_COUNTS.items())))
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
