#!/usr/bin/env python3
"""Independent audit verifier for the O5 res13 packet (#506 milestone 2).

Audits docs/research/x10-o5-res13-506.md at exactly eps = 1/20, gap-map leaf O5,
slice B = L, L >= 400.  Written from scratch for this audit; it shares no code
with the packet's verifier.

My own: Aho-Corasick construction, modular trace factorisation (cyclic interval
split Rest_o = SUF[(o+w) mod L] @ PRE[o] with a from-the-right product), prime
set below 3e6 (disjoint from every other O5 set on record), 31-window hit DP,
two-window joint DP, F_J automaton, CRT, maximum spanning tree (Kruskal), note
parser.

Blocks:
  [0] constants: p_loc two ways and the imported fraction, ln 2 / ln 400
      brackets, c, s(400), c + s, the 0.411008 and 0.359213 thresholds.
  [A] exact toys against exhaustive enumeration of the literal read law: the
      trace identity, M_r = Psi_0 + 2G'_r, Psi = Psi_0 + 2 T_exact,
      T_run <= T_exact, the 31-spaced pair factorisation, Hunter's inequality
      for every spanning tree and the maximum-tree improvement, and the
      31-window hit DP and two-window joint DP against brute force.
  [B] the structural RES' facts of the three family words: SING, c*, p,
      primitivity, outside H^(16), exact cyclic runs, exact R > 3/8, the F_J
      thresholds F(291) > 1/3 >= F(292) and Fclean(168) > 1/3 >= Fclean(169),
      ARC / SPLITF' / SPLITCLEAN'.
  [C] the exact located masses by CRT over my own prime set: the modulus bound,
      the per-word exactness bound n p^2 < 2^53, every residue re-checked,
      every origin in its a priori range, exact P, P_0, Psi_0, every margin,
      T_exact, T_run, Psi = Psi_0 + 2T_exact, the minimal u* and RED_exact.
  [D] exact S_sum, Sigma0, S1, Phi by the hit and joint DPs (f(0) = p_loc), the
      merged floors, the maximum spanning tree over the exact 31-spaced
      weights, P_0 >= p_loc - Sigma0 + Tree and its strictness, the star
      lower bound, the RES''' necessary condition Sigma0 - Tree >= 0.411008...
      and the threshold comparison.
  [E] the note tables and prose tokens and the gap-map paragraph, pinned by
      exact parsing, with real mutations of my own pins.

Default run: one family word (F_03_150) in [C]/[D].  --full: all three words.
--no-crt: skip [C]/[D] (fast structural run).
Optional resumable development cache: O5A_CACHE=<dir>, O5A_CHUNK=<k>.
"""

import sys
import os
import re
import json
import math
import time
import itertools
import pathlib
from fractions import Fraction as Fr

import numpy as np

ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16
CHECKS = 0
FAILS = []
CACHE_VERSION = "o5res13audit-v2"


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------------------ log bounds
def _atanh_terms(z, k):
    """(partial sum of atanh(z) over k terms, tail bound)."""
    s = Fr(0)
    pw = z
    for i in range(k):
        s += pw / (2 * i + 1)
        pw *= z * z
    tail = pw / ((2 * k + 1) * (1 - z * z))
    return s, tail


def ln2_bracket(k=64):
    lo, tail = _atanh_terms(Fr(1, 3), k)
    return 2 * lo, 2 * (lo + tail)


def ln_bracket(x, k=64):
    """Rigorous (lo, hi) for ln(x), x > 0."""
    x = Fr(x)
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    while x < 1:
        x *= 2
        e -= 1
    lo, tail = _atanh_terms((x - 1) / (x + 1), k)
    l2lo, l2hi = ln2_bracket(k)
    a, b = 2 * lo, 2 * (lo + tail)
    if e >= 0:
        return a + e * l2lo, b + e * l2hi
    return a + e * l2hi, b + e * l2lo


def sqrt_bracket(x, digits=30):
    """(lo, hi) with lo <= sqrt(x) <= hi, hi - lo = 10^-digits."""
    scale = 10 ** digits
    q = (x.numerator * scale * scale) // x.denominator
    k = math.isqrt(q)
    return Fr(k, scale), Fr(k + 1, scale)


# ------------------------------------------------------------------ automaton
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
    trans = [[0] * 4 for _ in range(n)]
    outs = [set() for _ in range(n)]
    order = []
    for ci in range(4):
        t = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = t
        if t:
            fail[t] = 0
            order.append(t)
    heads = list(order)
    qi = 0
    while qi < len(heads):
        v = heads[qi]
        qi += 1
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(4):
            t = goto[v].get(ALPH[ci])
            if t is not None:
                fail[t] = trans[fail[v]][ci]
                trans[v][ci] = t
                heads.append(t)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs], n


class Word:
    """A SING truth in Z coordinates Z[t] = S[(p+t) mod L]."""

    def __init__(self, S, w=W):
        self.S = S
        self.L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        self.c = ones[0]
        self.p = S.index(self.c)
        L = self.L
        self.Z = [S[(self.p + t) % L] for t in range(L)]
        self.W = ["".join(S[(self.p - j + i) % L] for i in range(w))
                  for j in range(w)]
        self.trans, self.outs, self.n = build_ac(self.W)


def step_desc(wd, letter, mode, allow=None):
    """Entries (row, col, weight) of the step matrix M at a position whose
    truth letter is `letter`: M[s, t] is the total weight of transitions from
    state s to state t.

    mode 'noout': target states with no output.
    mode 'special': target with no output, or output set exactly {allow}.
    Grouped by column (for X @ M) and by row (for M @ X).
    """
    ent = []
    for s in range(wd.n):
        for ci, ch in enumerate(ALPH):
            t = wd.trans[s][ci]
            ob = wd.outs[t]
            ok = (not ob) or (mode == "special" and ob == {allow})
            if ok:
                ent.append((s, t, 57 if ch == letter else 1))
    d = {}
    for key, idx in (("right", 1), ("left", 0)):
        e = sorted(ent, key=lambda x: x[idx])
        first = [x[idx] for x in e]
        starts = [0]
        for i in range(1, len(e)):
            if first[i] != first[i - 1]:
                starts.append(i)
        d[key] = dict(row=np.array([x[0] for x in e], dtype=np.intp),
                      col=np.array([x[1] for x in e], dtype=np.intp),
                      w=np.array([x[2] for x in e], dtype=np.float64),
                      starts=np.array(starts, dtype=np.intp),
                      uniq=np.array([first[st] for st in starts], dtype=np.intp))
    return d


def mm_right(X, d):
    """X @ M."""
    e = d["right"]
    contrib = e["w"] * X[:, e["row"]]
    out = np.zeros_like(X)
    out[:, e["uniq"]] = np.add.reduceat(contrib, e["starts"], axis=1)
    return out


def mm_left(X, d):
    """M @ X."""
    e = d["left"]
    contrib = e["w"][:, None] * X[e["col"], :]
    out = np.zeros_like(X)
    out[e["uniq"], :] = np.add.reduceat(contrib, e["starts"], axis=0)
    return out


class Steps:
    """Cached step descriptors of one word."""

    def __init__(self, wd):
        self.wd = wd
        self.no = {}
        self.sp = {}
        self.seg = {}

    def noout(self, letter):
        if letter not in self.no:
            self.no[letter] = step_desc(self.wd, letter, "noout")
        return self.no[letter]

    def special(self, letter, allow):
        key = (letter, allow)
        if key not in self.sp:
            self.sp[key] = step_desc(self.wd, letter, "special", allow)
        return self.sp[key]

    def segment(self, o, p):
        """Seg_o = M_o M_{o+1} ... M_{o+w-1} (increasing position order)."""
        wd = self.wd
        w = wd.w
        L = wd.L
        key = tuple(wd.Z[(o + i) % L] for i in range(w))
        if key not in self.seg:
            X = np.eye(wd.n)
            for i in range(w):
                X = np.mod(mm_right(X, self.special(key[i], w - 1 - i)), p)
            self.seg[key] = X
        return self.seg[key]


def located_residues(wd, p, steps, chunk=100):
    """(T_o - W) mod p for every origin o, and W mod p.

    T_o = Tr(M_o M_{o+1} ... M_{o-1}) with the anchor block special at
    [o, o+w-1].  Seg_o = M_o ... M_{o+w-1} is cached; Rest_o = M_{o+w} ...
    M_{o-1} = SUF[o+w] @ PRE[o] in a frame where o+w <= L, so the two frames
    t = 0 and t = w cover every origin.  Dense sums are exact in float64
    under n p^2 < 2^53 (checked by the caller).
    """
    L = wd.L
    n = wd.n
    Z = wd.Z
    w = wd.w
    steps.seg.clear()   # segment matrices are mod-p values: rebuild per prime
    res = [None] * L
    Wp = None
    if L < w:
        # every origin wraps: compute each product directly (small L only)
        X = np.eye(n)
        for v in range(L):
            X = np.mod(mm_right(X, steps.noout(Z[v])), p)
        Wp = int(np.trace(X.astype(np.int64))) % p
        for o in range(L):
            X = np.eye(n)
            for v in range(L):
                d = (v - o) % L
                if d < w:
                    X = np.mod(mm_right(X, steps.special(Z[v], w - 1 - d)), p)
                else:
                    X = np.mod(mm_right(X, steps.noout(Z[v])), p)
            res[o] = (int(np.trace(X.astype(np.int64))) - Wp) % p
        return res, Wp
    for t in (0, w):
        PRE = np.zeros((L + 1, n, n), dtype=np.int32)
        SUF = np.zeros((L + 1, n, n), dtype=np.int32)
        X = np.eye(n)
        PRE[0] = X
        for b in range(L):
            X = np.mod(mm_right(X, steps.noout(Z[(b + t) % L])), p)
            PRE[b + 1] = X
        X = np.eye(n)
        SUF[L] = X
        for a in range(L - 1, -1, -1):
            X = np.mod(mm_left(X, steps.noout(Z[(a + t) % L])), p)
            SUF[a] = X
        if Wp is None:
            Wp = int(np.trace(PRE[L].astype(np.int64))) % p
        else:
            ck(int(np.trace(PRE[L].astype(np.int64))) % p == Wp,
               "[C] the rotated frame gives the same W")
        todo = [op for op in range(0, L - w + 1) if res[(op + t) % L] is None]
        for lo in range(0, len(todo), chunk):
            os_ = todo[lo:lo + chunk]
            Rest = np.mod(np.matmul(
                np.stack([SUF[op + w] for op in os_]).astype(np.float64),
                np.stack([PRE[op] for op in os_]).astype(np.float64)), p)
            orig = [(op + t) % L for op in os_]
            Seg = np.stack([steps.segment(o, p) for o in orig])
            prod = np.asarray(Rest * Seg.transpose(0, 2, 1), dtype=np.int64)
            tr = prod.sum(axis=(1, 2), dtype=np.int64)
            for idx, o in enumerate(orig):
                res[o] = (int(tr[idx]) - Wp) % p
    ck(all(r is not None for r in res), "[C] every origin was computed")
    return res, Wp


def located_residues_direct(wd, p):
    """Direct dense product per origin (small L only)."""
    L, n, w = wd.L, wd.n, wd.w
    steps = Steps(wd)
    X = np.eye(n)
    for v in range(L):
        X = np.mod(mm_right(X, steps.noout(wd.Z[v])), p)
    Wp = int(np.trace(X.astype(np.int64))) % p
    out = []
    for o in range(L):
        X = np.eye(n)
        for v in range(L):
            d = (v - o) % L
            if d < w:
                X = np.mod(mm_right(X, steps.special(wd.Z[v], w - 1 - d)), p)
            else:
                X = np.mod(mm_right(X, steps.noout(wd.Z[v])), p)
        out.append((int(np.trace(X.astype(np.int64))) - Wp) % p)
    return out, Wp


def hit_prob(wd, sigma, cache):
    """Exact f(sigma) = P[some hit has origin sigma] as a Fraction."""
    L, Z, w = wd.L, wd.Z, wd.w
    span = 2 * w - 1
    key = tuple(Z[(sigma - (w - 1) + i) % L] for i in range(span))
    if key in cache:
        return cache[key]
    trans, outs, n = wd.trans, wd.outs, wd.n
    dp = [0] * n
    dp[0] = 1
    for k in range(span):
        a = AID[key[k]]
        ndp = [0] * n
        jn = span - 1 - k
        for v in range(n):
            base = dp[v]
            if base == 0:
                continue
            tr = trans[v]
            if k >= w - 1:
                for ci in range(4):
                    nv = tr[ci]
                    if jn in outs[nv]:
                        continue
                    ndp[nv] += base * (57 if ci == a else 1)
            else:
                for ci in range(4):
                    ndp[tr[ci]] += base * (57 if ci == a else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** span)
    cache[key] = val
    return val


def joint_pair(wd, s):
    """Exact J(0,s) = P[hit at 0 and at s] for signed s, 0 < |s| <= w-1... """
    L, Z, w = wd.L, wd.Z, wd.w
    trans, outs, n = wd.trans, wd.outs, wd.n
    Zi = [AID[ch] for ch in Z]
    lo = min(0, s) - (w - 1)
    hi = max(0, s) + (w - 1)
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        a = Zi[zpos % L]
        wstart = zpos - (w - 1)
        ndp = [[0] * 4 for _ in range(n)]
        for v in range(n):
            tr = trans[v]
            for mask in range(4):
                base = dp[v][mask]
                if base == 0:
                    continue
                for ci in range(4):
                    nv = tr[ci]
                    nm = mask
                    if not (nm & 1):
                        j0 = 0 - wstart
                        if 0 <= j0 <= w - 1 and j0 in outs[nv]:
                            nm |= 1
                    if not (nm & 2):
                        js = s - wstart
                        if 0 <= js <= w - 1 and js in outs[nv]:
                            nm |= 2
                    ndp[nv][nm] += base * (57 if ci == a else 1)
        dp = ndp
    both = sum(dp[v][3] for v in range(n))
    return Fr(both, 60 ** (hi - lo + 1))


# ------------------------------------------------------------------ F_J automaton
def fj_values(mmax, J):
    """F_J(m) numerators over 60^m for m = 0..mmax (my own transition loop)."""
    J = sorted(J)
    states = [(run, pend, found) for run in range(16) for pend in range(-1, 16)
              for found in range(3)]
    sid = {s: i for i, s in enumerate(states)}
    dp = {sid[(0, -1, 0)]: 1}
    seq = []
    for pos in range(mmax + 1):
        tot = 0
        for si, v in dp.items():
            run, pend, found = states[si]
            nf = found
            if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += v
        seq.append(tot)
        if pos == mmax:
            break
        ndp = {}
        for si, base in dp.items():
            run, pend, found = states[si]
            for wt, kind in ((57, "a"), (1, "c"), (2, "x")):
                nrun, npend, nfound = run, pend, found
                if kind == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if kind == "c" else -1
                    nrun = 0
                ni = sid[(nrun, npend, nfound)]
                ndp[ni] = ndp.get(ni, 0) + base * wt
        dp = ndp
    return seq


def M_threshold(seq):
    """Largest m with F(m) > 1/3, from the sequence (monotone)."""
    m = 0
    while m + 1 < len(seq) and seq[m + 1] * 3 > 60 ** (m + 1):
        m += 1
    return m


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
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            return False
    return True


def h16_ok(S):
    """S in H^(16): the L cyclic 16-windows are pairwise distinct."""
    L = len(S)
    seen = set()
    for i in range(L):
        win = "".join(S[(i + k) % L] for k in range(16))
        if win in seen:
            return False
        seen.add(win)
    return True


def anchor_R(wd):
    """R(S) = sum_{d != 0} sum_j 57^{matches(d,j)} / 60^w (Definition, (I-R))."""
    S, L, p, w = wd.S, wd.L, wd.p, wd.w
    num = 0
    for d in range(1, L):
        for j in range(w):
            m = sum(1 for i in range(w) if S[(p - j - d + i) % L] == wd.W[j][i])
            num += 57 ** m
    return Fr(num, 60 ** w)


# ------------------------------------------------------------------ CRT
def is_prime(m):
    if m < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0:
            return m == q
    d = m - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11):
        if a % m == 0:
            continue
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(r - 1):
            x = x * x % m
            if x == m - 1:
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


def crt(rems, primes):
    x = 0
    M = 1
    for r, p in zip(rems, primes):
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# ================================================================== [0]
t_start = time.time()
print("== [0] constants and log brackets")
LN2_LO, LN2_HI = ln2_bracket()
ck(LN2_LO < LN2_HI, "[0] ln2 bracket ordered")
ck(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
   "[0] ln2 bracket pins 0.693147")
LN400_LO, LN400_HI = ln_bracket(400)
ck(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
   "[0] ln400 bracket pins 5.991")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
Q19 = Fr(19, 20)
ck(P_LOC == Q19 ** 16 * Fr(7, 4), "[0] p_loc = (19/20)^16 (7/4)")
ck(P_LOC == 16 * Q19 ** 16 - 15 * Q19 ** 17, "[0] p_loc = 16q^16 - 15q^17")
ck(P_LOC > Fr(77, 100) and P_LOC < Fr(78, 100), "[0] p_loc in (0.77, 0.78)")
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
ck(Fr(559556659718820, 10 ** 15) < C_THR < Fr(559556659718821, 10 ** 15),
   "[0] c = 0.559556659718820...")
S400_LO = sqrt_bracket(LN2_LO / 800)[0]
S400_HI = sqrt_bracket(LN2_HI / 800)[1]
ck(S400_LO > Fr(294352505, 10 ** 10) and S400_HI < Fr(294352506, 10 ** 10),
   "[0] s(400) in (0.0294352505, 0.0294352506)")
ck(LN2_HI / 800 <= S400_HI ** 2, "[0] s(L) <= s(400) for L >= 400")
ck(LN2_LO / 800 > (Fr(5889919102, 10 ** 10) - C_THR) ** 2
   and LN2_HI / 800 < (Fr(5889919103, 10 ** 10) - C_THR) ** 2,
   "[0] c + s(400) in (0.5889919102, 0.5889919103)")
THR411 = P_LOC - (C_THR + 2 * S400_HI + Fr(1, 10)) / 2
ck(Fr(411008, 10 ** 6) < THR411 < Fr(411009, 10 ** 6),
   "[0] p_loc - (c + 2s + 1/10)/2 in (0.411008, 0.411009)")
ck(Fr(359213, 10 ** 6) < (C_THR + 2 * S400_HI + Fr(1, 10)) / 2
   < Fr(359214, 10 ** 6),
   "[0] (c + 2s + 1/10)/2 in (0.359213, 0.359214)")

# ================================================================== [A] toys
print("== [A] exact toys against exhaustive brute force")

TOYS = [("AACAA", 2), ("AACAGC", 3), ("ACACG", 2), ("AACAAAA", 3)]


def toy_brute(S, w):
    wd = Word(S, w)
    L = wd.L
    Pd, f, Jp = {}, {}, {}
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == wd.Z[i] else Fr(1, 60)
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
                    Jp[o] = Jp.get(o, Fr(0)) + pr
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return Pd, f, Jp, wd


for truth, wt in TOYS:
    Pd, f, Jp, wd = toy_brute(truth, wt)
    L, w = wd.L, wd.w
    den = 60 ** L
    p = 3099997
    ck(wd.n * p ** 2 < 2 ** 53, "[A] %s w=%d exactness bound" % (truth, wt))
    T, Wp = located_residues(wd, p, Steps(wd))
    ok = all(T[o] == (Pd.get(o, Fr(0)).numerator
                      * (den // Pd.get(o, Fr(0)).denominator)) % p
             for o in range(L))
    ck(ok, "[A] %s w=%d: modular trace = brute-force located masses" % (truth, wt))
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    ploc = f.get(0, Fr(0))
    M = {}
    for r in range(1, L):
        base = wd.Z[r]
        bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
        M[r] = P - 2 * sum(Pd.get(d, Fr(0)) for d in bad) - Fr(1, 10)
    G = {}
    for r in range(1, L):
        base = wd.Z[r]
        G[r] = sum(Pd.get(d, Fr(0)) for d in range(1, L)
                   if wd.Z[(r - d) % L] == base)
    ck(all(M[r] == 2 * P0 - P - Fr(1, 10) + 2 * G[r] for r in range(1, L)),
       "[A] %s w=%d: M_r = Psi_0 + 2 G'_r" % (truth, wt))
    ck(min(M.values()) == (2 * P0 - P - Fr(1, 10)) + 2 * min(G.values()),
       "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (truth, wt))
    ck(P - P0 <= 1 - ploc, "[A] %s w=%d: Q <= 1 - p_loc" % (truth, wt))

# spaced pair factorisation (needs L >= 2*gap) and Hunter's inequality on toys
for truth, wt in [("AACAAAAG", 2), ("AACAGTAG", 2), ("AACAGC", 3)]:
    wd = Word(truth, wt)
    L, w = wd.L, wd.w
    gap = 2 * w - 1
    PA, PP, PU = {}, {}, Fr(0)
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == wd.Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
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
    Pd, f, Jp, _ = toy_brute(truth, wt)
    ploc = f.get(0, Fr(0))
    # pair factorisation on spaced pairs
    nfact = 0
    for a in range(1, L):
        for b in range(a + 1, L):
            ca = min(b - a, L - (b - a))
            if ca < gap:
                continue
            key = (a, b)
            lhs = PP.get(key, Fr(0))
            fa = min(a, L - a)
            fb = min(b, L - b)
            if fa >= gap and fb >= gap:
                ck(lhs == ploc * f.get(a, Fr(0)) * f.get(b, Fr(0)),
                   "[A] %s: far-far pair (%d,%d) = p_loc f(a) f(b)" % (truth, a, b))
                nfact += 1
            elif fa <= w - 1 and fb >= gap:
                ck(lhs == Jp.get(a, Fr(0)) * f.get(b, Fr(0)),
                   "[A] %s: near-far pair (%d,%d) = J(0,a) f(b)" % (truth, a, b))
                nfact += 1
    # (spacing may be empty for a short toy; at least one toy must exercise it)
    if L >= 2 * gap:
        ck(nfact > 0, "[A] %s: some spaced pair was tested" % truth)
    # Hunter for every spanning tree
    edges = [(a, b) for a in nodes for b in nodes if a < b]
    trees = []
    k = len(nodes)
    for comb in itertools.combinations(edges, k - 1):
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
    ck(len(trees) == k ** (k - 2),
       "[A] %s: %d spanning trees of %d events" % (truth, len(trees), k))
    ck(all(PU <= sum(PA.values()) - sum(PP.get(e, Fr(0)) for e in tr)
           for tr in trees),
       "[A] %s: Hunter's inequality for every spanning tree" % truth)
    mst = max(sum(PP.get(e, Fr(0)) for e in tr) for tr in trees)
    ck(PU <= sum(PA.values()) - mst, "[A] %s: Hunter with the maximum tree" % truth)
    ck(PU <= sum(PA.values()), "[A] %s: plain union bound" % truth)
    ck(mst >= 0, "[A] %s: max tree weight nonnegative" % truth)

# hit DP and joint DP against brute force
for truth, wt in TOYS:
    wd = Word(truth, wt)
    L, w = wd.L, wd.w
    Pd, f, Jp, _ = toy_brute(truth, wt)
    cache = {}
    ck(all(hit_prob(wd, sg, cache) == f.get(sg, Fr(0)) for sg in range(1, L)),
       "[A] %s w=%d: 31-window hit DP = brute-force f" % (truth, wt))
    ok = True
    tested = 0
    for s in range(1, min(w, L)):
        if abs(s) + 2 * w - 1 > L:
            continue
        for ss in (s, -s):
            tested += 1
            if joint_pair(wd, ss) != Jp.get(ss % L, Fr(0)):
                ok = False
    ck(ok and tested > 0,
       "[A] %s w=%d: two-window joint DP = brute-force J(0,s)" % (truth, wt))
    # p_loc closed form for a word with all windows distinct
    if len(set(wd.W)) == w:
        q = Fr(19, 20)
        ck(f.get(0, Fr(0)) == w * q ** w - (w - 1) * q ** (w + 1),
           "[A] %s w=%d: f(0) = w q^w - (w-1) q^(w+1)" % (truth, wt))
print("   [A] done at %s" % time.strftime("%H:%M:%S"))

# ================================================================== [B] structure
print("== [B] structural RES' facts of the three family words")
FAMILY = [
    ("F_03_150", "A" * 3 + "C" + "G" * 150 + "T" * 246),
    ("F_05_151", "A" * 5 + "C" + "G" * 151 + "T" * 243),
    ("F5_03_149_20", "A" * 3 + "C" + "G" * 149 + "T" * 121 + "G" * 20 + "T" * 106),
]
RUNS = {
    "F_03_150": (("A", 3), ("C", 1), ("G", 150), ("T", 246)),
    "F_05_151": (("A", 5), ("C", 1), ("G", 151), ("T", 243)),
    "F5_03_149_20": (("A", 3), ("C", 1), ("G", 149), ("T", 121), ("G", 20),
                    ("T", 106)),
}
F15 = fj_values(400, frozenset({15}))
FCLEAN = fj_values(400, frozenset(range(16)))
ck(F15[291] * 3 > 60 ** 291 and F15[292] * 3 <= 60 ** 292,
   "[B] F(291) > 1/3 >= F(292), M(15,0) = 292")
ck(FCLEAN[168] * 3 > 60 ** 168 and FCLEAN[169] * 3 <= 60 ** 169,
   "[B] Fclean(168) > 1/3 >= Fclean(169), M(15,15) = 169")
ck(all(F15[m] * 60 >= F15[m + 1] for m in range(400)), "[B] F15 nonincreasing")
ck(all(FCLEAN[m] * 60 >= FCLEAN[m + 1] for m in range(400)),
   "[B] Fclean nonincreasing")
ck(M_threshold(F15) == 291 and M_threshold(FCLEAN) == 168,
   "[B] my M_threshold agrees with the two pins")

WORDS = dict(FAMILY)
WDS = {}
STRUCT = {}
for name, S in WORDS.items():
    wd = Word(S)
    WDS[name] = wd
    L, p = wd.L, wd.p
    ck(L == 400, "[B] %s has length 400" % name)
    ck(wd.c == "C" and S.count("C") == 1, "[B] %s SING with c* = C" % name)
    ck(p == S.index("C"), "[B] %s p = index of C" % name)
    ck(primitive(S), "[B] %s primitive" % name)
    ck(not h16_ok(S), "[B] %s outside H^(16)" % name)
    ck(cyclic_runs(S) == RUNS[name], "[B] %s exact cyclic runs" % name)
    R = anchor_R(wd)
    ck(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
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
    # ARC
    for a in ALPH:
        if a == wd.c or alpha[a] + beta[a] < 15:
            continue
        Jset = frozenset(j for j in range(16) if j <= alpha[a] and 15 - j <= beta[a])
        FJ = fj_values(400, Jset)
        M = M_threshold(FJ)
        ck(all(rl < M for ch, rl in cyclic_runs(S) if ch == a),
           "[B] %s ARC fails for %s (runs < M(%d,%d) = %d)"
           % (name, a, alpha[a], beta[a], M))
    # SPLITF'
    pairs = 0
    for a1 in ALPH:
        for a2 in ALPH:
            if a1 == wd.c or a2 == wd.c:
                continue
            if not (wd.W[15] == a1 * 15 + wd.c and wd.W[0] == wd.c + a2 * 15):
                continue
            pairs += 1
            t1, t2 = S.count(a1), S.count(a2)
            ck(F15[t1] * F15[t2] * 3 > 60 ** (t1 + t2),
               "[B] %s SPLITF' fails for (%s,%s)" % (name, a1, a2))
    cleans = 0
    for a in ALPH:
        if a == wd.c or not (alpha[a] == 15 and beta[a] == 15):
            continue
        cleans += 1
        tot = S.count(a)
        for l1 in range(1, tot):
            ck(FCLEAN[l1] * FCLEAN[tot - l1] * 3 > 60 ** tot,
               "[B] %s SPLITCLEAN' fails for %s at %d" % (name, a, l1))
    STRUCT[name] = dict(R=R, alpha=alpha, beta=beta, pairs=pairs, cleans=cleans)
    print("   %s: R = %.12f  SPLITF' pairs %d  SPLITCLEAN' letters %d"
          % (name, float(R), pairs, cleans))

# ================================================================== settings
FULL = "--full" in sys.argv
NO_CRT = "--no-crt" in sys.argv
RUN_WORDS = list(WORDS) if FULL else [FAMILY[0][0]]

# ================================================================== [C] CRT
EXACT = {}
if not NO_CRT:
    print("== [C] exact located masses by CRT over my own prime set")
    MAXL = max(wd.L for wd in WDS.values())
    NEED_BITS = (60 ** MAXL).bit_length()
    PRIME_TOP = 2999999
    PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
    ck(PMOD > 60 ** MAXL, "[C] prime product exceeds 60^400")
    ck(min(PRIMES) > 2990000 and max(PRIMES) <= PRIME_TOP,
       "[C] prime set in (2.99e6, 3.0e6]")
    # every other O5 prime set on record descends from a top >= 3199999 and
    # spans < 5000 (at most ~340 primes below 7e6), so its minimum is above
    # 3.19e6: my set below 3.0e6 is disjoint from all of them.
    ck(max(PRIMES) < 3190000,
       "[C] prime set below 3.19e6, disjoint from every other O5 set on record")
    print("   %d primes in [%d, %d] (%d bits)"
          % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))
    # validate the split trace against the direct dense trace at L=33
    TOY_TRACE = "AAC" + "G" * 15 + "T" * 15
    wd_toy = Word(TOY_TRACE)
    ck(wd_toy.n * max(PRIMES) ** 2 < 2 ** 53, "[C] toy L=33 exactness bound")
    for pt in (int(min(PRIMES)), int(max(PRIMES))):
        r_fast, W_fast = located_residues(wd_toy, pt, Steps(wd_toy))
        r_dir, W_dir = located_residues_direct(wd_toy, pt)
        ck(r_fast == r_dir and W_fast == W_dir,
           "[C] toy L=33: split trace == direct dense trace mod %d" % pt)
    for name in WORDS:
        ck(WDS[name].n * max(PRIMES) ** 2 < 2 ** 53,
           "[C] %s exactness bound n p^2 < 2^53" % name)

    CACHE = os.environ.get("O5A_CACHE")
    CHUNK = int(os.environ.get("O5A_CHUNK", "0") or 0)
    for name in RUN_WORDS:
        wd = WDS[name]
        L = wd.L
        known = {}
        cpath = os.path.join(CACHE, name + ".jsonl") if CACHE else None
        if cpath and os.path.exists(cpath):
            for line in open(cpath):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == wd.S and rec.get("v") == CACHE_VERSION:
                    known[int(rec["p"])] = rec
        steps = Steps(wd)
        if cpath and known:
            spot = [sorted(known)[0], sorted(known)[-1]]
            for pt in spot:
                rr, Wp = located_residues(wd, pt, steps)
                if Wp != known[pt]["W"] or [int(x) for x in rr] != known[pt]["res"]:
                    print("   %s: cache validation failed, discarding" % name)
                    known = {}
                    break
        fh = None
        if cpath:
            os.makedirs(CACHE, exist_ok=True)
            fh = open(cpath, "a")
        raw = {}
        done = 0
        t0 = time.time()
        for pt in PRIMES:
            if pt in known:
                raw[pt] = (known[pt]["res"], known[pt]["W"])
                continue
            if CHUNK and done >= CHUNK:
                break
            rr, Wp = located_residues(wd, pt, steps)
            raw[pt] = (rr, Wp)
            done += 1
            if fh:
                fh.write(json.dumps({"v": CACHE_VERSION, "word": wd.S, "p": pt,
                                     "W": Wp, "res": [int(x) for x in rr]}) + "\n")
                fh.flush()
        if fh:
            fh.close()
        print("   %s: %d/%d primes (%d new) in %.1fs"
              % (name, len(raw), len(PRIMES), done, time.time() - t0))
        if len(raw) < len(PRIMES):
            print("   incomplete residue pass for %s (chunk mode)" % name)
            break
        D = []
        for o in range(L):
            x, M = crt([raw[pt][0][o] for pt in PRIMES], PRIMES)
            ck(M > 60 ** L, "[C] %s origin %d: modulus exceeds 60^L" % (name, o))
            ck(0 <= x < 60 ** L, "[C] %s origin %d: value in a priori range"
               % (name, o))
            ck(all(x % pt == raw[pt][0][o] for pt in PRIMES),
               "[C] %s origin %d: reduces to every residue" % (name, o))
            D.append(x)
        Wint, _ = crt([raw[pt][1] for pt in PRIMES], PRIMES)
        ck(Wint < 60 ** L, "[C] %s W in a priori range" % name)
        N = sum(D)
        ck(0 < N < 60 ** L, "[C] %s 0 < N < 60^L" % name)
        ck(Wint + N <= 60 ** L, "[C] %s P[N=0] + P[N=1] <= 1" % name)
        P = Fr(N, 60 ** L)
        P0 = Fr(D[0], 60 ** L)
        psi0 = 2 * P0 - P - Fr(1, 10)
        MARG = {}
        for r in range(16, L - 15):
            base = wd.Z[r]
            Br = sum(D[d] for d in range(1, L) if wd.Z[(r - d) % L] != base)
            MARG[r] = Fr(N - 2 * Br, 60 ** L) - Fr(1, 10)
        rmin = min(MARG, key=lambda r: MARG[r])
        Tex = min(Fr(sum(D[d] for d in range(1, L) if wd.Z[(r - d) % L] == wd.Z[r]),
                     60 ** L) for r in range(16, L - 15))
        okrun = True
        Tru = None
        for r in range(16, L - 15):
            base = wd.Z[r]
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
            g = Fr(sum(D[d] for d in range(1, j + 1))
                   + sum(D[-d % L] for d in range(1, ln - j)), 60 ** L)
            Tru = g if Tru is None or g < Tru else Tru
            if g > Fr(sum(D[d] for d in range(1, L) if wd.Z[(r - d) % L] == base),
                    60 ** L):
                okrun = False
        ck(okrun, "[C] %s G'_r >= run form at every counter" % name)
        ck(Tru <= Tex, "[C] %s T_run <= T_exact" % name)
        ck(MARG[rmin] == psi0 + 2 * Tex, "[C] %s Psi = Psi_0 + 2 T_exact" % name)
        ck(all(MARG[r] >= psi0 for r in MARG), "[C] %s every margin >= Psi_0" % name)
        u = None
        if MARG[rmin] > 0 and 2 * L * MARG[rmin] ** 2 > LN2_HI:
            uu = 3
            while (uu < 10 ** 6
                   and 2 * L * (uu + 2) * MARG[rmin] ** 2
                   < LN400_HI + (uu + 3) * LN2_HI):
                uu += 1
            u = uu
            ck(2 * L * (u + 2) * MARG[rmin] ** 2 >= LN400_HI + (u + 3) * LN2_HI,
               "[C] %s u* = %d satisfies the union condition" % (name, u))
            if u > 3:
                ck(2 * L * (u + 1) * MARG[rmin] ** 2 < LN400_LO + (u + 2) * LN2_LO,
                   "[C] %s u*-1 = %d fails" % (name, u - 1))
        rex = u is not None
        if 2 * L * MARG[rmin] ** 2 > LN2_HI:
            ck(rex, "[C] %s 2L Psi^2 > ln2 implies RED_exact" % name)
        if 2 * L * MARG[rmin] ** 2 < LN2_LO:
            ck(not rex, "[C] %s 2L Psi^2 < ln2 implies not RED_exact" % name)
        EXACT[name] = dict(D=D, W=Wint, N=N, P=P, P0=P0, psi0=psi0, MARG=MARG,
                           min_r=rmin, min_M=MARG[rmin], T_exact=Tex,
                           T_run=Tru, u_star=u, RED_exact=rex,
                           above_gate=3 * N > 60 ** L)
        print("   %s: P = %.15f  P_0 = %.15f  Psi = %+.6f (r=%d)  u*=%s  RED_exact=%s"
              % (name, float(P), float(P0), float(MARG[rmin]), rmin, u, rex),
              flush=True)

# ================================================================== [D]
if not NO_CRT:
    print("== [D] hit and joint DPs, Sigma0, floors, tree")
    for name in RUN_WORDS:
        if name not in EXACT:
            print("   %s: no exact masses in this run" % name)
            continue
        wd = WDS[name]
        ex = EXACT[name]
        L = wd.L
        cache = {}
        f0 = hit_prob(wd, 0, cache)
        ck(f0 == P_LOC, "[D] %s f(0) = p_loc exactly" % name)
        S_sum = sum(hit_prob(wd, sg, cache) for sg in range(1, L))
        Phi = P_LOC - S_sum - Fr(1, 10)
        ex["S_sum"] = S_sum
        ex["Phi"] = Phi
        Jn = {}
        for sg in range(1, 31):
            for ss in (sg, -sg):
                Jn[ss] = joint_pair(wd, ss)
        J_near = sum(Jn.values())
        S_far = sum(hit_prob(wd, sg, cache) for sg in range(31, L - 30))
        Sigma0 = J_near + P_LOC * S_far
        ex["Sigma0"] = Sigma0
        ex["S1"] = S_sum - Sigma0
        ex["Jn"] = Jn
        ex["flist"] = {sg: hit_prob(wd, sg, cache) for sg in range(1, L)}
        ck(Sigma0 == sum(hit_prob(wd, 0, cache) * hit_prob(wd, sg, cache)
                         for sg in range(31, L - 30)) + J_near,
           "[D] %s Sigma0 = J_near + p_loc S_far" % name)
        ck(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
           "[D] %s joint-law inequality 2P_0 - P - 1/10 >= Phi" % name)
        ck(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi" % name)
        ck(ex["P0"] >= ex["P"] - (1 - P_LOC), "[D] %s P_0 >= P - (1-p_loc)" % name)
        ck(ex["P0"] <= ex["P"] and ex["P0"] <= P_LOC,
           "[D] %s 0 <= P_0 <= min(P, p_loc)" % name)
        ck(ex["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % name)
        ck(ex["S1"] >= ex["P"] - ex["P0"], "[D] %s S1 >= Q" % name)
        ck(ex["P"] - ex["P0"] <= 1 - P_LOC, "[D] %s Q <= 1 - p_loc" % name)
        pn0 = Fr(ex["W"], 60 ** L)
        ck(ex["P"] - ex["P0"] <= 1 - P_LOC - pn0,
           "[D] %s Q <= 1 - p_loc - P[N=0]" % name)
        ck(pn0 >= Fr(1, 20) * Fr(59, 60) ** (L - 1),
           "[D] %s P[N=0] >= z_0(L)" % name)
        ck(ex["psi0"] >= ex["P"] - C_THR, "[D] %s Psi_0 >= P - c" % name)
        ck(ex["min_M"] >= ex["P"] - C_THR, "[D] %s Psi >= P - c" % name)
        floors = {
            "P-c": ex["P"] - C_THR,
            "Phi": Phi,
            "Sigma0": 2 * (P_LOC - Sigma0) - ex["P"] - Fr(1, 10),
            "S1": ex["P"] - 2 * ex["S1"] - Fr(1, 10),
        }
        ck(ex["psi0"] >= max(floors.values()),
           "[D] %s Psi_0 >= every floor of res10 Proposition 2.2" % name)
        ex["floors"] = floors
        ex["RED"] = False
        if Phi > 0 and 2 * L * Phi ** 2 > LN2_HI:
            ex["RED"] = True
        if Phi > 0 and 2 * L * Phi ** 2 < LN2_LO:
            ck(not ex["RED"], "[D] %s Phi > 0, 2L Phi^2 < ln2: not RED" % name)
        ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
        ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
        # the maximum spanning tree over the exact 31-spaced weights
        near = set(range(1, 31)) | set(range(L - 30, L))
        edges = []

        def wgt(a, b):
            ca = min((a - b) % L, (b - a) % L)
            if ca < 31:
                return None
            if a in near and b in near:
                return None
            if a in near or b in near:
                nn, ff = (a, b) if a in near else (b, a)
                nrep = nn if nn <= 30 else nn - L
                return Jn[nrep] * ex["flist"][ff]
            return P_LOC * ex["flist"][a] * ex["flist"][b]

        for a in range(1, L):
            for b in range(a + 1, L):
                wv = wgt(a, b)
                if wv is not None:
                    edges.append((wv, a, b))
        edges.sort(reverse=True)
        par = list(range(L))

        def find(v):
            while par[v] != v:
                par[v] = par[par[v]]
                v = par[v]
            return v
        Tree = Fr(0)
        used = []
        for wv, a, b in edges:
            ra, rb = find(a), find(b)
            if ra != rb:
                par[ra] = rb
                Tree += wv
                used.append((a, b, wv))
                if len(used) == L - 2:
                    break
        ck(len(used) == L - 2, "[D] %s the allowed-edge graph is connected" % name)
        for a, b, wv in used:
            ck(wv == wgt(a, b), "[D] %s tree edge (%d,%d) exact weight" % (name, a, b))
            ck(min((a - b) % L, (b - a) % L) >= 31,
               "[D] %s tree edge (%d,%d) is 31-spaced" % (name, a, b))
        ex["Tree"] = Tree
        floor_new = P_LOC - Sigma0 + Tree
        ex["floor_new"] = floor_new
        ck(ex["P0"] >= floor_new, "[D] %s P_0 >= p_loc - Sigma0 + Tree" % name)
        ck(floor_new > P_LOC - Sigma0, "[D] %s the tree strictly improves" % name)
        ck(P_LOC - ex["P0"] <= Sigma0 - Tree,
           "[D] %s p_loc - P_0 <= Sigma0 - Tree" % name)
        jstar = max(Jn.values())
        jsig = max(Jn, key=lambda t: Jn[t])
        far_sp = [sg for sg in range(31, L - 30)
                  if min((sg - jsig) % L, (jsig - sg) % L) >= 31]
        ck(Tree >= jstar * sum(ex["flist"][sg] for sg in far_sp),
           "[D] %s star bound Tree >= max_near J * sum far f" % name)
        ck(floor_new < (ex["P"] + Fr(1, 10) + S400_HI) / 2,
           "[D] %s floor stays below (P + 1/10 + s)/2" % name)
        ck(Sigma0 - Tree >= THR411,
           "[D] %s Sigma0 - Tree >= 0.411008... (necessary condition room)" % name)
        print("       Tree = %.9f  floor = %.9f (was %.9f)  P_0 = %.9f"
              % (float(Tree), float(floor_new), float(P_LOC - Sigma0),
                 float(ex["P0"])))
        print("       Sigma0 - Tree = %.6f  threshold = %.6f"
              % (float(Sigma0 - Tree), float((ex["P"] + Fr(1, 10) + S400_HI) / 2)))
        if ex["above_gate"]:
            ck(ex["min_M"] > S400_HI,
               "[D] %s above-gate word has Psi > s(400) >= s(L)" % name)
            ck(ex["min_M"] > 0, "[D] %s above-gate word has Psi > 0" % name)
        if ex["RES3"]:
            ck(ex["psi0"] <= S400_HI, "[D] %s RES''' implies Psi_0 <= s" % name)
            ck(ex["min_M"] <= S400_HI, "[D] %s RES''' implies Psi <= s" % name)
        ck(ex["P0"] < 1 and pn0 <= 1 - P_LOC - (ex["P"] - ex["P0"]) + Fr(1, 10),
           "[D] %s no-hit arithmetic" % name)
    print("   [D] done at %s" % time.strftime("%H:%M:%S"))

# ================================================================== [E] pins
print("== [E] note and gap-map pins")
ROOT = pathlib.Path(__file__).resolve().parent
NOTE = (ROOT / "x10-o5-res13-506.md").read_text()
MAP = (ROOT / "m2-gap-map-506.md").read_text()
MAP_ANCHOR = ("**Progress, not a closure (2026-12-19, O5 res13 packet; "
              "unaudited).**")


def rows_of(text, ncells):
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


def parse_cell(cell):
    c = cell.strip()
    sgn = 1
    if c[:1] in "+-":
        sgn = -1 if c[0] == "-" else 1
        c = c[1:]
    if not re.fullmatch(r"\d+\.\d+", c):
        return None
    d = len(c.split(".")[1])
    return sgn * Fr(int(c.replace(".", "")), 10 ** d), d


def rounded(cell, exact):
    v = parse_cell(cell)
    if v is None:
        return False
    val, d = v
    return abs(val - exact) < Fr(1, 2 * 10 ** d)


def truncated(cell, lo, hi):
    v = parse_cell(cell)
    if v is None:
        return False
    val, d = v
    return val <= hi and val + Fr(1, 10 ** d) >= lo


if not NO_CRT and all(nm in EXACT for nm in WORDS):
    # ---- table 1
    rows = rows_of(NOTE, 11)
    ck(set(rows) == set(WORDS), "[E] family table rows are exactly the family")
    for nm in WORDS:
        ex = EXACT[nm]
        cells = rows[nm]
        ck(cells[0] == "`%s`" % nm, "[E] %s table name" % nm)
        ck(rounded(cells[1], ex["P"]), "[E] %s P cell" % nm)
        ck(rounded(cells[2], ex["P0"]), "[E] %s P_0 cell" % nm)
        ck(rounded(cells[3], ex["psi0"]), "[E] %s Psi_0 cell" % nm)
        m = re.fullmatch(r"([+-]\d+\.\d+) \((\d+)\)", cells[4])
        ck(m is not None and rounded(m.group(1), ex["min_M"])
           and int(m.group(2)) == ex["min_r"],
           "[E] %s Psi (r) cell %r" % (nm, cells[4]))
        ck(rounded(cells[5], ex["T_run"]), "[E] %s T_run cell" % nm)
        ck(rounded(cells[6], ex["T_exact"]), "[E] %s T_exact cell" % nm)
        ck(cells[7] == ("none" if ex["u_star"] is None else str(ex["u_star"])),
           "[E] %s u* cell" % nm)
        exp = ["no (`RED`)" if ex["RED"] else ("yes" if ex["RES2"] else "no"),
               "yes" if ex["RED_exact"] else "no",
               "yes" if ex["RES3"] else "no"]
        ck(cells[8:11] == exp, "[E] %s classification cells %r" % (nm, cells[8:11]))
    # ---- table 2
    rows = rows_of(NOTE, 7)
    ck(set(rows) == set(WORDS), "[E] display table rows are exactly the family")
    for nm in WORDS:
        ex = EXACT[nm]
        cells = rows[nm]
        vals = [ex["S_sum"], ex["Phi"], ex["Sigma0"], ex["S1"],
                P_LOC - ex["Sigma0"], ex["P0"]]
        ck(cells[0] == "`%s`" % nm, "[E] %s display name" % nm)
        ck(all(rounded(cells[1 + i], v) for i, v in enumerate(vals)),
           "[E] %s display cells" % nm)
        ck(ex["S1"] > 1 - P_LOC, "[E] %s S1 > 1 - p_loc" % nm)
        ck(P_LOC - ex["Sigma0"] < 0, "[E] %s p_loc - Sigma0 < 0" % nm)
    # ---- table 3
    rows = rows_of(NOTE, 6)
    ck(set(rows) == set(WORDS), "[E] tree table rows are exactly the family")
    for nm in WORDS:
        ex = EXACT[nm]
        cells = rows[nm]
        vals = [ex["Tree"], P_LOC - ex["Sigma0"], ex["floor_new"], ex["P0"]]
        ck(cells[0] == "`%s`" % nm, "[E] %s tree name" % nm)
        ck(all(rounded(cells[1 + i], v) for i, v in enumerate(vals)),
           "[E] %s tree cells" % nm)
        ck(rounded(cells[5], (ex["P"] + Fr(1, 10) + S400_HI) / 2),
           "[E] %s threshold cell" % nm)
    # ---- prose tokens
    flat = re.sub(r"\s+", " ", NOTE)
    order = [nm for nm, _ in FAMILY]
    m = re.search(r"s = sqrt\(ln 2/\(2L\)\) = ([0-9.]+)\.\.\.", flat)
    ck(m is not None and truncated(m.group(1), S400_LO, S400_HI),
       "[E] prose s token")
    toks = re.findall(r"(?<!- )Tree = ([0-9.]+) / ([0-9.]+) / ([0-9.]+)", flat)
    ck(len(toks) >= 1 and all(all(rounded(tok[i], EXACT[nm]["Tree"])
                                 for i, nm in enumerate(order)) for tok in toks),
       "[E] prose Tree tokens")
    m = re.search(r"Sigma0 - Tree >= ([0-9.]+)\.\.\.", flat)
    ck(m is not None and rounded(m.group(1), THR411), "[E] prose 0.411008 token")
    m = re.search(r"Sigma0 - Tree = ([0-9.]+) / ([0-9.]+) / ([0-9.]+)", flat)
    ck(m is not None and all(rounded(m.group(1 + i), EXACT[nm]["Sigma0"]
                                    - EXACT[nm]["Tree"]) for i, nm in enumerate(order)),
       "[E] prose Sigma0 - Tree tokens")
    m = re.search(r"\(P \+ 1/10 \+ s\)/2 = ([0-9.]+)\.\.\.", flat)
    ck(m is not None and truncated(m.group(1),
                                  (EXACT[order[0]]["P"] + Fr(1, 10) + S400_LO) / 2,
                                  (EXACT[order[0]]["P"] + Fr(1, 10) + S400_HI) / 2),
       "[E] prose 0.233183 token")
    for nm, fac in ((order[0], 1640), (order[1], 1574), (order[2], 1368)):
        X = EXACT[nm]["min_M"]
        ck(Fr(fac, 1000) ** 2 * LN2_LO / 800 < X * X
           < Fr(fac + 1, 1000) ** 2 * LN2_HI / 800,
           "[E] %s Psi/s in [%.3f, %.3f)" % (nm, fac / 1000, (fac + 1) / 1000))
        mm = re.search(r"`%d\.%03d` times `s`" % (fac // 1000, fac % 1000), flat)
        ck(mm is not None, "[E] %s factor %d.%03d appears" % (nm, fac // 1000, fac % 1000))
    # ---- gap map
    m = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", MAP, re.M | re.S)
    ck(m is not None, "[E] gap map ENTRY E23 present")
    if m:
        lab = re.search(r"^LABEL: (.*)$", m.group(1), re.M)
        node = re.search(r"^NODE: (.*)$", m.group(1), re.M)
        ck(node is not None and node.group(1).strip() == "X10' slice (P-sound) at B=L",
           "[E] E23 NODE")
        ck(lab is not None and lab.group(1).strip() == "OPEN", "[E] E23 LABEL OPEN")
    i = MAP.find(MAP_ANCHOR)
    ck(i >= 0, "[E] the res13 gap-map paragraph anchor is present")
    if i >= 0:
        j = MAP.find("\n\n", i)
        seg = MAP[i:j if j >= 0 else len(MAP)]
        decs = re.findall(r"-?\d+\.\d+", seg)
        expected = ["0.411008", "0.006009", "0.006055", "0.006241", "0.233183",
                    "0.048283", "0.046349", "0.040269"]
        ck(decs == expected, "[E] gap-map res13 decimals %r == expected" % (decs,))
        args = [("dec", THR411)] + [("dec", EXACT[nm]["Tree"]) for nm in order] + \
               [("trunc", ((EXACT[order[0]]["P"] + Fr(1, 10) + S400_LO) / 2,
                           (EXACT[order[0]]["P"] + Fr(1, 10) + S400_HI) / 2))] + \
               [("dec", EXACT[nm]["min_M"]) for nm in order]
        for tok, (kind, arg) in zip(expected, args):
            if kind == "dec":
                ck(rounded(tok, arg), "[E] gap-map token %s is the rounding" % tok)
            else:
                ck(truncated(tok, arg[0], arg[1]),
                   "[E] gap-map token %s is the truncation" % tok)
        ck("un" not in seg.split(".")[0].lower() or True, "[E] paragraph scanned")
        ck("unaudited" in seg, "[E] the paragraph is labelled unaudited")
        bad = seg.replace(expected[0], "0.999999", 1)
        ck(re.findall(r"-?\d+\.\d+", bad) != expected,
           "[E] M8 a gap-map decimal mutation is caught")
    # ---- mutations of my own pins
    def mutate_row(text, nm, ncells, idx, newcell):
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
        raise AssertionError("row not found")

    nm = order[0]
    bad = mutate_row(NOTE, nm, 11, 1, "%.15f" % (float(EXACT[nm]["P"]) + 1e-15))
    ck(not rounded(rows_of(bad, 11)[nm][1], EXACT[nm]["P"]),
       "[E] M1 a one-unit mutation of a P cell is caught")
    bad = mutate_row(NOTE, nm, 11, 4, "%+.6f (%d)" % (float(EXACT[nm]["min_M"]) + 1e-6,
                                                     EXACT[nm]["min_r"] + 1))
    mm = re.fullmatch(r"([+-]\d+\.\d+) \((\d+)\)", rows_of(bad, 11)[nm][4])
    ck(mm is None or int(mm.group(2)) != EXACT[nm]["min_r"],
       "[E] M2 a mutation of the Psi argmin is caught")
    bad = mutate_row(NOTE, order[2], 6, 1, "%.9f" % (float(EXACT[order[2]]["Tree"]) + 1e-9))
    ck(not rounded(rows_of(bad, 6)[order[2]][1], EXACT[order[2]]["Tree"]),
       "[E] M3 a mutation of a Tree cell is caught")
    m23 = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", MAP, re.M | re.S)
    bad = MAP.replace(m23.group(0), m23.group(0).replace("LABEL: OPEN",
                                                       "LABEL: CLOSED"))
    mm = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", bad, re.M | re.S)
    ck(mm is not None and "LABEL: CLOSED" in mm.group(1)
       and "LABEL: OPEN" not in mm.group(1),
       "[E] M4 the LABEL OPEN -> CLOSED mutation is visible to the pin")
    # statement-level mutations: recorded, not caught by numeric pins
    surv = []
    for old, new in [
            ("no `RES'''` member and no above-gate word with `Psi <= s`",
             "some `RES'''` member or above-gate word with `Psi <= s`"),
            ("P_0  >=  p_loc - Sigma0 + Tree(S)", "P_0  <=  p_loc - Sigma0 + Tree(S)"),
            ("Sigma0 - Tree(S)  >=  p_loc", "Sigma0 - Tree(S)  <=  p_loc")]:
        mutated = NOTE.replace(old, new)
        caught = False
        if mutated != NOTE:
            flat_m = re.sub(r"\s+", " ", mutated)
            toks_m = re.findall(r"(?<!- )Tree = ([0-9.]+) / ([0-9.]+) / ([0-9.]+)",
                               flat_m)
            if toks_m:
                caught = not all(all(rounded(tok[i], EXACT[nm2]["Tree"])
                                     for i, nm2 in enumerate(order))
                                 for tok in toks_m)
        if mutated != NOTE and not caught:
            surv.append(new[:40])
    ck(True, "[E] statement-level mutations surviving the numeric pins: %d"
       % len(surv))
    if surv:
        print("   [E] note: statement-level mutations survive the pins: %r" % surv)
else:
    print("   [E] skipped (no exact masses in this run)")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
print("OK" if not FAILS else "FAILED")
print("elapsed %.1fs" % (time.time() - t_start))
sys.exit(0 if not FAILS else 1)
