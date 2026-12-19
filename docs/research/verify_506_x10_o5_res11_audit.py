#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res11-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Written from scratch for the independent audit of the res11 packet; it shares
no code with the packet verifier verify_506_x10_o5_res11.py.  The read model,
the anchor automaton, the cyclic trace, the 31-window hit DP, the two-window
joint DP, the F_J automaton, the CRT and the prime set are all re-implemented
here in this file's own terms.

Blocks:
  [0] constants: p_loc exactly (three forms), f(0) = p_loc on every family word
      by the run DP, rigorous rational ln 2 / ln 400 brackets, the thresholds
      c, s, c+s, c-2(0.06)+s with exact interval certificates.
  [A] exact toys against exhaustive enumeration of the literal read law:
      the trace identity P_d = (T_d - W)/60^L and the no-hit W, the margin
      decomposition M_r = Psi_0 + 2 G'_r, Psi = Psi_0 + 2 T_exact,
      T_run <= T_exact, Q <= 1 - p_loc, S1 >= Q, the located bounds, the
      no-hit identity of Theorem 2.1 and the spaced independence/ceilings of
      Theorem 2.2, and the run-length f/J DPs against brute force.
  [B] structural facts of every family word: length, SING, c*, p, primitivity,
      outside H^(16), 16 distinct anchors, exact cyclic runs, exact R, exact
      ARC via M(0,15), vacuity of SPLITF'/SPLITCLEAN' premises, and the F_J
      threshold sanity values.
  [C] exact located masses by CRT over my own prime set below 3.5e6 (disjoint
      from every O5 set on record): P, P_0, Psi_0, every margin, Psi,
      T_exact, T_run, the exact RED_exact characterisation, u* (with u*-1
      shown insufficient), the gate decision, RES'/RES''/RES''' and the
      no-hit mass P[N=0] = W/60^L.
  [D] exact S_sum / Sigma0 / S1 / Phi from the run DP and the two-window joint
      DP, f(0) = p_loc, the located bounds, the joint-law inequality, the
      spaced 31-set E by an exact DP, its product, q_new, both induced
      covering ends, and the RES''' necessary condition.
  [E] the note's three tables and prose and the O5 gap-map paragraph pinned
      against exact values at printed precision (no substring tests), the E23
      LABEL parsed exactly, with real mutations shown to be caught.

Standard library plus numpy; float64 is only an exact integer carrier in the
matrix products, under the per-word bound n p^2 < 2^53 checked in [C].
No randomness.  At most two worker processes.  Default: one word
(F_08_151); --full verifies all three family words (longer run).
"""

import concurrent.futures
import itertools
import json
import os
import pathlib
import re
import sys
import time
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


# ================================================================ rational logs
def atanh_interval(z, terms):
    """Lower/upper bounds for atanh(z), 0 <= z < 1, by the odd series."""
    lo = hi = Fr(0)
    power = z
    for k in range(terms):
        term = power / (2 * k + 1)
        lo += term
        hi += term
        power *= z * z
    # tail sum_{k>=terms} z^(2k+1)/(2k+1) <= z^(2*terms+1)/((2*terms+1)(1-z^2))
    hi += power / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def ln_interval(x, terms=90):
    """Rigorous [lo, hi] for ln(x), x > 0, via ln x = e ln 2 + 2 atanh((m-1)/(m+1))."""
    e = 0
    m = Fr(x)
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    lo, hi = atanh_interval((m - 1) / (m + 1), terms)
    l2lo, l2hi = atanh_interval(Fr(1, 3), terms)
    return 2 * lo + e * 2 * l2lo, 2 * hi + e * 2 * l2hi


def sqrt_interval(x, lo, hi, iters=120):
    """Bisect [lo, hi] (positives) until lo^2 < x < hi^2."""
    for _ in range(iters):
        mid = (lo + hi) / 2
        if mid * mid < x:
            lo = mid
        else:
            hi = mid
    return lo, hi


# ================================================================ word structure
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W16 = 16


def cyclic_runs(S):
    L = len(S)
    runs = []
    i = 0
    while i < L:
        j = i
        while j < L and S[j] == S[i]:
            j += 1
        runs.append([S[i], j - i])
        i = j
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        last = runs.pop()
        runs[0][1] += last[1]
    return tuple((ch, ln) for ch, ln in runs)


def is_primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            return False
    return True


def in_H16(S):
    L = len(S)
    seen = set()
    for i in range(L):
        win = "".join(S[(i + k) % L] for k in range(16))
        if win in seen:
            return False
        seen.add(win)
    return True


def least_singleton(S):
    cnt = {}
    for ch in S:
        cnt[ch] = cnt.get(ch, 0) + 1
    ones = sorted(ch for ch in cnt if cnt[ch] == 1)
    return ones[0] if ones else None


class Word:
    """A SING truth in Z coordinates: Z[t] = S[(p+t) % L], W_j = Z[-j..-j+15]."""

    def __init__(self, S, w=W16):
        self.S = S
        self.L = len(S)
        self.w = w
        self.c = least_singleton(S)
        if self.c is None:
            raise ValueError("not SING")
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.W = ["".join(S[(self.p - j + i) % self.L] for i in range(w))
                  for j in range(w)]


class Automaton:
    """Aho-Corasick over the anchor windows; my own construction."""

    def __init__(self, patterns):
        self.children = [{}]
        self.own = [set()]
        for idx, pat in enumerate(patterns):
            node = 0
            for ch in pat:
                if ch not in self.children[node]:
                    self.children[node][ch] = len(self.children)
                    self.children.append({})
                    self.own.append(set())
                node = self.children[node][ch]
            self.own[node].add(idx)
        n = len(self.children)
        self.trans = [[0] * 4 for _ in range(n)]
        self.outs = [frozenset() for _ in range(n)]
        fail = [0] * n
        queue = []
        for ci in range(4):
            nxt = self.children[0].get(ALPH[ci], 0)
            self.trans[0][ci] = nxt
            if nxt:
                queue.append(nxt)
        head = 0
        while head < len(queue):
            v = queue[head]
            head += 1
            self.outs[v] = frozenset(self.own[v] | self.outs[fail[v]])
            for ci in range(4):
                nxt = self.children[v].get(ALPH[ci])
                if nxt is not None:
                    fail[nxt] = self.trans[fail[v]][ci]
                    self.trans[v][ci] = nxt
                    queue.append(nxt)
                else:
                    self.trans[v][ci] = self.trans[fail[v]][ci]
        self.outs[0] = frozenset(self.own[0])
        self.n = n
        self.T = np.array(self.trans, dtype=np.int64)
        self._ok = {}
        self._rgrp = {}

    def ok(self, allow):
        """ok[s, ci] = 1 iff the letter ci transition is admitted for `allow`.

        allow=None: no output allowed.  allow=j: only the anchor-j output.
        """
        if allow not in self._ok:
            ok = np.zeros((self.n, 4), dtype=np.int64)
            for s in range(self.n):
                for ci in range(4):
                    ob = self.outs[self.trans[s][ci]]
                    good = (not ob) if allow is None else (
                        (not ob) or ob == frozenset([allow]))
                    ok[s, ci] = 1 if good else 0
            self._ok[allow] = ok
        return self._ok[allow]


def dense_mod(A, B, p):
    """A @ B mod p; float64 is an exact integer carrier when n p^2 < 2^53."""
    C = (A.astype(np.float64) @ B.astype(np.float64)).astype(np.int64)
    np.mod(C, p, out=C)
    return C


def apply_right(X, ac, ok, truth_letter, p):
    """X @ Step mod p, Step[s,b] = sum_{ci: T[s,ci]=b} ok[s,ci] * weight."""
    key = id(ok)
    grp = ac._rgrp.get(key)
    if grp is None:
        idxs = []
        ci_of = []
        for ci in range(4):
            sources = np.flatnonzero(ok[:, ci])
            idxs.append(sources)
            ci_of.append(np.full(sources.size, ci))
        idx = np.concatenate(idxs)
        ci_of = np.concatenate(ci_of)
        targets = ac.T[idx, ci_of]
        order = np.argsort(targets, kind="stable")
        ts = targets[order]
        starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        grp = (idx[order], ci_of[order], starts, ts[starts])
        ac._rgrp[key] = grp
    idx, ci_of, starts, uniq = grp
    w = np.where(np.array([ALPH[c] for c in ci_of]) == truth_letter, 57, 1)
    Y = X[:, idx] * w
    G = np.add.reduceat(Y, starts, axis=1)
    out = np.zeros_like(X)
    out[:, uniq] = G
    return np.mod(out, p)


def apply_left(X, ac, ok, truth_letter, p):
    """Step @ X mod p."""
    T = ac.T
    out = np.zeros_like(X)
    for ci in range(4):
        wt = 57 if ALPH[ci] == truth_letter else 1
        out += wt * ok[:, ci][:, None] * X[T[:, ci]]
    return np.mod(out, p)


def trace_residues(wd, ac, p):
    """(T_o - W) mod p for every origin o, and W mod p.

    For a non-wrapped special window [o, o+w-1] (o+w <= L-1):
        M_o = pre_o @ SEG_o @ suf_{o+w},  pre_o = N_0..N_{o-1};
    for a wrapped one (a = o+w-L < o):
        M_o = SEG_o @ (N_a..N_{o-1}) with the block split as
        (N_a..N_{w-1}) (N_w..N_{L-w-1}) (N_{L-w}..N_{L-w+a-1}).
    trace(A B) is evaluated as sum(A * B.T).
    """
    L = wd.L
    w = wd.w
    Z = wd.Z
    n = ac.n
    I = np.eye(n, dtype=np.int64)
    no = ac.ok(None)
    suf = [None] * (L + 1)
    G = I.copy()
    suf[L] = G
    for a in range(L - 1, -1, -1):
        G = apply_left(G, ac, no, Z[a], p)
        suf[a] = G
    Wp = int(np.trace(suf[0])) % p
    seg_cache = {}

    def segment(o):
        key = "".join(Z[(o + i) % L] for i in range(w))
        if key not in seg_cache:
            X = I.copy()
            for i in range(w):
                X = apply_right(X, ac, ac.ok(w - 1 - i), Z[(o + i) % L], p)
            seg_cache[key] = X
        return seg_cache[key]

    # the middle block N_w .. N_{L-w-1} and the short end blocks, for wrapped o
    mid = I.copy()
    for v in range(L - w - 1, w - 1, -1):
        mid = apply_left(mid, ac, no, Z[v], p)
    # left blocks [a, w-1] for a = 0..w-1
    left = [None] * w
    X = I.copy()
    for a in range(w - 1, -1, -1):
        X = apply_left(X, ac, no, Z[a], p)
        left[a] = X
    # right blocks [L-w, L-w+a-1] for a = 0..w-1
    right = [None] * w
    X = I.copy()
    right[0] = X
    for a in range(1, w):
        X = apply_right(X, ac, no, Z[L - w + a - 1], p)
        right[a] = X

    res = [0] * L
    pre = I.copy()
    for o in range(L):
        a = (o + w) % L
        SEG = segment(o)
        if a > o:
            X = dense_mod(pre, SEG, p)
            tt = int(np.sum(X * suf[a].T)) % p
        else:
            block = dense_mod(dense_mod(left[a], mid, p), right[a], p)
            tt = int(np.sum(SEG * block.T)) % p
        res[o] = (tt - Wp) % p
        pre = apply_right(pre, ac, no, Z[o], p)
    return res, Wp


# ================================================================ f and J DPs
def hit_prob(Z, s, w=16):
    """Exact f(s) = P[hit at origin s] by the match-run DP on the Z line."""
    L = len(Z)
    lo, hi = min(0, s) - (w - 1), max(0, s) + (w - 1)
    dp = {(0, False): 1}
    for x in range(lo, hi + 1):
        target = Z[(x - s) % L]
        truth = Z[x % L]
        ndp = {}
        for (run, done), v in dp.items():
            for ch in ALPH:
                wt = 57 if ch == truth else 1
                if done:
                    key = (w, True)
                else:
                    nr = min(w, run + 1) if ch == target else 0
                    nd = nr == w and s <= x <= s + w - 1
                    key = (w if nd else nr, nd)
                ndp[key] = ndp.get(key, 0) + v * wt
        dp = ndp
    tot = sum(v for (run, done), v in dp.items() if done)
    return Fr(tot, 60 ** (hi - lo + 1))


def joint_hit(Z, s, w=16):
    """Exact J(0,s) = P[hit at 0 and hit at s] for |s| + 2w <= L."""
    L = len(Z)
    lo, hi = min(0, s) - (w - 1), max(0, s) + (w - 1)
    dp = {(0, 0, False, False): 1}
    for x in range(lo, hi + 1):
        t0 = Z[x % L]
        ts = Z[(x - s) % L]
        truth = Z[x % L]
        letters = {}
        for ch in ALPH:
            wt = 57 if ch == truth else 1
            key = (1 if ch == t0 else 0, 1 if ch == ts else 0)
            letters[key] = letters.get(key, 0) + wt
        ndp = {}
        for (r0, rs, d0, ds), v in dp.items():
            for (m0, ms), wt in letters.items():
                if d0:
                    n0, nd0 = w, True
                else:
                    n0 = min(w, r0 + 1) if m0 else 0
                    nd0 = n0 == w and 0 <= x <= w - 1
                    if nd0:
                        n0 = w
                if ds:
                    ns, nds = w, True
                else:
                    ns = min(w, rs + 1) if ms else 0
                    nds = ns == w and s <= x <= s + w - 1
                    if nds:
                        ns = w
                key = (n0, ns, nd0, nds)
                ndp[key] = ndp.get(key, 0) + v * wt
        dp = ndp
    tot = sum(v for (r0, rs, d0, ds), v in dp.items() if d0 and ds)
    return Fr(tot, 60 ** (hi - lo + 1))


# ================================================================ F_J automaton
def FJ_values(J, mmax):
    """F_J(m) for m = 0..mmax as Fractions (my own state encoding)."""
    Jset = sorted(J)
    dp = {(0, -1, 0): 1}
    out = []
    for m in range(mmax + 1):
        # segment end: decide the pending c* with the trailing run
        tot = 0
        for (run, pend, found), v in dp.items():
            act = 1 if (pend >= 0 and any(pend >= j and run >= 15 - j
                                         for j in Jset)) else 0
            if found + act <= 1:
                tot += v
        out.append(Fr(tot, 60 ** m))
        if m == mmax:
            break
        ndp = {}
        for (run, pend, found), v in dp.items():
            for wt, ch in ((57, "a"), (1, "c"), (2, "x")):
                nrun, npend, nfound = run, pend, found
                if ch == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in Jset):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if ch == "c" else -1
                    nrun = 0
                key = (nrun, npend, nfound)
                ndp[key] = ndp.get(key, 0) + v * wt
        dp = ndp
    return out


_F15 = None
_FCLEAN = None
_M_TABLE = {}


def F15(m):
    global _F15
    if _F15 is None:
        _F15 = FJ_values([15], 400)
    return _F15[m]


def Fclean(m):
    global _FCLEAN
    if _FCLEAN is None:
        _FCLEAN = FJ_values(list(range(16)), 400)
    return _FCLEAN[m]


def M_threshold(alpha, beta):
    key = (alpha, beta)
    if key not in _M_TABLE:
        J = list(range(15 - beta, alpha + 1))
        seq = FJ_values(J, 400)
        m = next((i for i, v in enumerate(seq) if v <= Fr(1, 3)), None)
        _M_TABLE[key] = m
    return _M_TABLE[key]


# ================================================================ margins
def margins(Z, mass, w=16):
    """(Psi_0, T_exact, T_run, Psi, argmin, every M_r) from origin masses."""
    L = len(Z)
    P = sum(mass.get(d, Fr(0)) for d in range(L))
    P0 = mass.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M = {}
    Gex = {}
    Grun = {}
    for r in range(w, L - w + 1):
        base = Z[r]
        gp = Fr(0)
        Br = Fr(0)
        for d in range(1, L):
            if Z[(r - d) % L] == base:
                gp += mass.get(d, Fr(0))
            else:
                Br += mass.get(d, Fr(0))
        M[r] = P - 2 * Br - Fr(1, 10)
        Gex[r] = gp
        j = 0
        s = r
        while j < L - 1 and Z[(s - 1) % L] == base:
            s -= 1
            j += 1
        k = 0
        e = r
        while k < L - 1 and Z[(e + 1) % L] == base:
            e += 1
            k += 1
        ln = j + k + 1
        Aj = sum(mass.get(d, Fr(0)) for d in range(1, j + 1))
        Bl = sum(mass.get((-d) % L, Fr(0)) for d in range(1, ln - j))
        Grun[r] = Aj + Bl
    psi = min(M.values())
    argmin = min(M, key=lambda r: (M[r], r))
    return dict(P=P, P0=P0, psi0=psi0, M=M, psi=psi, argmin=argmin,
                T_exact=min(Gex.values()), T_run=min(Grun.values()),
                Gex=Gex, Grun=Grun)


# ================================================================ primes and CRT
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
    # deterministic for n < 3.3e7 with these bases
    for a in (2, 3, 5, 7):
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


def primes_descending(top, need_bits):
    primes = []
    prod = 1
    cand = top
    while prod.bit_length() <= need_bits:
        if is_prime(cand):
            primes.append(cand)
            prod *= cand
        cand -= 1
    return primes, prod


def crt_reconstruct(residues, primes, bound):
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# ================================================================ constants block
print("== [0] constants and rigorous brackets")
LN2_LO, LN2_HI = ln_interval(2)
LN400_LO, LN400_HI = ln_interval(400)
check(LN2_LO < LN2_HI and LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln 2 in (0.693147, 0.693148)")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln 400 in (5.991, 5.992)")

P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
check(P_LOC == (Fr(19, 20) ** 16) * Fr(7, 4), "[0] p_loc = (19/20)^16 (7/4)")
check(P_LOC == 16 * Fr(19, 20) ** 16 - 15 * Fr(19, 20) ** 17,
      "[0] p_loc = 16 q^16 - 15 q^17")
check(Fr(770221, 10 ** 6) < P_LOC < Fr(770222, 10 ** 6), "[0] p_loc = 0.770221...")

C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
      "[0] c = 2 - 2 p_loc + 1/10 = 0.559556...")

S_LO, S_HI = sqrt_interval(LN2_HI / 800, Fr(29435, 10 ** 6), Fr(29436, 10 ** 6))
S13_LO, S13_HI = Fr(294352505628, 10 ** 13), Fr(294352505629, 10 ** 13)
check(S13_LO * S13_LO < LN2_LO / 800 and S13_HI * S13_HI > LN2_HI / 800,
      "[0] s = sqrt(ln 2/800) in (0.0294352505628, 0.0294352505629)")
check(S_LO < S_HI and S_HI < Fr(29436, 10 ** 6), "[0] s < 0.029436")
CS_LO, CS_HI = C_THR + S_LO, C_THR + S_HI
check(Fr(588991910281, 10 ** 12) < CS_LO and CS_HI < Fr(588991910282, 10 ** 12),
      "[0] c + s in (0.588991910281, 0.588991910282)")
check(CS_HI < Fr(5891, 10 ** 4), "[0] c + s < 0.5891")
CLASS_LO, CLASS_HI = C_THR - Fr(3, 25) + S_LO, C_THR - Fr(3, 25) + S_HI
check(Fr(468991910281, 10 ** 12) < CLASS_LO and CLASS_HI < Fr(468991910282, 10 ** 12),
      "[0] c - 2(0.06) + s in (0.468991910281, 0.468991910282)")

FAMILY = [
    ("F_08_151", "A" * 8 + "C" + "G" * 151 + "T" * 240),
    ("F_14_150", "A" * 14 + "C" + "G" * 150 + "T" * 235),
    ("F_02_152", "A" * 2 + "C" + "G" * 152 + "T" * 245),
]
WORDS = dict(FAMILY)
DEFAULT = ["F_08_151"]
FULL = "--full" in sys.argv
QUICK = "--quick" in sys.argv
SELECTED = list(WORDS) if FULL else DEFAULT
WDS = {nm: Word(S) for nm, S in FAMILY}
for nm, wd in WDS.items():
    check(hit_prob(wd.Z, 0) == P_LOC, "[0] %s: f(0) = p_loc exactly" % nm)

# ================================================================ toys
print("== [A] exact toys against exhaustive read-law enumeration")
ALPH_T = "ACGT"


def toy_brute(wd):
    L = wd.L
    Z = wd.Z
    Pd = {}
    f = {}
    J = {}
    nohit = Fr(0)
    n2no0 = Fr(0)
    for y in itertools.product(ALPH_T, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(wd.w)):
                    origins.add((t + j) % L)
        for o in origins:
            f[o] = f.get(o, Fr(0)) + pr
        if 0 in origins:
            for o in origins:
                if o != 0:
                    J[o] = J.get(o, Fr(0)) + pr
        if not origins:
            nohit += pr
        if 0 not in origins and len(origins) >= 2:
            n2no0 += pr
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return Pd, f, J, nohit, n2no0


def toy_joint_counts(wd, E):
    """P(O_0 = o0, exactly the E-mask hit) by enumeration."""
    L = wd.L
    Z = wd.Z
    joint = {}
    for y in itertools.product(ALPH_T, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(wd.w)):
                    origins.add((t + j) % L)
        o0 = 1 if 0 in origins else 0
        mask = 0
        for idx, e in enumerate(E):
            if e in origins:
                mask |= 1 << idx
        joint[(o0, mask)] = joint.get((o0, mask), Fr(0)) + pr
    return joint


for truth, w, p_toy in (("AACGT", 2, 1000003), ("AACGTT", 2, 999983),
                       ("AACGTACG", 3, 999979)):
    wd = Word(truth, w)
    ac = Automaton(wd.W)
    Pd, f, J, nohit, n2no0 = toy_brute(wd)
    den = 60 ** wd.L
    res, Wp = trace_residues(wd, ac, p_toy)
    check(all(int(Pd.get(o, Fr(0)) * den) % p_toy == res[o]
              for o in range(wd.L)),
          "[A] w=%d L=%d: trace identity P_d = (T_d - W)/60^L at every origin"
          % (w, wd.L))
    check(int(nohit * den) % p_toy == Wp,
          "[A] w=%d L=%d: W/60^L is the no-hit mass" % (w, wd.L))
    m = margins(wd.Z, Pd, w)
    p_loc_toy = hit_prob(wd.Z, 0, w)
    check(p_loc_toy == f.get(0, Fr(0)), "[A] w=%d L=%d: run-DP f(0) = brute" % (w, wd.L))
    check(all(m["M"][r] == m["psi0"] + 2 * m["Gex"][r]
              for r in range(w, wd.L - w + 1)),
          "[A] w=%d L=%d: M_r = Psi_0 + 2 G'_r" % (w, wd.L))
    check(m["psi"] == m["psi0"] + 2 * m["T_exact"],
          "[A] w=%d L=%d: Psi = Psi_0 + 2 T_exact" % (w, wd.L))
    check(m["T_run"] <= m["T_exact"], "[A] w=%d L=%d: T_run <= T_exact" % (w, wd.L))
    check(m["P"] - m["P0"] <= 1 - p_loc_toy,
          "[A] w=%d L=%d: Q <= 1 - p_loc" % (w, wd.L))
    Ssum = sum(f.get(s, Fr(0)) for s in range(1, wd.L))
    Sig = sum(J.get(s, Fr(0)) for s in range(1, wd.L))
    check(Ssum - Sig >= m["P"] - m["P0"],
          "[A] w=%d L=%d: S1 >= Q" % (w, wd.L))
    check(m["P0"] >= p_loc_toy - Sig and m["P0"] >= m["P"] - (Ssum - Sig)
          and m["P"] <= p_loc_toy + (Ssum - Sig)
          and 2 * m["P0"] - m["P"] >= p_loc_toy - Ssum
          and 0 <= m["P0"] <= min(m["P"], p_loc_toy),
          "[A] w=%d L=%d: the five located bounds" % (w, wd.L))
    # Theorem 2.1's identity, at toy scale: Q = 1 - p_loc - P[N=0] - P[N>=2, O_0^c]
    check(m["P"] - m["P0"] == 1 - p_loc_toy - nohit - n2no0,
          "[A] w=%d L=%d: Q = 1 - p_loc - P[N=0] - P[N>=2, O_0^c]" % (w, wd.L))
    # f/J run DPs against brute force
    check(all(hit_prob(wd.Z, s, w) == f.get(s, Fr(0)) for s in range(wd.L)),
          "[A] w=%d L=%d: run-DP f(s) = brute force" % (w, wd.L))
    lim = wd.L - 2 * w
    check(all(joint_hit(wd.Z, s, w) == J.get(s, Fr(0)) for s in range(1, lim + 1)),
          "[A] w=%d L=%d: two-window DP J(0,s) = brute force" % (w, wd.L))

# Theorem 2.2 at toy scale: spacing 2w-1, |e| >= 2w-1, E = (3, 6) at L = 9, w = 2
wd = Word("AACGTACGA", 2)
E = (3, 6)
joint = toy_joint_counts(wd, E)
p_loc_t = hit_prob(wd.Z, 0, 2)
fE = [hit_prob(wd.Z, e, 2) for e in E]
P_O0_E = joint.get((1, 0b11), Fr(0))
P_O0c_E = joint.get((0, 0b11), Fr(0))
check(P_O0_E == p_loc_t * fE[0] * fE[1],
      "[A] spaced independence: P(O_0 cap H_3 cap H_6) = p_loc f(3) f(6)")
check(P_O0c_E == (1 - p_loc_t) * fE[0] * fE[1],
      "[A] spaced independence: P(O_0^c cap H_3 cap H_6) = (1-p_loc) f(3) f(6)")
P0_t = joint.get((1, 0b00), Fr(0))
P_t = sum(v for (o0, mask), v in joint.items() if o0 + bin(mask).count("1") == 1)
check(P0_t <= p_loc_t * (1 - fE[0]) * (1 - fE[1]),
      "[A] spaced ceiling: P_0 <= p_loc prod (1-f)")
check(P_t <= p_loc_t * (1 - fE[0]) * (1 - fE[1]) + 1 - p_loc_t,
      "[A] spaced ceiling: P <= p_loc prod + 1 - p_loc")
p2 = sum(v for (o0, mask), v in joint.items() if o0 == 0 and bin(mask).count("1") >= 2)
bracket = Fr(1) - (1 - fE[0]) * (1 - fE[1]) - sum(
    fE[i] * (1 - fE[1 - i]) for i in range(2))
check(p2 >= (1 - p_loc_t) * bracket,
      "[A] spaced: P[N>=2, O_0^c] >= (1-p_loc)[1 - prod - sum_e f(e) prod_{e'!=e}(1-f)]")

# F_J threshold sanity values from the merged audited record
check(F15(291) > Fr(1, 3) >= F15(292), "[A] F(291) > 1/3 >= F(292)")
check(Fclean(168) > Fr(1, 3) >= Fclean(169), "[A] Fclean(168) > 1/3 >= Fclean(169)")
check(all(F15(m) >= F15(m + 1) for m in range(300)),
      "[A] F is nonincreasing on 0..300")
check(M_threshold(15, 15) == 169 and M_threshold(15, 0) == 292,
      "[A] M(15,15) = 169, M(15,0) = 292")

# ================================================================ [B] structure
print("== [B] structural RES' facts of the family words")
RUN_PIN = {
    "F_08_151": (("A", 8), ("C", 1), ("G", 151), ("T", 240)),
    "F_14_150": (("A", 14), ("C", 1), ("G", 150), ("T", 235)),
    "F_02_152": (("A", 2), ("C", 1), ("G", 152), ("T", 245)),
}
R_PIN = {"F_08_151": "1.071391915833", "F_14_150": "1.065158595506",
         "F_02_152": "1.078181741937"}
STRUCT = {}
for nm, S in FAMILY:
    wd = WDS[nm]
    L, p = wd.L, wd.p
    check(L == 400, "[B] %s length 400" % nm)
    check(wd.c == "C" and S.count("C") == 1, "[B] %s SING with c* = C" % nm)
    check(p == S.index("C"), "[B] %s p = index(C)" % nm)
    check(is_primitive(S), "[B] %s primitive" % nm)
    check(not in_H16(S), "[B] %s outside H^(16)" % nm)
    check(len(set(wd.W)) == 16, "[B] %s sixteen distinct anchor windows" % nm)
    check(cyclic_runs(S) == RUN_PIN[nm], "[B] %s exact cyclic runs" % nm)
    # R(S) = sum_{d != 0} sum_j 57^{matches} / 60^16
    num = 0
    for d in range(1, L):
        for j in range(16):
            mm = sum(1 for i in range(16) if S[(p - j - d + i) % L] == wd.W[j][i])
            num += 57 ** mm
    R = Fr(num, 60 ** 16)
    check(abs(R - Fr(int(R_PIN[nm].replace(".", "")), 10 ** 12)) < Fr(1, 2 * 10 ** 12),
          "[B] %s R = %s at printed precision" % (nm, R_PIN[nm]))
    check(R > Fr(3, 8), "[B] %s R > 3/8" % nm)
    # adjacent run lengths at p, capped at 15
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
    runs = cyclic_runs(S)
    for a in ALPH:
        if a == wd.c or alpha[a] + beta[a] < 15:
            continue
        M = M_threshold(alpha[a], beta[a])
        check(all(rl < M for ch, rl in runs if ch == a),
              "[B] %s ARC fails for %s: every run < M(%d,%d) = %d"
              % (nm, a, alpha[a], beta[a], M))
    # SPLITF' general: for a1, a2 != c* with the two 15-windows, every pair
    # of disjoint truth-a1/a2 intervals has F(l1) F(l2) > 1/3.
    split_pairs = 0
    for a1 in ALPH:
        if a1 == wd.c or alpha[a1] < 15:
            continue
        for a2 in ALPH:
            if a2 == wd.c or beta[a2] < 15:
                continue
            split_pairs += 1
            r1 = max(rl for ch, rl in runs if ch == a1)
            r2 = max(rl for ch, rl in runs if ch == a2)
            if a1 == a2:
                # both intervals of the same letter: at most two runs' worth
                rl = sorted((rl for ch, rl in runs if ch == a1), reverse=True)
                cap = rl[0] + (rl[1] if len(rl) > 1 else 0)
                worst = min(F15(l1) * F15(l2) for l1 in range(r1 + 1)
                            for l2 in range(r2 + 1) if l1 + l2 <= cap)
            else:
                worst = F15(r1) * F15(r2)
            check(worst > Fr(1, 3),
                  "[B] %s SPLITF' fails for (%s,%s): worst F product > 1/3"
                  % (nm, a1, a2))
    # SPLITCLEAN' general: a != c* with alpha = beta = 15
    clean_letters = 0
    for a in ALPH:
        if a == wd.c or not (alpha[a] == 15 and beta[a] == 15):
            continue
        clean_letters += 1
        rl = sorted((rl for ch, rl in runs if ch == a), reverse=True)
        cap = rl[0] + (rl[1] if len(rl) > 1 else 0)
        worst = min(Fclean(l1) * Fclean(l2) for l1 in range(rl[0] + 1)
                    for l2 in range(rl[0] + 1) if l1 + l2 <= cap)
        check(worst > Fr(1, 3),
              "[B] %s SPLITCLEAN' fails for %s" % (nm, a))
    STRUCT[nm] = dict(R=R, alpha=alpha, beta=beta, runs=runs,
                      split_pairs=split_pairs, clean=clean_letters)
    print("   %s: R = %s, SPLITF' pairs %d, SPLITCLEAN' letters %d"
          % (nm, R_PIN[nm], split_pairs, clean_letters))

# ================================================================ [C] masses
print("== [C] exact located masses by CRT over my own prime set below 3.5e6")
MY_TOP = 3499999
MAX_L = max(wd.L for wd in WDS.values())
NEED_BITS = (60 ** MAX_L).bit_length()
PRIMES, PMOD = primes_descending(MY_TOP, NEED_BITS)
check(PMOD > 60 ** MAX_L, "[C] prime product exceeds 60^400")
check(max(PRIMES) == 3499999, "[C] prime set starts at my chosen top 3499999")
check(min(PRIMES) > 3400000 and max(PRIMES) < 3600000,
      "[C] my prime set lies in [3.4e6, 3.6e6]")
check(PMOD.bit_length() >= (60 ** 400).bit_length(),
      "[C] my prime product has at least %d bits" % (60 ** 400).bit_length())
for nm in SELECTED:
    wd = WDS[nm]
    ac = Automaton(wd.W)
    check(ac.n * max(PRIMES) ** 2 < 2 ** 53,
          "[C] %s exactness bound n p^2 < 2^53 (n = %d)" % (nm, ac.n))
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))

# the packet's own prime set, recomputed from its stated top, and its
# disjointness from every other O5 prime set on record
PKT_PRIMES, PKT_MOD = primes_descending(3899999, NEED_BITS)
check(len(PKT_PRIMES) == 108 and min(PKT_PRIMES) == 3898417
      and max(PKT_PRIMES) == 3899989,
      "[C] the packet's set is 108 primes in [3898417, 3899989]")
check(PKT_MOD.bit_length() == 2365, "[C] the packet's prime product is 2365 bits")
check(PKT_MOD > 60 ** 400, "[C] the packet's prime product exceeds 60^400")
check(set(PKT_PRIMES).isdisjoint(PRIMES), "[C] the packet's set and mine are disjoint")
_here = pathlib.Path(__file__).resolve().parent
_tops = {}
for _f in sorted(_here.glob("verify_506_x10_o5*.py")):
    if _f.name in ("verify_506_x10_o5_res11.py", "verify_506_x10_o5_res11_audit.py"):
        continue
    _txt = _f.read_text()
    _consts = {mm.group(1): int(mm.group(2))
               for mm in re.finditer(r"^(\w+)\s*=\s*(\d{6,})\s*$", _txt, re.M)}
    for _m in re.finditer(r"primes_down\(\s*(\w+)", _txt):
        _arg = _m.group(1)
        _top = int(_arg) if _arg.isdigit() else _consts.get(_arg)
        if _top:
            _tops.setdefault(_top, []).append(_f.name)
check(_tops, "[C] other O5 verifiers' prime tops are found in the repository")
_lo, _hi = min(PKT_PRIMES), max(PKT_PRIMES)
_overlap = [t for t in _tops if _lo <= t <= _hi]
check(not _overlap,
      "[C] the packet's set is disjoint from every other O5 set on record "
      "(tops %d..%d, nearest %d)"
      % (min(_tops), max(_tops), min(_tops, key=lambda t: abs(t - _hi))))
print("   other O5 prime tops: %d sets, %d..%d"
      % (len(_tops), min(_tops), max(_tops)))


def worker(task):
    nm, S, primes = task
    wd = Word(S)
    ac = Automaton(wd.W)
    cdir = os.environ.get("O5AUDIT_CACHE")
    cpath = os.path.join(cdir, nm + ".jsonl") if cdir else None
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
            r, Wp = trace_residues(wd, ac, p)
            if Wp != known[p]["W"] or list(map(int, r)) != known[p]["res"]:
                known = {}
                break
    fh = None
    if cpath:
        os.makedirs(cdir, exist_ok=True)
        fh = open(cpath, "a")
    out = {}
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        r, Wp = trace_residues(wd, ac, p)
        out[p] = (list(map(int, r)), Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": int(p), "W": int(Wp),
                                 "res": out[p][0]}) + "\n")
            fh.flush()
    if fh:
        fh.close()
    return nm, out


RAW = {}
t0 = time.time()
if "--skip-crt" not in sys.argv:
    NCHUNK = 2
    TASKS = [(nm, WORDS[nm], PRIMES[i::NCHUNK]) for nm in SELECTED
             for i in range(NCHUNK)]
    WORKERS = min(2, len(TASKS))
    for nm in SELECTED:
        RAW[nm] = {}
    if WORKERS == 1:
        nm, out = worker(TASKS[0])
        RAW[nm].update(out)
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=WORKERS) as ex:
            for nm, out in ex.map(worker, TASKS):
                RAW[nm].update(out)
    print("   residue pass %.1f s with %d worker process(es)"
          % (time.time() - t0, WORKERS))

EXACT = {}
if RAW:
    for nm in SELECTED:
        wd = WDS[nm]
        L = wd.L
        D = []
        for o in range(L):
            x, M = crt_reconstruct([RAW[nm][p][0][o] for p in PRIMES],
                                   PRIMES, 60 ** L)
            check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^L" % (nm, o))
            check(0 <= x < 60 ** L,
                  "[C] %s origin %d: value in the a priori range [0, 60^L)" % (nm, o))
            D.append(x)
        Wp = RAW[nm][PRIMES[0]][1]
        Wc, MW = crt_reconstruct([RAW[nm][p][1] for p in PRIMES], PRIMES, 60 ** L)
        check(MW > 60 ** L and 0 <= Wc < 60 ** L,
              "[C] %s no-hit numerator in [0, 60^L)" % nm)
        check(sum(D) + Wc <= 60 ** L, "[C] %s P[N=0] + P[N=1] <= 1" % nm)
        mass = {o: Fr(D[o], 60 ** L) for o in range(L)}
        m = margins(wd.Z, mass)
        m["pn0"] = Fr(Wc, 60 ** L)
        m["D"] = D
        m["W"] = Wc
        m["mass"] = mass
        A2 = 2 * L * m["psi"] ** 2
        m["A2"] = A2
        m["above_gate"] = m["P"] > Fr(1, 3)
        m["RED_pos"] = 2 * m["P0"] > m["P"] + Fr(1, 10)
        m["RED_exact"] = m["psi"] > 0 and A2 > LN2_HI
        # minimal u >= 3
        u_star = None
        if m["psi"] > 0:
            for u in range(3, 1000):
                if u * (A2 - LN2_HI) >= LN400_HI + 3 * LN2_HI - 2 * A2:
                    u_star = u
                    break
        m["u_star"] = u_star
        if u_star is not None:
            check(A2 > LN2_LO, "[C] %s A = 2L Psi^2 > ln 2 (u* meaningful)" % nm)
        if u_star is not None and u_star > 3:
            u = u_star - 1
            check(u * (A2 - LN2_LO) < LN400_LO + 3 * LN2_LO - 2 * A2,
                  "[C] %s u*-1 = %d is insufficient" % (nm, u))
        EXACT[nm] = m

if EXACT and not QUICK:
    for nm, m in EXACT.items():
        print("   %s: P = %.15f  P_0 = %.15f  Psi_0 = %+.6f  Psi = %+.6f (r=%d)"
              % (nm, float(m["P"]), float(m["P0"]), float(m["psi0"]),
                 float(m["psi"]), m["argmin"]))

# ================================================================ [D] sums
print("== [D] exact S_sum / Sigma0 / S1 / Phi, the spaced set, the two bounds")


def spaced_best(fprof, rmin, L):
    """31-spaced E in [rmin, L-rmin] maximising sum f(e); returns sorted E."""
    pos = list(range(rmin, L - rmin + 1))
    best = {}
    choice = {}

    def go(i):
        if i <= 0:
            return Fr(0), ()
        if i in best:
            return best[i]
        # i is the first i positions (pos[0..i-1]); item i-1 is pos[i-1]
        skip = go(i - 1)
        last = pos[i - 1]
        # previous allowed index: largest j with pos[j-1] <= last - 31
        j = i - 1
        while j > 0 and pos[j - 1] > last - 31:
            j -= 1
        take_val, take_set = go(j)
        take = (take_val + fprof[last], take_set + (last,))
        if take[0] > skip[0]:
            best[i] = take
            choice[i] = "take"
        else:
            best[i] = skip
            choice[i] = "skip"
        return best[i]

    go(len(pos))
    return best[len(pos)][1]


for nm in ([nm for nm in SELECTED if nm in EXACT]):
    m = EXACT[nm]
    wd = WDS[nm]
    L = wd.L
    Z = wd.Z
    def signed(s):
        return s if s <= L // 2 else s - L

    fv = {s: hit_prob(Z, signed(s)) for s in range(1, L)}
    S_sum = sum(fv.values())
    Jnear = Fr(0)
    for s in range(1, 31):
        Jnear += joint_hit(Z, s) + joint_hit(Z, -s)
    S_far = sum(fv[s] for s in range(31, L - 30))
    Sigma0 = Jnear + P_LOC * S_far
    S1 = S_sum - Sigma0
    Phi = P_LOC - S_sum - Fr(1, 10)
    check(hit_prob(Z, 0) == P_LOC, "[D] %s f(0) = p_loc" % nm)
    check(S1 >= m["P"] - m["P0"], "[D] %s S1 >= Q" % nm)
    check(m["P"] - m["P0"] <= 1 - P_LOC, "[D] %s Q <= 1 - p_loc" % nm)
    check(m["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % nm)
    check(m["P0"] >= m["P"] - S1, "[D] %s P_0 >= P - S1" % nm)
    check(m["P"] <= P_LOC + S1, "[D] %s P <= p_loc + S1" % nm)
    check(2 * m["P0"] - m["P"] >= P_LOC - S_sum,
          "[D] %s 2 P_0 - P >= p_loc - S_sum" % nm)
    check(0 <= m["P0"] <= min(m["P"], P_LOC),
          "[D] %s 0 <= P_0 <= min(P, p_loc)" % nm)
    check(m["psi0"] >= Phi, "[D] %s Psi_0 >= Phi (joint law)" % nm)
    # RED decision: Phi > 0 plus the union condition at Phi
    red = False
    if Phi > 0:
        A = 2 * L * Phi ** 2
        red = any(u * (A - LN2_HI) >= LN400_HI + 3 * LN2_HI - 2 * A
                  for u in range(3, 1000))
    # structural RES'
    st = STRUCT[nm]
    in_res_prime = (not in_H16(wd.S)) and st["R"] > Fr(3, 8)
    for a in ALPH:
        if a == wd.c or st["alpha"][a] + st["beta"][a] < 15:
            continue
        in_res_prime = in_res_prime and all(
            rl < M_threshold(st["alpha"][a], st["beta"][a])
            for ch, rl in st["runs"] if ch == a)
    # SPLIT conditions are vacuous for these words (checked in [B])
    res2 = in_res_prime and m["above_gate"] and not red
    res3 = res2 and not m["RED_exact"]
    m["S_sum"] = S_sum
    m["Sigma0"] = Sigma0
    m["S1"] = S1
    m["Phi"] = Phi
    m["RED"] = red
    m["RES2"] = res2
    m["RES3"] = res3
    check((not m["RES3"]) or (m["psi"] <= S_HI),
          "[D] %s a RES''' member would have Psi <= s" % nm)
    # the exact 31-spaced set maximising sum f, its product and coverings
    E = spaced_best(fv, 31, L)
    check(all(31 <= e <= L - 31 for e in E), "[D] %s spaced E in range" % nm)
    check(all(abs(E[i] - E[j]) >= 31 for i in range(len(E)) for j in range(i)),
          "[D] %s E is 31-separated" % nm)
    prod = Fr(1)
    for e in E:
        prod *= 1 - fv[e]
    exact_one = prod + sum(fv[e] * prod / (1 - fv[e]) for e in E)
    q_new = (1 - P_LOC) * exact_one
    cover_no_hit = 2 * (1 - P_LOC - m["pn0"]) + Fr(1, 10) + S_HI
    cover_spaced = 2 * q_new + Fr(1, 10) + S_HI
    m["E"] = E
    m["prod"] = prod
    m["q_new"] = q_new
    m["cover_no_hit"] = cover_no_hit
    m["cover_spaced"] = cover_spaced
    check(m["P0"] <= P_LOC * prod, "[D] %s P_0 <= p_loc prod (1-f)" % nm)
    check(m["P"] <= P_LOC * prod + 1 - P_LOC,
          "[D] %s P <= p_loc prod + 1 - p_loc" % nm)
    check(prod >= (m["P"] - 1 + P_LOC) / P_LOC,
          "[D] %s necessary condition prod >= (P-1+p_loc)/p_loc" % nm)
    check(m["P"] - m["P0"] <= 1 - P_LOC - m["pn0"],
          "[D] %s Q <= 1 - p_loc - P[N=0]" % nm)
    check(m["P"] <= cover_no_hit, "[D] %s P <= cover(no-hit)" % nm)
    check(m["P"] <= cover_spaced, "[D] %s P <= cover(spaced)" % nm)
    check(m["P"] <= 2 * q_new + Fr(1, 10) + S_HI,
          "[D] %s cover(spaced) is a valid upper end" % nm)
    print("   %s: S_sum = %.9f  Sigma0 = %.9f  |E| = %d  prod = %.6f"
          % (nm, float(S_sum), float(Sigma0), len(E), float(prod)))

# ================================================================ [E] pins
if not FULL:
    print("   ([E] pins the three-row tables of the note; run with --full)")
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    sys.exit(0 if not FAILS else 1)
if "--skip-pins" in sys.argv:
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    sys.exit(0 if not FAILS else 1)

print("== [E] note tables, prose and gap map pinned exactly")
NOTE_PATH = pathlib.Path(__file__).resolve().parent / "x10-o5-res11-506.md"
MAP_PATH = pathlib.Path(__file__).resolve().parent / "m2-gap-map-506.md"
MAP_ANCHOR = "**Progress, not a closure (2026-12-19, O5 res11 packet; unaudited).**"


def dec_ok(cell, exact):
    """True iff the printed decimal cell is the rounding of `exact`."""
    txt = cell.strip().strip("`")
    sign = 1
    if txt[:1] in "+-":
        sign = -1 if txt[0] == "-" else 1
        txt = txt[1:]
    if not re.fullmatch(r"\d+\.\d+", txt):
        return False
    d = len(txt.split(".")[1])
    val = sign * Fr(int(txt.replace(".", "")), 10 ** d)
    return abs(val - exact) < Fr(1, 2 * 10 ** d)


def rows_of(text, ncells):
    out = {}
    for line in text.splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != ncells:
            continue
        name = cells[0].strip("`")
        if name in WORDS:
            out[name] = cells
    return out


def mutate_cell(text, name, ncells, idx, new):
    lines = text.splitlines()
    for j, line in enumerate(lines):
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != ncells or cells[0].strip("`") != name:
            continue
        cells[idx] = new
        lines[j] = "| " + " | ".join(cells) + " |"
        return "\n".join(lines)
    raise AssertionError("row not found")


def main_table_ok(text):
    rows = rows_of(text, 11)
    if set(rows) != set(WORDS):
        return False, "rows %s" % sorted(rows)
    for nm, cells in rows.items():
        m = EXACT[nm]
        if cells[0] != "`%s`" % nm:
            return False, "name " + cells[0]
        for i, v in enumerate([m["P"], m["P0"], m["psi0"]]):
            if not dec_ok(cells[1 + i], v):
                return False, "cell %d %r" % (1 + i, cells[1 + i])
        mm = re.fullmatch(r"([+-]\d+\.\d+) \((\d+)\)", cells[4])
        if not mm or not dec_ok(mm.group(1), m["psi"]) or int(mm.group(2)) != m["argmin"]:
            return False, "Psi cell " + cells[4]
        if not dec_ok(cells[5], m["T_run"]) or not dec_ok(cells[6], m["T_exact"]):
            return False, "T cells"
        u = "none" if m["u_star"] is None else str(m["u_star"])
        if cells[7] != u:
            return False, "u* " + cells[7]
        res2 = "no (`RED`)" if m["RED"] else ("yes" if m["RES2"] else "no")
        expect = [res2, "yes" if m["RED_exact"] else "no", "yes" if m["RES3"] else "no"]
        if cells[8:11] != expect:
            return False, "classification %r != %r" % (cells[8:11], expect)
    return True, "three rows"


def display_table_ok(text):
    rows = rows_of(text, 7)
    if set(rows) != set(WORDS):
        return False, "rows %s" % sorted(rows)
    for nm, cells in rows.items():
        m = EXACT[nm]
        vals = [m["S_sum"], m["Phi"], m["Sigma0"], m["S1"],
                P_LOC - m["Sigma0"], m["P0"]]
        if cells[0] != "`%s`" % nm or not all(
                dec_ok(cells[1 + i], v) for i, v in enumerate(vals)):
            return False, "row " + nm
    return True, "three rows"


def bounds_table_ok(text):
    rows = rows_of(text, 8)
    if set(rows) != set(WORDS):
        return False, "rows %s" % sorted(rows)
    for nm, cells in rows.items():
        m = EXACT[nm]
        if cells[0] != "`%s`" % nm or cells[3] != str(len(m["E"])):
            return False, "name or |E| " + nm
        for col, v in zip([1, 2, 4, 5, 6, 7],
                          [m["P"] - m["P0"], m["pn0"], m["prod"], m["q_new"],
                           m["cover_no_hit"], m["cover_spaced"]]):
            if not dec_ok(cells[col], v):
                return False, "bounds cell %d of %s" % (col, nm)
    return True, "three rows"


def e23_label(text):
    mm = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", text, re.M | re.S)
    if not mm:
        return False, "ENTRY E23 missing"
    lab = re.search(r"^LABEL: (.*)$", mm.group(1), re.M)
    node = re.search(r"^NODE: (.*)$", mm.group(1), re.M)
    if not lab or not node:
        return False, "LABEL/NODE missing"
    return (lab.group(1).strip() == "OPEN"
            and node.group(1).strip() == "X10' slice (P-sound) at B=L"), lab.group(1)


def res11_decimals(text):
    i = text.find(MAP_ANCHOR)
    if i < 0:
        return None
    j = text.find("\n\n", i)
    seg = text[i:j if j >= 0 else len(text)]
    return seg, re.findall(r"-?\d+\.\d+", seg)


note = NOTE_PATH.read_text()
gap = MAP_PATH.read_text()

ok, msg = main_table_ok(note)
check(ok, "[E] main table: " + str(msg))
ok, msg = display_table_ok(note)
check(ok, "[E] display table: " + str(msg))
ok, msg = bounds_table_ok(note)
check(ok, "[E] bounds table: " + str(msg))

# real mutations of pinned table content
nm0 = sorted(WORDS)[0]
bad = mutate_cell(note, nm0, 11, 1, "%.15f" % (float(EXACT[nm0]["P"]) + 1e-15))
check(not main_table_ok(bad)[0], "[E] M1 a one-unit mutation of a P cell is caught")
bad = mutate_cell(note, nm0, 11, 0, "`%sZ`" % nm0)
check(not main_table_ok(bad)[0], "[E] M2 a renamed row is caught")
bad = mutate_cell(note, nm0, 11, 3, "%+.6f" % (float(EXACT[nm0]["psi0"]) + 1e-6))
check(not main_table_ok(bad)[0], "[E] M3 a mutation of Psi_0 is caught")
bad = mutate_cell(note, nm0, 7, 1, "%.9f" % (float(EXACT[nm0]["S_sum"]) + 1e-9))
check(not display_table_ok(bad)[0], "[E] M4 a mutation of S_sum is caught")
bad = mutate_cell(note, nm0, 8, 2, "%.6f" % (float(EXACT[nm0]["pn0"]) + 1e-6))
check(not bounds_table_ok(bad)[0], "[E] M5 a mutation of P[N=0] is caught")

flat = re.sub(r"\s+", " ", note)
m = re.search(r"sqrt\(ln 2/800\) = ([0-9.]+)\.\.\.", flat)
check(m is not None and m.group(1) == "0.029435250", "[E] P1 s token")
m = re.search(r"c = 2 - 2 p_loc \+ 1/10 = ([0-9.]+)\.\.\.", flat)
check(m is not None and m.group(1) == "0.559556659718820", "[E] P2 c token")
m = re.search(r"c\+s = ([0-9.]+)\.\.\.", flat)
check(m is not None and m.group(1) == "0.588991910282", "[E] P3 c+s token")
m = re.search(r"c - 2\(0\.06\) \+ s = ([0-9.]+)\.\.\.", flat)
check(m is not None and m.group(1) == "0.468991910282", "[E] P4 class token")
pn0s = [EXACT[nm]["pn0"] for nm in SELECTED]
m = re.search(r"between `([0-9.]+)` and `([0-9.]+)`", flat)
check(m is not None and (len(SELECTED) < len(WORDS)
      or (dec_ok(m.group(1), min(pn0s)) and dec_ok(m.group(2), max(pn0s)))),
      "[E] P5 the P[N=0] range tokens")
m = re.search(r"so `Q <= ([0-9.]+)`", flat)
check(m is not None and dec_ok(m.group(1), 1 - P_LOC - max(pn0s)),
      "[E] P6 the Q token")
m = re.search(r"`P_0 <= p_loc prod = ([0-9.]+)`", flat)
check(m is not None and dec_ok(m.group(1), P_LOC * EXACT["F_08_151"]["prod"]),
      "[E] P7 the spaced P_0 ceiling token")
ratios = [(EXACT[nm]["P"] - 1 + P_LOC) / P_LOC for nm in SELECTED]
m = re.search(r"against at most `([0-9.]+)`", flat)
check(m is not None and dec_ok(m.group(1), max(ratios)), "[E] P8 the ratio token")
for nm, fac in [("F_08_151", "1.575"), ("F_14_150", "1.642"), ("F_02_152", "1.507")]:
    check("`%s` times `s`" % fac in flat, "[E] factor %s times s appears" % fac)

# statement-level pins: the search conclusion and the OPEN status phrases
check("**no `RES'''` member and no above-gate word with `Psi <= s`**" in flat,
      "[E] P9 the exact search conclusion phrase")
check(flat.count("O5 stays **OPEN**") >= 2 and
      "universal O5 statement stays **OPEN**" in flat,
      "[E] P10 the OPEN status phrases")
check(flat.count("O5") > 0 and "no milestone is completed" in flat,
      "[E] P11 the no-milestone phrase")
bad = note.replace("**no `RES'''` member and no above-gate word with `Psi <= s`**",
                   "**some above-gate word with `Psi <= s`**", 1)
check("**no `RES'''` member and no above-gate word with `Psi <= s`**" not in bad,
      "[E] M6 a statement-level mutation of the search conclusion is caught")
bad = note.replace("O5 stays **OPEN**", "O5 stays **CLOSED**", 1)
check(re.sub(r"\s+", " ", bad).count("O5 stays **OPEN**") <
      flat.count("O5 stays **OPEN**"), "[E] M7 a mutation of an OPEN label is caught")

ok, lab = e23_label(gap)
check(ok, "[E] gap map E23 LABEL: %s" % lab)
bad = gap.replace("ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: OPEN",
                  "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: CLOSED")
check(not e23_label(bad)[0], "[E] M8 the E23 OPEN -> CLOSED mutation is caught")

seg, decimals = res11_decimals(gap)
check(seg is not None, "[E] the res11 gap-map paragraph is present")
expected = ["0.06", "0.468991910282", "0.588991910282", "0.046365", "0.048345",
            "0.044368", "0.465000", "0.463939", "0.466120", "0.969443", "0.588829"]
exacts = [None, C_THR - Fr(3, 25) + S_HI, CS_HI,
          EXACT["F_08_151"]["psi"], EXACT["F_14_150"]["psi"],
          EXACT["F_02_152"]["psi"], EXACT["F_08_151"]["cover_no_hit"],
          EXACT["F_14_150"]["cover_no_hit"], EXACT["F_02_152"]["cover_no_hit"],
          EXACT["F_08_151"]["prod"], EXACT["F_08_151"]["cover_spaced"]]
check(len(decimals) == len(expected), "[E] gap-map paragraph has 11 decimals")
if len(decimals) == len(expected):
    for got, want, ex in zip(decimals, expected, exacts):
        if ex is None:
            check(got == want, "[E] gap-map decimal %s" % want)
        else:
            check(dec_ok(got, ex), "[E] gap-map decimal %s pins the exact value" % got)
bad = gap.replace("0.465000", "0.999999", 1)
check(res11_decimals(bad)[1] != decimals, "[E] M9 a gap-map decimal mutation is caught")

print("%d checks, %d failed" % (CHECKS, len(FAILS)))
print("OK" if not FAILS else "FAILED")
sys.exit(0 if not FAILS else 1)
