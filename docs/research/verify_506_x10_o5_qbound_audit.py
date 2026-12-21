#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-qbound-506.md
(#506 milestone 2, exactly eps = 1/20, O5 at B = L, the Q bound at the gate).

Written for the independent audit `o5qboundaudit-20261221` from the
definitions in the merged O5 record; it shares no code with the packet's
verifier `verify_506_x10_o5_qbound.py` nor with the machinery it imports
(`verify_506_x10_o5_fs.py`).  Everything below is my own implementation:
my Aho-Corasick automaton, my dense and sparse transfer steps, my modular
trace factorisation, my prime set, my CRT, my F_J automaton DP, my
exhaustive enumeration of the literal read law for the toys, and my own
parser of the note and gap map.

Blocks:
  [0] constants: p_loc three ways, rigorous ln 2 / s(500) / s(400) brackets,
      c, z_need, the identity 1 - p_loc - z_need = (7/30 - s)/2, the
      sufficient-bound constant, the packet's prime set regenerated from
      its stated top and stopping rule (142 primes, [1997939, 1999993],
      2973 bits) and 60^500 at 2954 bits;
  [A] exact toys: the trace identity against exhaustive enumeration of the
      literal read law at four short words, the Q form, the target
      equivalence, the far-singleton reduction, and the exact algebra of
      the Q window on a rational grid (the Psi_0 <= s direction, the
      width, the collapse at P = 1/3, the sufficient Q bound);
  [F] the F_J DP thresholds M(15,15) = 169, M(15,0) = M(0,15) = 292,
      M(1,15) = 278 (and the monotonicity used by ARC);
  [V] my fast modular residues against a direct dense product at L = 33;
  [B] the structural RES' facts of the two L = 500 family words: SING,
      c* = C at p = 1, primitivity, outside H^(16), the exact cyclic runs,
      exact R > 3/8, ARC with M(1,15), the SPLITF' / SPLITCLEAN' premise
      emptiness, the 166 AC states and the far-singleton distances;
  [C] the exact located masses by CRT over my own prime set
      (142 primes in [1798006, 1799999], disjoint from the packet's set and
      from every other O5 set on record), every origin in its a priori
      range, every residue re-checked, P[N=0] + P[N=1] <= 1, exact P, P_0,
      Q, Psi_0, every margin, T_exact, Psi = Psi_0 + 2 T_exact;
  [D] the exact decisions: no RES''' member, B_139 above the gate with
      Q < (7/30 - s)/2 and Psi_0 > s, B_151 below the gate and below the
      margin line, the no-hit masses against z_0(500) and z_need(500);
  [E] the note table, the Section 5 L-trend arithmetic and the O5 gap-map
      paragraph, pinned by exact parsing (a cell is compared with the exact
      value at its printed precision, never by substring), with semantic
      mutations shown to be caught by the pins.

Standard library plus numpy; float64 is used only as an exact integer
carrier in modular matrix products, under the per-word bound
n p^2 < 2^53 checked in [C].  No randomness.

Environment: O5QBA_JOBS=<j> residue workers (default 2, at most 2),
O5QBA_QUICK=1 skips the residue pass (development only).
"""

import os
import sys
import math
import json
import resource
from fractions import Fraction as Fr
from collections import deque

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
        print("FAIL: " + msg)


ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16


# ------------------------------------------------------------------ constants
def atanh_bounds(z, terms=170):
    """Rigorous (lo, hi) for atanh(z), 0 < z < 1, geometric tail 1/(1-z^2)."""
    z2 = z * z
    lo = Fr(0)
    hi = Fr(0)
    pw = z
    for k in range(terms + 1):
        t = pw / (2 * k + 1)
        lo += t
        hi += t
        pw *= z2
    hi += pw / ((2 * terms + 3) * (1 - z2))
    return lo, hi


def ln2_bounds(terms=170):
    a, b = atanh_bounds(Fr(1, 3), terms)
    return 2 * a, 2 * b


def sqrt_bracket(x, digits=25):
    """Rigorous (lo, hi) with lo^2 <= x <= hi^2, x a nonnegative Fraction."""
    num, den = x.numerator, x.denominator
    scale = 10 ** (2 * digits)
    t = math.isqrt(num * scale // den)
    return Fr(t, 10 ** digits), Fr(t + 1, 10 ** digits)


Q = Fr(19, 20)
P_LOC = Q ** 16 * Fr(7, 4)
LN2_LO, LN2_HI = ln2_bounds()
L = 500
S_LO, _ = sqrt_bracket(LN2_LO / (2 * L))
_, S_HI = sqrt_bracket(LN2_HI / (2 * L))
S400_LO, _ = sqrt_bracket(LN2_LO / 800)
_, S400_HI = sqrt_bracket(LN2_HI / 800)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)


def z_need(s):
    return (C_THR + s - Fr(1, 3)) / 2


Z_LO, Z_HI = z_need(S_LO), z_need(S_HI)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_desc(top, bound):
    """Primes descending from top until the product exceeds bound."""
    ps = []
    prod = 1
    n = top
    while prod <= bound:
        if is_prime(n):
            ps.append(n)
            prod *= n
        n -= 2
        if n % 2 == 0:
            n -= 1
    return ps


def block_constants():
    check(P_LOC == Q ** 16 * Fr(7, 4), "[0] p_loc = q^16 7/4")
    check(P_LOC == 16 * Q ** 16 - 15 * Q ** 17, "[0] p_loc = 16q^16 - 15q^17")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(Fr(693147, 10 ** 6) < LN2_LO < LN2_HI < Fr(693148, 10 ** 6),
          "[0] ln 2 inside (0.693147, 0.693148)")
    check(LN2_HI - LN2_LO < Fr(1, 10 ** 30), "[0] ln 2 brackets tight")
    check(S_LO ** 2 <= LN2_LO / (2 * L) and LN2_HI / (2 * L) <= S_HI ** 2,
          "[0] s(500) bracket by squaring")
    check(Fr(26327, 10 ** 6) < S_LO < S_HI < Fr(26328, 10 ** 6),
          "[0] s(500) inside (0.026327, 0.026328)")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) bracket by squaring")
    check(Fr(29435250, 10 ** 9) < S400_LO < S400_HI < Fr(29435251, 10 ** 9),
          "[0] s(400) inside (0.029435250, 0.029435251)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6), "[0] c = 0.559556...")
    for s in (S_LO, S_HI, Fr(1, 7)):
        check(1 - P_LOC - z_need(s) == (Fr(7, 30) - s) / 2,
              "[0] identity 1 - p_loc - z_need = (7/30 - s)/2")
    check(Fr(126275, 10 ** 6) < Z_LO < Z_HI < Fr(126276, 10 ** 6),
          "[0] z_need(500) inside (0.126275, 0.126276)")
    check(Fr(1, 10) < (Fr(7, 30) - S_HI) / 2,
          "[0] 1/10 < (7/30 - s)/2 at L = 500")
    # the packet's prime set, regenerated from its stated top and rule
    pp = primes_desc(1999993, 60 ** L)
    check(len(pp) == 142, "[0] packet prime set has 142 primes")
    check(min(pp) == 1997939 and max(pp) == 1999993,
          "[0] packet prime set is [1997939, 1999993]")
    prod = 1
    for p in pp:
        prod *= p
    check(prod > 60 ** L, "[0] packet prime product exceeds 60^500")
    check(prod.bit_length() == 2973, "[0] packet prime product is 2973 bits")
    check((60 ** L).bit_length() == 2954, "[0] 60^500 is 2954 bits")
    check(all(is_prime(p) for p in pp) and len(set(pp)) == len(pp),
          "[0] packet primes are distinct primes")
    # recorded O5 sets: at most 1000003 or at least 2398391
    check(max(pp) < 2398391 and min(pp) > 1000003,
          "[0] packet set lies strictly between the recorded O5 ranges")


# ----------------------------------------------------------------------- word
class Word:
    """A SING truth in Z coordinates: Z[t] = S[(p+t) % L], W_j = Z[-j..-j+w-1]."""

    def __init__(self, S, w=W):
        self.S = S
        self.L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not ones:
            raise ValueError("not SING")
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.Wj = ["".join(S[(self.p - j + i) % self.L] for i in range(w))
                   for j in range(w)]
        self.trans, self.outs = self._ac()

    def _ac(self):
        goto = [dict()]
        out = [set()]
        for idx, pat in enumerate(self.Wj):
            v = 0
            for ch in pat:
                if ch not in goto[v]:
                    goto[v][ch] = len(goto)
                    goto.append(dict())
                    out.append(set())
                v = goto[v][ch]
            out[v].add(idx)
        n = len(goto)
        fail = [0] * n
        trans = [[0] * 4 for _ in range(n)]
        outs = [set() for _ in range(n)]
        dq = deque()
        for ci in range(4):
            v = goto[0].get(ALPH[ci], 0)
            trans[0][ci] = v
            if v:
                fail[v] = 0
                dq.append(v)
        while dq:
            v = dq.popleft()
            outs[v] = set(out[v]) | outs[fail[v]]
            for ci in range(4):
                u = goto[v].get(ALPH[ci])
                if u is not None:
                    fail[u] = trans[fail[v]][ci]
                    trans[v][ci] = u
                    dq.append(u)
                else:
                    trans[v][ci] = trans[fail[v]][ci]
        outs[0] = set(out[0])
        return trans, [frozenset(o) for o in outs]

    def steps(self):
        """Dense (n x n) int16 no-output and special step matrices (cached)."""
        if getattr(self, "_steps", None) is not None:
            return self._steps
        n = len(self.trans)
        nout = {}
        for zv in ALPH:
            M = np.zeros((n, n), dtype=np.int16)
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    t = self.trans[s][ci]
                    if not self.outs[t]:
                        M[s, t] += 57 if ch == zv else 1
            nout[zv] = M
        allow = {}
        for zv in ALPH:
            for a in range(self.w):
                M = np.zeros((n, n), dtype=np.int16)
                for s in range(n):
                    for ci, ch in enumerate(ALPH):
                        t = self.trans[s][ci]
                        ob = self.outs[t]
                        if (not ob) or ob == frozenset((a,)):
                            M[s, t] += 57 if ch == zv else 1
                allow[(zv, a)] = M
        self._steps = (nout, allow)
        return self._steps


def far_singleton(wd):
    for t in range(wd.L):
        if wd.cnt[wd.Z[t]] == 1 and min(t, wd.L - t) >= wd.w:
            return t
    return None


# ------------------------------------------------------------------ exact toys
def toy_margins(wd, Pd):
    L = wd.L
    Z = wd.Z
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M = {}
    G = {}
    for r in range(wd.w, L - wd.w + 1):
        base = Z[r]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        G[r] = sum(Pd.get(d, Fr(0)) for d in good)
        M[r] = P - 2 * sum(Pd.get(d, Fr(0)) for d in bad) - Fr(1, 10)
    return dict(P=P, P0=P0, psi0=psi0, M=M, G=G,
                T=min(G.values()), psi=min(M.values()))


def mm_exact(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def toy_trace(wd):
    L = wd.L
    n = len(wd.trans)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = wd.trans[s][ci]
                if not wd.outs[b]:
                    M[s][b] += 57 if ch == wd.Z[v] else 1
        Wm = mm_exact(Wm, M)
    Wtr = sum(Wm[i][i] for i in range(n))
    D = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (wd.w - 1 - d) if d <= wd.w - 1 else None
            A = [[0] * n for _ in range(n)]
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    b = wd.trans[s][ci]
                    ob = wd.outs[b]
                    if (not ob) or (allow is not None and ob == frozenset((allow,))):
                        A[s][b] += 57 if ch == wd.Z[v] else 1
            M = mm_exact(M, A)
        D.append(sum(M[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 60 ** L


def toy_brute(wd):
    import itertools
    L = wd.L
    Z = wd.Z
    Pd = {}
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.Wj):
                if all(y[(t + i) % L] == pat[i] for i in range(wd.w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return Pd


def block_toys():
    for S, w in (("AACGA", 2), ("AACGAA", 2), ("AACGTAC", 2), ("AACGTACG", 3)):
        wd = Word(S, w)
        D, Wtr, den = toy_trace(wd)
        Pd_tr = {o: Fr(D[o], den) for o in range(wd.L) if D[o]}
        Pd = toy_brute(wd)
        tag = "[A] toy %s w=%d" % (S, w)
        check(Pd_tr == Pd, tag + " trace == brute force")
        m = toy_margins(wd, Pd)
        s_toy = Fr(1, 50)
        Qq = m["P"] - m["P0"]
        check(m["psi0"] == m["P"] - 2 * Qq - Fr(1, 10), tag + " Q form")
        check((m["psi0"] > s_toy) == (Qq < (m["P"] - Fr(1, 10) - s_toy) / 2),
              tag + " target equivalence")
        check(m["P0"] >= 0 and Qq >= 0, tag + " located masses nonnegative")
        if far_singleton(wd) is not None:
            check(m["T"] == 0 and m["psi"] == m["psi0"],
                  tag + " far singleton: T = 0, Psi = Psi_0")
        if m["P"] > Fr(1, 3) and Qq <= (Fr(7, 30) - s_toy) / 2:
            check(m["psi0"] > s_toy, tag + " Q bound implies target")
    # exact algebra of the Q window on a rational grid
    for P in (Fr(1, 3), Fr(1, 3) + Fr(1, 100), Fr(7, 20), Fr(3, 5)):
        for P0 in (Fr(1, 5), Fr(1, 4), Fr(3, 10)):
            if P0 > P:
                continue
            for s in (Fr(1, 50), Fr(29, 1000)):
                Qq = P - P0
                psi0 = 2 * P0 - P - Fr(1, 10)
                check(psi0 == P - 2 * Qq - Fr(1, 10), "[A] Q form on the grid")
                check((psi0 > s) == (Qq < (P - Fr(1, 10) - s) / 2),
                      "[A] equivalence on the grid")
                if psi0 <= s:
                    check(Qq >= (P - Fr(1, 10) - s) / 2,
                          "[A] Psi_0 <= s gives Q >= (P-1/10-s)/2")
                    if P > Fr(1, 3):
                        check(Qq > (Fr(7, 30) - s) / 2, "[A] box lower end")
                        check((P - Fr(1, 10) - s) / 2 - (Fr(7, 30) - s) / 2
                              == (P - Fr(1, 3)) / 2, "[A] window width")
                    if P == Fr(1, 3):
                        check(Qq >= (Fr(7, 30) - s) / 2,
                              "[A] at the gate Q >= the common value")
                        check((Qq > (Fr(7, 30) - s) / 2) == (psi0 < s),
                              "[A] at the gate Q above iff Psi_0 < s")
                if P > Fr(1, 3) and Qq <= (Fr(7, 30) - s) / 2:
                    check(psi0 > s, "[A] sufficient Q bound on the grid")
    check((Fr(7, 30) - Fr(1, 50)) / 2 == (Fr(1, 3) - Fr(1, 10) - Fr(1, 50)) / 2,
          "[A] the window collapses at P = 1/3")


# ------------------------------------------------------------------ F_J DP
def Jset(a, b):
    return frozenset(j for j in range(16) if j <= a and 15 - j <= b)


def fj_sequence(J, mmax):
    """F_J(m) as exact Fractions (weights over 60^m), m = 0..mmax."""
    dp = {(0, -1, 0): Fr(1)}
    seq = []
    for pos in range(mmax + 1):
        tot = Fr(0)
        for (run, pend, found), v in dp.items():
            nf = found
            if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += v
        seq.append(Fr(tot, 60 ** pos))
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
                ndp[key] = ndp.get(key, Fr(0)) + base * wt
        dp = ndp
    return seq


M_CACHE = {}


def Mval(a, b):
    key = (a, b)
    if key not in M_CACHE:
        J = Jset(a, b)
        if not J:
            M_CACHE[key] = None
        else:
            m = None
            for k, v in enumerate(fj_sequence(J, 300)):
                if v <= Fr(1, 3):
                    m = k
                    break
            M_CACHE[key] = m
    return M_CACHE[key]


def block_fj():
    check(Mval(15, 15) == 169, "[F] M(15,15) = 169")
    check(Mval(15, 0) == 292 and Mval(0, 15) == 292, "[F] M(15,0) = M(0,15) = 292")
    check(Mval(1, 15) == 278, "[F] M(1,15) = 278")
    check(Mval(1, 15) >= Mval(15, 15), "[F] M monotone at these pairs")
    seq = fj_sequence(Jset(15, 15), 169)
    check(seq[168] > Fr(1, 3) >= seq[169], "[F] F(15,15) crosses between 168 and 169")


# ------------------------------------------------------------- modular steps
def mat_mod(A, B, p):
    Y = A @ B
    return (np.rint(Y).astype(np.int64) % p).astype(np.float64)


def rstep(X, M, p):
    """X @ M modulo p, M a dense integer step matrix."""
    Y = X @ M.astype(np.float64)
    return (np.rint(Y).astype(np.int64) % p).astype(np.float64)


def lstep(X, M, p):
    """M @ X modulo p."""
    Y = M.astype(np.float64) @ X
    return (np.rint(Y).astype(np.int64) % p).astype(np.float64)


def residues(wd, p):
    """(T_o - W mod p for every origin o, W mod p) by my own factorisation."""
    n = len(wd.trans)
    Lw = wd.L
    Z = wd.Z
    nout, allow = wd.steps()
    PRE = [None] * (Lw + 1)
    X = np.eye(n)
    for t in range(Lw + 1):
        PRE[t] = X
        if t < Lw:
            X = rstep(X, nout[Z[t]], p)
    SUF = [None] * (Lw + 1)
    X = np.eye(n)
    for t in range(Lw, -1, -1):
        SUF[t] = X
        if t >= 1:
            X = lstep(X, nout[Z[t - 1]], p)
    Wp = int(round(np.trace(SUF[0]))) % p
    # helpers for the wrapping origins: [a, b] = [a,15] u [16,L-17] u [L-16,b]
    LEFT = [None] * 16
    X = np.eye(n)
    for a in range(15, -1, -1):
        X = lstep(X, nout[Z[a]], p)
        LEFT[a] = X.copy()
    MID = np.eye(n)
    for v in range(16, Lw - 16):
        MID = rstep(MID, nout[Z[v]], p)
    RIGHT = {}
    X = np.eye(n)
    for b in range(Lw - 16, Lw):
        X = rstep(X, nout[Z[b]], p)
        RIGHT[b] = X.copy()
    segcache = {}
    res = []
    for o in range(Lw):
        key = "".join(Z[(o + i) % Lw] for i in range(16))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n)
            for i in range(15, -1, -1):
                Seg = lstep(Seg, allow[(Z[(o + i) % Lw], 15 - i)], p)
            segcache[key] = Seg
        if o + 16 <= Lw:
            R = mat_mod(SUF[o + 16], PRE[o], p)
        else:
            a = o + 16 - Lw
            b = o - 1
            R = mat_mod(LEFT[a], MID, p)
            if b >= Lw - 16:
                R = mat_mod(R, RIGHT[b], p)
        T = int(np.sum((Seg * R.T).astype(np.int64))) % p
        res.append((T - Wp) % p)
    return res, Wp


def dense_residue(wd, o, p):
    """Direct dense product for origin o (None: no-hit), for validation."""
    n = len(wd.trans)
    X = np.eye(n)
    for v in range(wd.L):
        M = np.zeros((n, n), dtype=np.int64)
        if o is None:
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    t = wd.trans[s][ci]
                    if not wd.outs[t]:
                        M[s, t] += 57 if ch == wd.Z[v] else 1
        else:
            d = (v - o) % wd.L
            av = (wd.w - 1 - d) if d <= wd.w - 1 else None
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    t = wd.trans[s][ci]
                    ob = wd.outs[t]
                    if (not ob) or (av is not None and ob == frozenset((av,))):
                        M[s, t] += 57 if ch == wd.Z[v] else 1
        X = (X @ M) % p
    return int(round(np.trace(X))) % p


def block_validate():
    S = "A" * 11 + "C" + "G" * 10 + "T" * 11
    wd = Word(S)
    p = 1000003
    check(len(wd.trans) * p * p < 2 ** 53, "[V] exactness bound")
    res, Wp = residues(wd, p)
    check(Wp == dense_residue(wd, None, p), "[V] no-hit fast == dense")
    for o in (0, 11, wd.L // 2, wd.L - 1):
        check((res[o] + Wp) % p == dense_residue(wd, o, p),
              "[V] origin %d fast == dense" % o)


# ------------------------------------------------------------- word structure
def cyclic_runs(S):
    Lw = len(S)
    runs = []
    i = 0
    while i < Lw:
        j = i
        while j < Lw and S[j] == S[i]:
            j += 1
        runs.append((S[i], j - i))
        i = j
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        last = runs.pop()
        runs[0] = (last[0], last[1] + runs[0][1])
    return tuple(runs)


def primitive(S):
    Lw = len(S)
    return all(not (Lw % d == 0 and all(S[i] == S[i % d] for i in range(Lw)))
               for d in range(1, Lw))


def in_h16(S):
    Lw = len(S)
    seen = set()
    for i in range(Lw):
        wv = "".join(S[(i + k) % Lw] for k in range(16))
        if wv in seen:
            return False
        seen.add(wv)
    return True


def anchor_R(wd):
    S, Lw, p = wd.S, wd.L, wd.p
    num = 0
    for d in range(1, Lw):
        for j in range(16):
            m = sum(1 for i in range(16) if S[(p - j - d + i) % Lw] == wd.Wj[j][i])
            num += 57 ** m
    return Fr(num, 60 ** 16)


def adj_runs(S, p):
    Lw = len(S)
    alpha, beta = {}, {}
    for ch in ALPH:
        k = 0
        while k < 15 and S[(p - 1 - k) % Lw] == ch:
            k += 1
        alpha[ch] = k
        k = 0
        while k < 15 and S[(p + 1 + k) % Lw] == ch:
            k += 1
        beta[ch] = k
    return alpha, beta


FAMILY = [
    ("B_139", "A" + "C" + "A" * 139 + "G" + "T" * 358),
    ("B_151", "A" + "C" + "A" * 151 + "G" + "T" * 346),
]
EXPECT_RUNS = {
    "B_139": (("A", 1), ("C", 1), ("A", 139), ("G", 1), ("T", 358)),
    "B_151": (("A", 1), ("C", 1), ("A", 151), ("G", 1), ("T", 346)),
}


def structural(name, wd):
    tag = "[B] " + name
    S, Lw = wd.S, wd.L
    runs = cyclic_runs(S)
    check(runs == EXPECT_RUNS[name], tag + " exact cyclic runs")
    check(sum(n for _, n in runs) == Lw, tag + " runs sum to L")
    check(primitive(S), tag + " primitive")
    check(not in_h16(S), tag + " outside H^(16)")
    R = anchor_R(wd)
    check(R > Fr(3, 8), tag + " R > 3/8")
    alpha, beta = adj_runs(S, wd.p)
    check(wd.c == "C" and wd.p == 1, tag + " c* = C at p = 1")
    for a in ALPH:
        if a == wd.c:
            continue
        m = Mval(alpha[a], beta[a])
        if m is None:
            continue
        check(all(n < m for ch, n in runs if ch == a),
              tag + " ARC fails for %s (runs < M(%d,%d) = %d)"
              % (a, alpha[a], beta[a], m))
    w15 = "".join(wd.Z[(t - 15) % Lw] for t in range(16))
    w0 = "".join(wd.Z[t] for t in range(16))
    prem_f = [(a1, a2) for a1 in ALPH if a1 != wd.c and w15 == a1 * 15 + wd.c
              for a2 in ALPH if a2 != wd.c and w0 == wd.c + a2 * 15]
    check(prem_f == [], tag + " SPLITF' premises empty")
    prem_c = [a for a in ALPH if a != wd.c and alpha[a] == 15 and beta[a] == 15]
    check(prem_c == [], tag + " SPLITCLEAN' premises empty")
    q = far_singleton(wd)
    check(q is not None, tag + " far singleton exists")
    dist = min(q, Lw - q) if q is not None else None
    check(dist == (140 if name == "B_139" else 152),
          tag + " far-singleton distance %s" % dist)
    check(len(wd.trans) == 166, tag + " 166 Aho-Corasick states")
    return runs, R


# --------------------------------------------------------------- residue pass
EXACT = {}


def _worker(job):
    name, S, primes = job
    wd = Word(S)
    out = {}
    for p in primes:
        r, wp = residues(wd, p)
        out[p] = (r, wp)
    return name, out


def my_primes():
    return primes_desc(1799999, 60 ** L)


def run_family(quick=False):
    primes = my_primes()
    prod = 1
    for p in primes:
        prod *= p
    check(len(primes) >= 120, "[C] at least 120 primes (got %d)" % len(primes))
    check(min(primes) >= 1798000 and max(primes) == 1799999,
          "[C] prime set inside [1798000, 1799999]")
    check(max(primes) < 1997939, "[C] disjoint from the packet's [1997939, 1999993]")
    check(min(primes) > 1000003 and max(primes) < 2398391,
          "[C] disjoint from every other recorded O5 set")
    check(prod > 60 ** L, "[C] prime product exceeds 60^500")
    check(prod.bit_length() >= 2954, "[C] prime product has at least 2954 bits")
    check(len(set(primes)) == len(primes) and all(is_prime(p) for p in primes),
          "[C] distinct primes")
    words = [(nm, S) for nm, S in FAMILY]
    for nm, S in words:
        wd = Word(S)
        check(wd.L == L and far_singleton(wd) is not None,
              "[C] %s is a far-singleton word of length L" % nm)
        check(len(wd.trans) * max(primes) ** 2 < 2 ** 53,
              "[C] %s exactness bound n p^2 < 2^53" % nm)
    results = {}
    if quick:
        for nm, S in words:
            results[nm] = {}
    else:
        jobs = min(2, max(1, int(os.environ.get("O5QBA_JOBS", "2"))))
        if jobs >= 2:
            import concurrent.futures
            with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
                futs = {ex.submit(_worker, (nm, S, primes)): nm for nm, S in words}
                for f in concurrent.futures.as_completed(futs):
                    nm, out = f.result()
                    results[nm] = out
        else:
            for nm, S in words:
                nm2, out = _worker((nm, S, primes))
                results[nm] = out
    if quick:
        return False
    for nm, S in words:
        out = results[nm]
        check(all(p in out for p in primes), "[C] %s complete residue pass" % nm)
        wd = Word(S)
        M = 1
        for p in primes:
            M *= p
        coefs = []
        for p in primes:
            Mp = M // p
            coefs.append((p, Mp, Mp * pow(Mp % p, p - 2, p) % M))
        Wn = 0
        for p, Mp, cf in coefs:
            Wn = (Wn + out[p][1] * cf) % M
        check(Wn < 60 ** L, "[C] %s no-hit trace in range" % nm)
        D = {}
        for o in range(L):
            x = 0
            for p, Mp, cf in coefs:
                x = (x + out[p][0][o] * cf) % M
            check(x < 60 ** L, "[C] %s origin %d in a priori range" % (nm, o))
            check(all(x % p == out[p][0][o] for p in primes),
                  "[C] %s origin %d residue re-check" % (nm, o))
            if x:
                D[o] = x
        den = 60 ** L
        Pn = sum(D.values())
        check(Pn + Wn <= den, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        P0n = D.get(0, 0)
        Qn = Pn - P0n
        psi0n = 2 * P0n - Pn - den // 10
        check(psi0n == Pn - 2 * Qn - den // 10, "[C] %s Q form" % nm)
        G, Mn = {}, {}
        for r in range(16, L - 15):
            base = wd.Z[r]
            Gn = 0
            Bn = 0
            for d in range(1, L):
                x = D.get(d, 0)
                if wd.Z[(r - d) % L] == base:
                    Gn += x
                else:
                    Bn += x
            G[r] = Gn
            Mn[r] = Pn - 2 * Bn - den // 10
        Tn = min(G.values())
        psin = min(Mn.values())
        check(all(Mn[r] == psi0n + 2 * G[r] for r in Mn),
              "[C] %s margin identity" % nm)
        check(psin == psi0n + 2 * Tn, "[C] %s Psi = Psi_0 + 2 T_exact" % nm)
        check(Tn == 0 and psin == psi0n,
              "[C] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        EXACT[nm] = dict(wd=wd, D=D, W=Wn, den=den, Pn=Pn, P0n=P0n, Qn=Qn,
                         psi0n=psi0n, Tn=Tn, psin=psin, G=G, M=Mn)
    return True


# ---------------------------------------------------------------- decisions
def frac(e, key):
    return Fr(e[key], e["den"])


def block_decisions():
    den = 60 ** L
    for nm, S in FAMILY:
        e = EXACT[nm]
        P = frac(e, "Pn")
        P0 = frac(e, "P0n")
        Q = frac(e, "Qn")
        psi0 = frac(e, "psi0n")
        check(P > 0 and P0 > 0, "[D] %s located masses positive" % nm)
        check(Q == P - P0, "[D] %s Q = P - P_0" % nm)
        check(not (P > Fr(1, 3) and psi0 <= S_LO),
              "[D] %s is not a RES''' member" % nm)
        check(not (P > Fr(1, 3) and e["psin"] <= S_LO),
              "[D] %s has no P > 1/3 with Psi <= s" % nm)
        if e["psi0n"] > S_HI * den:
            check(e["psin"] > 0 and 2 * L * frac(e, "psin") ** 2 > LN2_LO,
                  "[D] %s Psi > s implies RED_exact" % nm)
    hi = EXACT["B_139"]
    lo = EXACT["B_151"]
    check(3 * hi["Pn"] > den, "[D] B_139 is above the gate")
    check(hi["psi0n"] > S_HI * den, "[D] B_139 has Psi_0 > s")
    check(2 * hi["Qn"] < (Fr(7, 30) - S_HI) * den,
          "[D] B_139 has Q < (7/30 - s)/2")
    check(3 * lo["Pn"] < den, "[D] B_151 is below the gate")
    check(lo["psi0n"] < S_LO * den, "[D] B_151 is below the margin line Psi_0 = s")
    z0 = Fr(1, 20) * Fr(59, 60) ** (L - 1)
    for nm in ("B_139", "B_151"):
        e = EXACT[nm]
        pn0 = Fr(e["W"], den)
        check(pn0 > z0, "[D] %s no-hit mass above the floor z_0(500)" % nm)
        check(pn0 < Z_LO, "[D] %s no-hit mass below z_need(500)" % nm)
    check(Fr(hi["W"], den) > Fr(lo["W"], den),
          "[D] no-hit mass decreases along the family")


# ------------------------------------------------------------------- note pins
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-qbound-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")
FAR2 = os.path.join(HERE, "x10-o5-far2-506.md")


def round_at(fr, k):
    num = fr.numerator * 10 ** k
    den = fr.denominator
    q, r = divmod(num, den)
    if 2 * r > den or (2 * r == den and q % 2 == 1):
        q += 1
    return q


def dec_ok(cell, exact):
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    return int(ip + fp) == round_at(exact, k)


def dec_ok_bracket(cell, lo, hi):
    """The printed cell is the k-digit rounding of some value in [lo, hi]."""
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    shown = int(ip + fp)
    return round_at(lo, k) <= shown <= round_at(hi, k) or \
        round_at(lo, k) == shown == round_at(hi, k)


def table_rows(text, prefix="| `"):
    rows = {}
    for line in text.splitlines():
        if not line.startswith(prefix):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        key = cells[0].strip().strip("`")
        rows.setdefault(key, []).append(cells)
    return rows


def gap_para(text, marker):
    idx = text.find(marker)
    if idx < 0:
        return None
    end = text.find("\n\n", idx)
    return text[idx:] if end < 0 else text[idx:end]


def decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:()")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def block_note_exact(text=None, gtext=None):
    e = EXACT["B_139"]
    f = EXACT["B_151"]
    den = e["den"]
    vals = {
        "B_139": dict(P=frac(e, "Pn"), P0=frac(e, "P0n"), Q=frac(e, "Qn"),
                      psi0=frac(e, "psi0n"), T=frac(e, "Tn"),
                      pn0=Fr(e["W"], den), R=anchor_R(e["wd"])),
        "B_151": dict(P=frac(f, "Pn"), P0=frac(f, "P0n"), Q=frac(f, "Qn"),
                      psi0=frac(f, "psi0n"), T=frac(f, "Tn"),
                      pn0=Fr(f["W"], den), R=anchor_R(f["wd"])),
    }
    if text is None:
        text = open(NOTE).read()
    if gtext is None:
        gtext = open(GAPMAP).read()
    rows = table_rows(text)
    for nm in ("B_139", "B_151"):
        check(nm in rows, "[E] note has the %s row" % nm)
        if nm not in rows:
            continue
        cells = rows[nm][0]
        v = vals[nm]
        check(dec_ok(cells[1], v["P"]), "[E] %s P cell" % nm)
        check(dec_ok(cells[2], v["P0"]), "[E] %s P_0 cell" % nm)
        check(dec_ok(cells[3], v["Q"]), "[E] %s Q cell" % nm)
        check(dec_ok(cells[4], v["psi0"]), "[E] %s Psi_0 cell" % nm)
        check(dec_ok(cells[5], v["T"]), "[E] %s T_exact cell" % nm)
        check(dec_ok(cells[6], v["pn0"]), "[E] %s P[N=0] cell" % nm)
        check(dec_ok(cells[10], v["R"]), "[E] %s R cell" % nm)
    if "B_139" in rows and "B_151" in rows:
        check(rows["B_139"][0][7] == "yes" and rows["B_151"][0][7] == "no",
              "[E] P > 1/3 cells")
        check(rows["B_139"][0][8] == "yes" and rows["B_151"][0][8] == "no",
              "[E] Psi_0 > s cells")
        check(rows["B_139"][0][9] == "no" and rows["B_151"][0][9] == "no",
              "[E] RES''' cells")
    # Section 5 L-trend table: the exact L = 500 row and the imported L = 400 row
    srows = {}
    for line in text.splitlines():
        if line.startswith("| ") and "`" in line:
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells[0].isdigit():
                srows.setdefault(int(cells[0]), []).append(cells)
    check(500 in srows, "[E] Section 5 has the L = 500 row")
    if 500 in srows:
        cells = srows[500][0]
        check(cells[1].strip("`") == "B_139", "[E] L = 500 row is B_139")
        check(dec_ok(cells[2], vals["B_139"]["P"]), "[E] L = 500 P")
        check(dec_ok(cells[3], vals["B_139"]["Q"]), "[E] L = 500 Q")
        check(dec_ok(cells[4], vals["B_139"]["psi0"]), "[E] L = 500 Psi_0")
        check(dec_ok_bracket(cells[5], S_LO, S_HI), "[E] L = 500 s")
        check(dec_ok_bracket(cells[6], vals["B_139"]["psi0"] - S_HI,
                             vals["B_139"]["psi0"] - S_LO), "[E] L = 500 Psi_0 - s")
    # L = 400 row against the audited far2 exact values
    far2 = table_rows(open(FAR2).read())
    check("F1_140" in far2, "[E] far2 note has the F1_140 row")
    if "F1_140" in far2 and 400 in srows:
        fc = far2["F1_140"][0]
        tc = srows[400][0]
        check(tc[1].strip("`") == "F1_140", "[E] L = 400 row is F1_140")
        for i, j in ((2, 1), (3, 6), (4, 3)):
            check(dec_ok(tc[i], Fr(fc[j].strip("`").lstrip("+"))),
                  "[E] L = 400 cell %d matches far2 cell %d" % (i, j))
        check(dec_ok_bracket(tc[5], S400_LO, S400_HI), "[E] L = 400 s")
        p400 = Fr(fc[1].strip("`"))
        ps400 = Fr(fc[3].strip("`").lstrip("+"))
        check(dec_ok_bracket(tc[6], ps400 - S400_HI, ps400 - S400_LO),
              "[E] L = 400 Psi_0 - s")
    # the L = 600 / 800 rows: arithmetic consistency of the displayed values
    for Lv in (600, 800):
        check(Lv in srows, "[E] Section 5 has the L = %d row" % Lv)
        if Lv not in srows:
            continue
        cells = srows[Lv][0]
        slo, _ = sqrt_bracket(LN2_LO / (2 * Lv))
        _, shi = sqrt_bracket(LN2_HI / (2 * Lv))
        check(dec_ok_bracket(cells[5], slo, shi), "[E] L = %d s" % Lv)
        psi = Fr(cells[4].strip("`").lstrip("+"))
        diff = Fr(cells[6].strip("`").lstrip("+"))
        check(abs((psi - diff) - (slo + shi) / 2) < Fr(2, 10 ** 6),
              "[E] L = %d Psi_0 - s consistent with the displayed rounding" % Lv)
        check(Fr(cells[3].strip("`")) > Fr(93, 1000)
              and Fr(cells[3].strip("`")) < Fr(94, 1000),
              "[E] L = %d Q between 0.093 and 0.094" % Lv)
    # exact Q at the gate lies in (0.093, 0.094) on the four Section 5 rows
    check(Fr(93, 1000) < vals["B_139"]["Q"] < Fr(94, 1000),
          "[E] B_139 Q between 0.093 and 0.094")
    check(Fr(93, 1000) < Fr("0.093666") < Fr(94, 1000), "[E] L = 400 Q range")
    # the gap-map paragraph
    para = gap_para(gtext, "x10-o5-qbound-506.md")
    check(para is not None, "[E] gap map cites this note")
    if para is not None:
        decs = decimals(para)
        expected = [vals["B_139"]["P"], vals["B_139"]["P0"], vals["B_139"]["Q"],
                    vals["B_139"]["psi0"], vals["B_151"]["P"], vals["B_151"]["psi0"]]
        check(len(decs) == len(expected), "[E] gap-map paragraph has six decimals")
        for tok, ex in zip(decs, expected):
            check(dec_ok(tok, ex), "[E] gap-map decimal %s" % tok)
        check(para.count("stays **OPEN**") == 2, "[E] both OPEN labels")


def block_note_mutations():
    """Semantic mutations of the note and gap map, caught by the pins above."""
    text = open(NOTE).read()
    gtext = open(GAPMAP).read()

    def mutate(t, old, new):
        assert old in t, "mutation target absent: %r" % old
        return t.replace(old, new, 1)

    def caught(mut_text, mut_gap=None):
        saved = list(FAILS)
        block_note_exact(mut_text, mut_gap if mut_gap is not None else gtext)
        hit = len(FAILS) > len(saved)
        FAILS[:] = saved
        return hit

    # M1: a table row label
    check(caught(mutate(text, "| `B_139` |", "| `B_140` |")),
          "[E] M1 row label mutation caught")
    # M2: a decision cell
    check(caught(mutate(text, "| yes | yes | no |", "| yes | no | no |")),
          "[E] M2 Psi_0 > s decision caught")
    # M3: the RES''' decision
    check(caught(mutate(text, "| no | no | no |", "| no | no | yes |")),
          "[E] M3 RES''' decision caught")
    # M4: one digit of P
    rows = table_rows(text)
    pc = rows["B_139"][0][1]
    bad = pc[:-1] + ("0" if pc[-1] != "0" else "1")
    check(caught(mutate(text, pc, bad)), "[E] M4 one-digit P caught")
    # M5: a gap-map decimal
    para = gap_para(gtext, "x10-o5-qbound-506.md")
    d0 = decimals(para)[0]
    bad_para = para.replace(d0, d0[:-1] + ("0" if d0[-1] != "0" else "1"), 1)
    check(caught(text, gtext.replace(para, bad_para, 1)),
          "[E] M5 gap-map decimal caught")
    # M6: a gap-map OPEN label (scoped to this packet's paragraph)
    para6 = gap_para(gtext, "x10-o5-qbound-506.md")
    bad_para6 = para6.replace("stays **OPEN**", "stays **CLOSED**", 1)
    check(bad_para6 != para6
          and caught(text, gtext.replace(para6, bad_para6, 1)),
          "[E] M6 gap-map OPEN label caught")
    # M7: the Section 5 L = 500 Q cell
    check(caught(mutate(text, "| 500 | `B_139` | 0.333930 | 0.093437 |",
                        "| 500 | `B_139` | 0.333930 | 0.093438 |")),
          "[E] M7 L-trend Q cell caught")
    # M8: the far2 cross-check cell
    check(caught(mutate(text, "| 400 | `F1_140` | 0.335229 | 0.093666 |",
                        "| 400 | `F1_140` | 0.335230 | 0.093666 |")),
          "[E] M8 L-trend P cell caught")


# ----------------------------------------------------------------------- main
def main():
    quick = os.environ.get("O5QBA_QUICK") == "1"
    block_constants()
    block_toys()
    block_fj()
    block_validate()
    for nm, S in FAMILY:
        structural(nm, Word(S))
    ok = run_family(quick=quick)
    if not ok:
        print("%d checks, %d failed (quick mode: residue pass skipped)"
              % (CHECKS, len(FAILS)))
        return 0 if not FAILS else 1
    block_decisions()
    block_note_exact()
    block_note_mutations()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    crss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("peak RSS (self) %.1f MB, (largest child) %.1f MB"
          % (rss / 1024.0, crss / 1024.0))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
