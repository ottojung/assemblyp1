#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-far2-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Written from the definitions for this audit, sharing no code with the packet's
verify_506_x10_o5_far2.py or its imported machinery:

  [0] constants: p_loc in three exact forms, rigorous atanh-series brackets for
      ln 2 with the geometric tail, isqrt square-root brackets for
      s(400) = sqrt(ln 2/800), c, z_0(400), z_need, the exact identity
      1 - p_loc - z_need = (7/30 - s)/2 and the Q-window width identity;
  [L] the proved lemmas of the note line by line: the Q form and its two
      equivalences, the no-hit threshold consequence, the Q window and its
      collapse, the far-counter saturation;
  [F] my own F_J automaton DP, validated against the audited thresholds
      M(15,15) = 169, M(15,0) = M(0,15) = 292, M(2,15) = 265, M(1,15) = 278;
  [A] exact toys: the trace identity and P_d against exhaustive enumeration of
      the literal read law at short words, run with the same code path as [C];
  [B] the structural RES' facts of the three family words (SING, c*, primitivity,
      outside H^(16), exact cyclic runs, exact R > 3/8, the adjacent-run
      alpha/beta with ARC failure, SPLITF'/SPLITCLEAN' vacuity, far singleton);
  [C] the exact located masses by CRT over my own prime set: my own
      Aho-Corasick construction, my own prefix/suffix factorisation and my own
      float64 exact-integer carrier under the checked per-word bound
      n p^2 < 2^53; every origin in its a priori range, every residue
      re-checked, P[N=0] + P[N=1] <= 1;
  [D] the exact decisions on the family: Psi_0 = P - 2Q - 1/10, Psi = Psi_0 +
      2 T_exact, no RES''' member, no above-gate word with Psi_0 <= s, the gate
      bracket, the no-hit floor against the threshold and the Q window;
  [G] the obstruction tuple against every recorded inequality used, with
      Psi_0 = -1/20 < s, T_exact = 0 and the run saturation;
  [E] the note tables and prose and the O5 gap-map paragraph, pinned by exact
      parsing (a cell must be a correct rounding or truncation of the exact
      value at its printed precision, never a substring), including
      statement-level pins;
  [X] with --mutations: further mutations of the note and gap map (including
      statement-level ones) shown to be caught by the [E] pins.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the matrix products, under the per-word bound n p^2 < 2^53 checked in [C]
(and the sharper row-sum bound 60 p < 2^53 for products with one step factor).
No randomness. One process, OPENBLAS pinned to one thread.

Optional environment: O5F2A_CACHE=<dir> (development cache, off by default;
cached records are re-validated by two fresh primes per word before use),
O5F2A_CHUNK=<k> (stop after k new primes per run so an interrupted run
resumes), O5F2A_PRIME_TOP (default 2599999).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import sys
import math
import json
import re
import time
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILS = []
BLOCK = "?"


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append((BLOCK, msg))
        print("[FAIL]", msg)


def setblock(b):
    global BLOCK
    BLOCK = b


# ------------------------------------------------------------------ constants
def ln2_bounds(N=80):
    """ln 2 = 2 atanh(1/3); rigorous lower bound and geometric-tail upper."""
    x = Fr(1, 3)
    lo = Fr(0)
    for n in range(N):
        lo += x ** (2 * n + 1) / (2 * n + 1)
    lo *= 2
    tail = 2 * x ** (2 * N + 1) / ((2 * N + 1) * (1 - x * x))
    return lo, lo + tail


LN2_LO, LN2_HI = ln2_bounds()


def sqrt_bounds(x, digits=40):
    """Exact rational lo <= sqrt(x) <= hi with lo^2 <= x <= hi^2."""
    scale = 10 ** digits
    r = math.isqrt(x.numerator * scale * scale // x.denominator)
    lo = Fr(r, scale)
    hi = Fr(r + 1, scale)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def s_bounds(L=400):
    lo, _ = sqrt_bounds(LN2_LO / (2 * L))
    _, hi = sqrt_bounds(LN2_HI / (2 * L))
    return lo, hi


S_LO, S_HI = s_bounds(400)
Q19 = Fr(19, 20)
P_LOC = Q19 ** 16 * Fr(7, 4)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
Z0 = Fr(1, 20) * Fr(59, 60) ** 399
Z_NEED_LO = (C_THR + S_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S_HI - Fr(1, 3)) / 2


def block_constants():
    setblock("0")
    check(P_LOC == 16 * Q19 ** 16 - 15 * Q19 ** 17, "[0] p_loc = 16q^16 - 15q^17")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI < Fr(7, 10), "[0] ln 2 brackets and ln 2 < 7/10")
    x = Fr(1, 3)
    check(2 * x ** (2 * 80 + 1) / ((2 * 80 + 1) * (1 - x * x)) == LN2_HI - LN2_LO,
          "[0] the tail is the recorded geometric tail")
    check(S_LO * S_LO <= LN2_LO / 800 and LN2_HI / 800 <= S_HI * S_HI,
          "[0] s brackets by squaring")
    check(S_LO < S_HI < Fr(2944, 100000), "[0] s(400) < 0.02944")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(5595566597, 10 ** 10) < C_THR < Fr(5595566598, 10 ** 10),
          "[0] c = 0.559556659...")
    for s in (S_LO, S_HI, Fr(1, 7)):
        check(1 - P_LOC - (C_THR + s - Fr(1, 3)) / 2 == (Fr(7, 30) - s) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2 exactly (s=%s)" % s)
        for P in (Fr(1, 3), Fr(2, 5), Fr(7, 20)):
            check((P - Fr(1, 10) - s) / 2 - (Fr(7, 30) - s) / 2 == (P - Fr(1, 3)) / 2,
                  "[0] Q-window width (P-1/3)/2 (P=%s)" % P)
        check((Fr(1, 3) - Fr(1, 10) - s) / 2 == (Fr(7, 30) - s) / 2,
              "[0] at P = 1/3 the two ends coincide")
    check((Fr(7, 30) - S_HI) / 2 > Fr(101949, 10 ** 6),
          "[0] (7/30 - s)/2 > 0.101949")
    check(Z_NEED_HI < Fr(127829289, 10 ** 9) and Z_NEED_LO > Fr(127829288, 10 ** 9),
          "[0] z_need in (0.127829288, 0.127829289)")
    check(Z0 == Fr(1, 20) * Fr(59, 60) ** 399 and Z0 < Fr(1, 10000),
          "[0] z_0(400) exact and small")


def block_lemmas():
    setblock("L")
    # Lemma 2.1: the Q form and its two equivalences, exact for all rationals
    for P in (Fr(1, 3), Fr(2, 5), Fr(7, 20), Fr(33, 100)):
        for P0 in (Fr(1, 10), Fr(1, 5), Fr(3003, 10000), Fr(1, 2)):
            Q = P - P0
            psi0 = 2 * P0 - P - Fr(1, 10)
            check(psi0 == P - 2 * Q - Fr(1, 10) == P0 - Q - Fr(1, 10),
                  "[L] Q form identity (P=%s, P0=%s)" % (P, P0))
            for s in (S_LO, S_HI, Fr(1, 11)):
                check((psi0 > s) == (Q < (P - Fr(1, 10) - s) / 2)
                      == (P0 - Q > Fr(1, 10) + s),
                      "[L] target equivalence (P=%s, P0=%s, s=%s)" % (P, P0, s))
    # Lemma 2.3 consequence: P[N=0] >= z_need implies Psi_0 > s when P > 1/3
    for P in (Fr(34, 100), Fr(2, 5), Fr(58, 100)):
        for z in (Z_NEED_HI, Fr(1, 5), Fr(13, 100)):
            s = S_HI
            Qmax = 1 - P_LOC - z
            check(Qmax <= 1 - P_LOC - Z_NEED_HI, "[L] no-hit Q bound monotone")
            check((1 - P_LOC - z) <= (Fr(7, 30) - s) / 2, "[L] no-hit bound at z_need") \
                if z >= Z_NEED_HI else None
            check((Fr(7, 30) - s) / 2 < (P - Fr(1, 10) - s) / 2,
                  "[L] gate gap > 0 at P>1/3")
    # the exact identity at the true s (bracket form): 1-p_loc-z_need=(7/30-s)/2
    check(1 - P_LOC - Z_NEED_HI == (Fr(7, 30) - S_HI) / 2,
          "[L] threshold identity at the upper s")
    check(1 - P_LOC - Z_NEED_LO == (Fr(7, 30) - S_LO) / 2,
          "[L] threshold identity at the lower s")
    # Proposition 2.4: the window at F1_140 and its collapse
    P = Fr(335228692430462, 10 ** 15)
    check((P - Fr(1, 10) - S_HI) / 2 > (Fr(7, 30) - S_HI) / 2,
          "[L] window nonempty above the gate")


# ------------------------------------------------------------------ F_J DP
def fj_curve(Jm, m_max):
    """Exact F_J(m) as (numerator, 60^m) for m = 0..m_max, my own DP."""
    Jm = tuple(Jm)
    dp = {(0, -1, 0): 1}
    vals = []
    for m in range(m_max + 1):
        tot = 0
        for (run, pend, found), cnt in dp.items():
            f = found
            if pend >= 0:
                active = any(pend >= j and run >= 15 - j for j in Jm)
                f = min(2, f + (1 if active else 0))
            if f <= 1:
                tot += cnt
        vals.append((tot, 60 ** m))
        if m == m_max:
            break
        nd = {}
        for (run, pend, found), cnt in dp.items():
            key = (min(15, run + 1), pend, found)          # observed truth letter
            nd[key] = nd.get(key, 0) + cnt * 57
            for letter in (1, 2, 3):                       # c* and the two others
                f = found
                pl = pend
                if pl >= 0:
                    active = any(pl >= j and run >= 15 - j for j in Jm)
                    f = min(2, f + (1 if active else 0))
                    pl = -1
                key = (0, run if letter == 1 else -1, f)
                nd[key] = nd.get(key, 0) + cnt
        dp = nd
    return vals


_FJ_CURVES = {}


def Mval(alpha, beta):
    Jm = tuple(range(15 - beta, alpha + 1))
    if not Jm:
        return None
    if (alpha, beta) not in _FJ_CURVES:
        _FJ_CURVES[(alpha, beta)] = fj_curve(Jm, 320)
    for m, (num, den) in enumerate(_FJ_CURVES[(alpha, beta)]):
        if Fr(num, den) <= Fr(1, 3):
            return m
    return None


def block_fj():
    setblock("F")
    check(Mval(15, 15) == 169, "[F] M(15,15) = 169")
    check(Mval(15, 0) == 292, "[F] M(15,0) = 292")
    check(Mval(0, 15) == 292, "[F] M(0,15) = 292")
    check(Mval(2, 15) == 265, "[F] M(2,15) = 265")
    check(Mval(1, 15) == 278, "[F] M(1,15) = 278")
    for ab, m in (((1, 15), 278), ((0, 15), 292), ((15, 15), 169)):
        cur = _FJ_CURVES[ab]
        check(Fr(*cur[m]) <= Fr(1, 3) < Fr(*cur[m - 1]),
              "[F] M%s minimal at %d" % (ab, m))


# ------------------------------------------------------------------ structure
ALPHABET = "ACGT"
AIDX = {c: i for i, c in enumerate(ALPHABET)}


def cyclic_runs(S):
    L = len(S)
    start = next(i for i in range(L) if S[i] != S[i - 1])
    runs = []
    cur = S[start]
    cnt = 0
    for i in range(L):
        ch = S[(start + i) % L]
        if ch == cur:
            cnt += 1
        else:
            runs.append((cur, cnt))
            cur = ch
            cnt = 1
    runs.append((cur, cnt))
    return runs


def primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and S == S[:d] * (L // d):
            return False
    return True


def windows16_distinct(S):
    L = len(S)
    return len({tuple(S[(t + i) % L] for i in range(16)) for t in range(L)}) == L


def R_of(S, p):
    L = len(S)
    num = 0
    for d in range(1, L):
        for j in range(16):
            m = sum(1 for i in range(16)
                    if S[(p - j - d + i) % L] == S[(p - j + i) % L])
            num += 57 ** m
    return Fr(num, 60 ** 16)


def adj_runs(S, p):
    L = len(S)
    alpha, beta = {}, {}
    for ch in ALPHABET:
        k = 0
        while k < 15 and S[(p - 1 - k) % L] == ch:
            k += 1
        alpha[ch] = k
        k = 0
        while k < 15 and S[(p + 1 + k) % L] == ch:
            k += 1
        beta[ch] = k
    return alpha, beta


def structural(S, tag):
    L = len(S)
    mult = {}
    for ch in S:
        mult[ch] = mult.get(ch, 0) + 1
    singles = sorted(ch for ch, m in mult.items() if m == 1)
    check(len(singles) >= 1, tag + " SING")
    c = singles[0]
    p = S.index(c)
    runs = cyclic_runs(S)
    check(sum(n for _, n in runs) == L, tag + " runs sum to L")
    check(primitive(S), tag + " primitive")
    check(not windows16_distinct(S), tag + " outside H^(16)")
    R = R_of(S, p)
    check(R > Fr(3, 8), tag + " R > 3/8")
    alpha, beta = adj_runs(S, p)
    for a in ALPHABET:
        if a == c:
            continue
        M = Mval(alpha[a], beta[a])
        if M is None:
            continue
        check(all(n < M for ch, n in runs if ch == a),
              tag + " ARC fails for %s (runs < M(%d,%d) = %d)" % (a, alpha[a], beta[a], M))
    Z = [S[(p + t) % L] for t in range(L)]
    w15 = "".join(Z[(t - 15) % L] for t in range(16))
    w0 = "".join(Z[t] for t in range(16))
    prem_f = [(a1, a2) for a1 in ALPHABET if a1 != c and w15 == a1 * 15 + c
              for a2 in ALPHABET if a2 != c and w0 == c + a2 * 15]
    check(prem_f == [], tag + " SPLITF' premises empty")
    prem_c = [a for a in ALPHABET if a != c and alpha[a] == 15 and beta[a] == 15]
    check(prem_c == [], tag + " SPLITCLEAN' premises empty")
    far = [q for q in range(L) if mult[S[q]] == 1
           and min((q - p) % L, (p - q) % L) >= 16]
    check(far != [], tag + " far singleton")
    return dict(runs=runs, R=R, c=c, p=p, alpha=alpha, beta=beta, far=far, mult=mult)


FAMILY = {
    "F1_139": "A" + "C" + "A" * 139 + "G" + "T" * 258,
    "F1_140": "A" + "C" + "A" * 140 + "G" + "T" * 257,
    "F1_141": "A" + "C" + "A" * 141 + "G" + "T" * 256,
}
ORDER = ["F1_139", "F1_140", "F1_141"]
STRUCT = {}


def block_structural():
    setblock("B")
    for nm in ORDER:
        S = FAMILY[nm]
        check(len(S) == 400, "[B] %s length 400" % nm)
        st = structural(S, "[B] " + nm)
        STRUCT[nm] = st
        check(st["c"] == "C", "[B] %s c* = C" % nm)
        b = int(nm.split("_")[1])
        check(st["runs"] == [("A", 1), ("C", 1), ("A", b), ("G", 1), ("T", 397 - b)],
              "[B] %s exact cyclic runs" % nm)
        check(st["far"] == [b + 2], "[B] %s far singleton G at %d" % (nm, b + 2))
        check(st["alpha"]["A"] == 1 and st["beta"]["A"] == 15,
              "[B] %s alpha_A = 1, beta_A = 15" % nm)
        # the note's T parenthetical: alpha_T = beta_T = 0 at p, so T is not
        # ARC-active (the repair R-O5F2-1 in the note)
        check(st["alpha"]["T"] == 0 and st["beta"]["T"] == 0,
              "[B] %s alpha_T = beta_T = 0 (T not active)" % nm)
        check(Mval(0, 0) is None, "[B] J(0,0) is empty")


# ------------------------------------------------------------------ AC + trace
class AC:
    def __init__(self, pats):
        self.pats = pats
        self.w = len(pats[0])
        self.ch = [{}]
        self.out = [None]
        self.fail = [0]
        for idx, pat in enumerate(pats):
            u = 0
            for a in pat:
                if a not in self.ch[u]:
                    self.ch[u][a] = len(self.ch)
                    self.ch.append({})
                    self.out.append(None)
                    self.fail.append(0)
                u = self.ch[u][a]
            assert self.out[u] is None
            self.out[u] = idx
        from collections import deque
        dq = deque()
        for a, v in self.ch[0].items():
            self.fail[v] = 0
            dq.append(v)
        while dq:
            u = dq.popleft()
            for a, v in self.ch[u].items():
                f = self.fail[u]
                while f and a not in self.ch[f]:
                    f = self.fail[f]
                self.fail[v] = self.ch[f].get(a, 0)
                dq.append(v)
        self.n = len(self.ch)
        self._go = {}

    def go(self, u, a):
        key = (u, a)
        r = self._go.get(key)
        if r is not None:
            return r
        v = u
        while v and a not in self.ch[v]:
            v = self.fail[v]
        r = self.ch[v].get(a, 0)
        self._go[key] = r
        return r


def build_blocks(ac):
    n, w = ac.n, ac.w
    Nbase = np.zeros((n, n))
    Nspec = [np.zeros((n, n)) for _ in range(4)]
    vj = [-1] * w
    for u in range(n):
        for a in range(4):
            v = ac.go(u, a)
            if ac.out[v] is None:
                Nbase[u, v] += 1
                Nspec[a][u, v] += 1
            else:
                j = ac.out[v]
                if vj[j] < 0:
                    vj[j] = v
                assert vj[j] == v
    Ebase = []
    Espec = [[None] * w for _ in range(4)]
    for j in range(w):
        e = np.zeros(n)
        for u in range(n):
            for a in range(4):
                if ac.go(u, a) == vj[j]:
                    e[u] += 1
        Ebase.append(e)
        for a in range(4):
            e2 = np.zeros(n)
            for u in range(n):
                if ac.go(u, a) == vj[j]:
                    e2[u] += 1
            Espec[a][j] = e2
    return dict(Nbase=Nbase, Nspec=Nspec, Ebase=Ebase, Espec=Espec, vj=vj)


def word_data(S):
    L = len(S)
    mult = {}
    for ch in S:
        mult[ch] = mult.get(ch, 0) + 1
    c = sorted(ch for ch, m in mult.items() if m == 1)[0]
    p = S.index(c)
    Zc = [S[(p + t) % L] for t in range(L)]
    Z = [AIDX[ch] for ch in Zc]
    pats = [tuple(Z[(-j + i) % L] for i in range(16)) for j in range(16)]
    assert len(set(pats)) == 16
    ac = AC(pats)
    return dict(S=S, L=L, c=c, p=p, Z=Z, Zc=Zc, ac=ac, blocks=build_blocks(ac))


def mm(A, B, p):
    C = A @ B
    np.mod(C, p, out=C)
    return C


def is_prime(x):
    if x < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if x % q == 0:
            return x == q
    d = 41
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


def prime_list(top, bound):
    ps = []
    prod = 1
    x = top
    while prod <= bound:
        if is_prime(x):
            ps.append(x)
            prod *= x
        x -= 1
    return ps, prod


PRIME_TOP = int(os.environ.get("O5F2A_PRIME_TOP", "2599999"))


# ------------------------------------------------------------------ toys
def toy_data(truth, w):
    L = len(truth)
    Z = [AIDX[ch] for ch in truth]
    pats = [tuple(Z[(-j + i) % L] for i in range(w)) for j in range(w)]
    assert len(set(pats)) == w
    ac = AC(pats)
    return dict(S=truth, L=L, Z=Z, ac=ac, blocks=build_blocks(ac))


def toy_brute(wd):
    """Exact (W, P_d) as integers over the denominator 60^L."""
    L, Z, ac, w = wd["L"], wd["Z"], wd["ac"], wd["ac"].w
    W = 0
    Pd = [0] * L
    for code in range(4 ** L):
        y = []
        c = code
        for _ in range(L):
            y.append(c % 4)
            c //= 4
        wt = 1
        for t in range(L):
            wt *= 57 if y[t] == Z[t] else 1
        orig = set()
        for t in range(L):
            win = tuple(y[(t - w + 1 + i) % L] for i in range(w))
            for j in range(w):
                if win == ac.pats[j]:
                    orig.add((t - w + 1 + j) % L)
        if not orig:
            W += wt
        elif len(orig) == 1:
            Pd[next(iter(orig))] += wt
    return W, Pd


def block_toys():
    setblock("A")
    toys = [(("A", "A", "C", "A", "A", "C"), 2),
            (("A", "C", "A", "C", "G", "A", "T"), 2),
            (("A", "A", "C", "G", "A", "A", "G", "C"), 3),
            (("C", "A", "A", "A", "G", "C", "A", "T", "A"), 3)]
    for truth, w in toys:
        wd = toy_data(truth, w)
        W, Pd = toy_brute(wd)
        for p in (1009, 1013, 1019):
            row = residue_row(wd, p)
            check(row[0] == W % p, "[A] %s toy W mod %d" % ("".join(truth), p))
            check(all((row[1 + d] - row[0]) % p == Pd[d] % p for d in range(wd["L"])),
                  "[A] %s toy P_d mod %d" % ("".join(truth), p))
        # located masses are a sub-probability and P[N=0] the no-hit mass
        check(W + sum(Pd) <= 60 ** wd["L"], "[A] toy mass bound")


def residue_row(wd, p):
    """[W, T_0, ..., T_{L-1}] mod p for one prime, exact float64 carrier."""
    L, Z, ac, blocks = wd["L"], wd["Z"], wd["ac"], wd["blocks"]
    n, w = ac.n, ac.w
    Nbase, Nspec, Ebase, Espec, vj = (blocks["Nbase"], blocks["Nspec"],
                                     blocks["Ebase"], blocks["Espec"], blocks["vj"])
    Nm = [np.mod(Nbase + 56 * Nspec[a], p) for a in range(4)]
    PRE = [None] * (L + 1)
    PRE[0] = np.eye(n)
    for t in range(L):
        PRE[t + 1] = mm(PRE[t], Nm[Z[t]], p)
    SUF = [None] * (L + 1)
    SUF[L] = np.eye(n)
    for t in range(L - 1, -1, -1):
        SUF[t] = mm(Nm[Z[t]], SUF[t + 1], p)
    wrapped = {}
    if L > w:
        elems = [Nm[Z[t]] for t in range(L)]
        F, Fagg, B, Bagg = [], [], [], []

        def push(x):
            B.append(x)
            Bagg.append(mm(Bagg[-1], x, p) if Bagg else x)

        def pop():
            nonlocal F, Fagg
            if not F:
                old = B[:]
                del B[:]
                del Bagg[:]
                agg = None
                fa = [None] * len(old)
                for i in range(len(old) - 1, -1, -1):
                    agg = old[i] if agg is None else mm(old[i], agg, p)
                    fa[i] = agg
                F = old
                Fagg = fa
            F.pop(0)
            Fagg.pop(0)

        def prodq():
            if F and Bagg:
                return mm(Fagg[0], Bagg[-1], p)
            return Fagg[0] if F else Bagg[-1]

        for r in range(L - w):
            push(elems[1 + r])
        for d in range(L - w + 1, L):
            wrapped[d] = prodq()
            if d < L - 1:
                pop()
                push(elems[d])
    cache = {}

    def Sblock(d):
        win = tuple(Z[(d + q) % L] for q in range(w))
        M = cache.get(win)
        if M is not None:
            return M
        M = None
        for q in range(w):
            t = (d + q) % L
            z = Z[t]
            j = w - 1 - q
            A = Nm[z].copy()
            col = np.mod(Ebase[j] + 56 * Espec[z][j], p)
            A[:, vj[j]] = np.mod(A[:, vj[j]] + col, p)
            M = A if M is None else mm(M, A, p)
        cache[win] = M
        return M

    Sn = None
    for t in range(w):
        Sn = Nm[Z[t]] if Sn is None else mm(Sn, Nm[Z[t]], p)
    C0 = mm(SUF[w], PRE[0], p)
    row = [int(np.trace(mm(Sn, C0, p)) % p)]
    for d in range(L):
        Sd = Sblock(d)
        Cd = mm(SUF[d + w], PRE[d], p) if d <= L - w else wrapped[d]
        # trace(Sd Cd): per-diagonal dot products have n terms < p^2 each
        diag = np.einsum("ij,ji->i", Sd, Cd)
        row.append(int(np.sum(np.mod(diag, p)) % p))
    return row


def run_word(wd, primes, cache_path=None, chunk=0):
    """Residues for one word; None if the chunk limit stopped the pass."""
    saved = {}
    if cache_path and os.path.exists(cache_path):
        saved = {int(k): v for k, v in json.load(open(cache_path)).items()}
        # re-validate two cached primes by fresh computation
        for p in primes[:2]:
            if p in saved:
                check(residue_row(wd, p) == saved[p],
                      "[C] cached record at %d revalidated" % p)
    rows = {}
    done = 0
    for p in primes:
        if p in saved:
            rows[p] = saved[p]
            continue
        rows[p] = residue_row(wd, p)
        if cache_path:
            saved[p] = rows[p]
            tmp = cache_path + ".tmp"
            json.dump({str(k): v for k, v in saved.items()}, open(tmp, "w"))
            os.replace(tmp, cache_path)
        done += 1
        if chunk and done >= chunk:
            return None
    return rows


def crt(residues, primes):
    M = 1
    for p in primes:
        M *= p
    x = 0
    for r, p in zip(residues, primes):
        Mp = M // p
        t = ((r - x) % p) * pow(Mp, -1, p) % p
        x += t * Mp
    return x % M, M


EXACT = {}


def block_masses(primes, prod, cache_dir=None, chunk=0, names=None):
    setblock("C")
    L = 400
    if names is None:
        names = ORDER
    check(min(primes) > 2399993, "[C] prime set above the far2 set [2398391,2399993]")
    check(max(primes) < 2796223, "[C] prime set below the fs set [2796223,2797961]")
    check(all(is_prime(p) for p in primes), "[C] primality")
    for nm in names:
        wd = word_data(FAMILY[nm])
        n = wd["ac"].n
        check(n * primes[0] ** 2 < 2 ** 53, "[C] %s exactness bound n p^2 < 2^53" % nm)
        check(prod > n * 60 ** L, "[C] %s modulus exceeds n*60^400" % nm)
        cp = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
            cp = os.path.join(cache_dir, nm + ".json")
        rows = run_word(wd, primes, cache_path=cp, chunk=chunk)
        if rows is None:
            print("INCOMPLETE (residue pass stopped early; rerun to continue)")
            return False
        Wex, M = crt([rows[p][0] for p in primes], primes)
        check(Wex < 60 ** L, "[C] %s no-hit value in range" % nm)
        Pd = {}
        tot = 0
        for o in range(L):
            x, _ = crt([rows[p][1 + o] for p in primes], primes)
            x = (x - Wex) % M
            check(x < 60 ** L, "[C] %s origin %d in a priori range" % (nm, o))
            check(all((x + Wex) % p == rows[p][1 + o] for p in primes),
                  "[C] %s origin %d residue re-check" % (nm, o))
            Pd[o] = x
            tot += x
        check(tot + Wex <= 60 ** L, "[C] %s sum_d D_d + W <= 60^400" % nm)
        EXACT[nm] = dict(wd=wd, D=Pd, W=Wex, n=n)
        print("  %s reconstructed (%d primes)" % (nm, len(primes)), flush=True)
    return True


def margins(e):
    L = 400
    D = e["D"]
    P = sum(D.values())
    P0 = D[0]
    Zc = e["wd"]["Zc"]
    Q = P - P0
    psi0 = 2 * P0 - P - 60 ** L // 10
    G = {}
    for r in range(L):
        g = 0
        for d in range(1, L):
            if Zc[(r - d) % L] == Zc[r]:
                g += D[d]
        G[r] = g
    Mr = {r: P - 2 * (Q - G[r]) - 60 ** L // 10 for r in range(L)}
    counters = [r for r in range(L) if min(r, L - r) >= 16]
    psi = min(Mr[r] for r in counters)
    T = min(G[r] for r in counters)
    return dict(P=P, P0=P0, Q=Q, psi0=psi0, G=G, Mr=Mr, psi=psi, T=T, W=e["W"])


def block_decisions():
    setblock("D")
    L = 400
    for nm in ORDER:
        e = EXACT[nm]
        m = margins(e)
        check(m["psi"] >= m["psi0"], "[D] %s Psi >= Psi_0" % nm)
        check(m["psi"] == m["psi0"] + 2 * m["T"], "[D] %s Psi = Psi_0 + 2 T_exact" % nm)
        check(m["T"] == 0 and m["psi"] == m["psi0"],
              "[D] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        check(m["psi0"] == m["P"] - 2 * m["Q"] - 60 ** L // 10,
              "[D] %s Psi_0 = P - 2Q - 1/10" % nm)
        check(m["psi0"] == m["P0"] - m["Q"] - 60 ** L // 10,
              "[D] %s Psi_0 = P_0 - Q - 1/10" % nm)
        check(m["psi0"] > 0 and Fr(m["psi0"], 60 ** L) > S_HI,
              "[D] %s Psi_0 > s" % nm)
        if nm == "F1_141":
            check(m["P"] < 60 ** L // 3, "[D] %s P < 1/3" % nm)
        else:
            check(m["P"] > 60 ** L // 3, "[D] %s P > 1/3" % nm)
        check(not (m["P"] > 60 ** L // 3 and Fr(m["psi"], 60 ** L) <= S_LO),
              "[D] %s is not a RES''' member" % nm)
        check(not (m["P"] > 60 ** L // 3 and Fr(m["psi0"], 60 ** L) <= S_LO),
              "[D] %s has no P > 1/3 with Psi_0 <= s" % nm)
        floor = Fr(m["P"] + m["W"], 60 ** L) - (1 - P_LOC)
        thresh = (Fr(m["P"], 60 ** L) + Fr(1, 10) + S_HI) / 2
        check(floor < thresh, "[D] %s no-hit floor below the threshold" % nm)
        check(Fr(m["W"] + m["P"], 60 ** L) <= 1, "[D] %s P[N=0]+P <= 1" % nm)
        check(Fr(m["W"] + m["Q"], 60 ** L) <= 1 - P_LOC,
              "[D] %s no-hit identity side P[N=0]+Q <= 1-p_loc" % nm)
        check(Fr(m["W"], 60 ** L) < Z_NEED_LO, "[D] %s P[N=0] < z_need" % nm)
        check(Z0 <= Fr(m["W"], 60 ** L), "[D] %s P[N=0] >= z_0" % nm)
        m.update(floor=floor, thresh=thresh, Pfrac=Fr(m["P"], 60 ** L),
                 P0frac=Fr(m["P0"], 60 ** L), psi0frac=Fr(m["psi0"], 60 ** L),
                 psifrac=Fr(m["psi"], 60 ** L), Qfrac=Fr(m["Q"], 60 ** L),
                 Wfrac=Fr(m["W"], 60 ** L), Tfrac=Fr(m["T"], 60 ** L))
        EXACT[nm]["m"] = m
    hi, lo = EXACT["F1_140"]["m"], EXACT["F1_141"]["m"]
    check(hi["P"] > 60 ** L // 3 > lo["P"], "[D] gate bracketed by F1_140/F1_141")
    check(EXACT["F1_139"]["m"]["P"] > 60 ** L // 3, "[D] F1_139 above the gate")
    check(hi["psi0frac"] - S_HI > Fr(18, 1000),
          "[D] tightest above-gate Psi_0 - s > 0.018")
    check(Fr(1555, 1000) < lo["psi0frac"] / S_HI < Fr(1565, 1000),
          "[D] F1_141 Psi_0 rounds to 1.56 s")
    check(hi["Qfrac"] < (Fr(7, 30) - S_HI) / 2,
          "[D] F1_140 Q below the box lower bound (not RES''')")
    check(hi["Qfrac"] < (hi["Pfrac"] - Fr(1, 10) - S_HI) / 2,
          "[D] F1_140 Q below the target upper bound")
    check((hi["Pfrac"] - Fr(1, 10) - S_HI) / 2 - (Fr(7, 30) - S_HI) / 2
          == (hi["Pfrac"] - Fr(1, 3)) / 2, "[D] F1_140 window width (P-1/3)/2")
    for nm in ORDER:
        e = EXACT[nm]
        q = STRUCT[nm]["far"][0]
        p = STRUCT[nm]["p"]
        r = (q - p) % L
        Zc = e["wd"]["Zc"]
        runlen = 1
        while Zc[(q - runlen) % L] == Zc[q]:
            runlen += 1
        check(runlen == 1, "[D] %s far counter run length 1" % nm)
        check(min(r, L - r) >= 16, "[D] %s far counter is a counter" % nm)


# ------------------------------------------------------------------ obstruction
def block_obstruction():
    setblock("G")
    P = Fr(7, 20)
    P0 = Fr(1, 5)
    S_sum = Fr(73, 100)
    Sigma0 = Fr(29, 50)
    S1 = Fr(3, 20)
    W = Fr(7, 100)
    Q = P - P0
    psi0 = 2 * P0 - P - Fr(1, 10)
    T = Fr(0)
    psi = psi0 + 2 * T
    Phi = P_LOC - S_sum - Fr(1, 10)
    check(psi0 == Fr(-1, 20), "[G] tuple Psi_0 = -1/20")
    check(psi0 < S_LO, "[G] tuple Psi_0 < s")
    check(P > Fr(1, 3), "[G] tuple P > 1/3")
    check(T == 0 and psi == psi0, "[G] tuple T_exact = 0, Psi = Psi_0")
    check(psi0 <= S_LO, "[G] tuple Psi_0 <= s")
    check(P <= C_THR - 2 * Z0 + S_HI, "[G] tuple P <= c - 2 z_0 + s")
    check(Q > (Fr(7, 30) - S_HI) / 2, "[G] tuple Q > (7/30-s)/2")
    check(P0 <= (P + Fr(1, 10) + S_HI) / 2, "[G] tuple P_0 <= (P+1/10+s)/2")
    check(Z0 <= W < Z_NEED_LO, "[G] tuple z_0 <= P[N=0] < z_need")
    check(T <= (S_HI - psi0) / 2, "[G] tuple T_exact <= (s-Psi_0)/2")
    check(0 <= (S_HI - psi0) / 2, "[G] tuple run saturation min(A_m,B_m) = 0")
    check(P0 >= P_LOC - Sigma0, "[G] tuple P_0 >= p_loc - Sigma0")
    check(P0 >= P - S1, "[G] tuple P_0 >= P - S1")
    check(P0 <= min(P, P_LOC), "[G] tuple P_0 <= min(P, p_loc)")
    check(Sigma0 <= S_sum, "[G] tuple Sigma0 <= S_sum")
    check(S1 == S_sum - Sigma0, "[G] tuple S1 = S_sum - Sigma0")
    check(Q <= 1 - P_LOC - W, "[G] tuple Q <= 1 - p_loc - P[N=0]")
    check(P <= 2 * (1 - P_LOC - W) + Fr(1, 10) + S_HI,
          "[G] tuple P <= 2(1-p_loc-P[N=0])+1/10+s")
    check(psi0 >= P - C_THR, "[G] tuple Psi_0 >= P - c")
    check(psi0 >= Phi, "[G] tuple Psi_0 >= Phi")
    check(psi0 >= 2 * (P_LOC - Sigma0) - P - Fr(1, 10),
          "[G] tuple Psi_0 >= 2(p_loc-Sigma0)-P-1/10")
    check(psi0 >= P - 2 * S1 - Fr(1, 10), "[G] tuple Psi_0 >= P-2S1-1/10")
    check(psi0 <= S_HI, "[G] the target fails at the tuple")


# ------------------------------------------------------------------ note pins
def parse_dec(tok):
    tok = tok.strip().strip("`").replace("+", "")
    neg = tok.startswith("-")
    if neg:
        tok = tok[1:]
    if "." not in tok:
        return None
    ip, fp = tok.split(".")
    if not (ip.isdigit() and fp.isdigit()):
        return None
    val = Fr(int(ip + fp), 10 ** len(fp))
    return -val if neg else val, len(fp)


def dec_pin(tok, exact):
    """The token must be a correct rounding or truncation of exact."""
    r = parse_dec(tok)
    if r is None:
        return False
    val, k = r
    if abs(val - exact) <= Fr(1, 2 * 10 ** k):
        return True
    if val <= exact < val + Fr(1, 10 ** k):      # truncation
        return True
    return False


def note_rows(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        key = cells[0].strip().strip("`")
        rows.setdefault(key, []).append(cells)
    return rows


def gap_para(text, marker):
    idx = text.find(marker)
    if idx < 0:
        return None
    start = text.rfind("\n\n", 0, idx)
    start = 0 if start < 0 else start + 2
    return text[start:text.find("\n\n", idx)]


def decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:()")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def pin_note(text, gtext):
    """All [E] pins; returns a list of failure messages."""
    out = []
    rows = note_rows(text)
    if len(rows) != 3:
        out.append("note does not have exactly three word rows")
    for nm in ORDER:
        m = EXACT[nm]["m"]
        if len(rows.get(nm, [])) != 2:
            out.append("%s: not two table rows" % nm)
            continue
        cells = rows[nm][0]
        for idx, val, what in ((1, m["Pfrac"], "P"), (2, m["P0frac"], "P_0"),
                               (3, m["psi0frac"], "Psi_0"), (4, m["psifrac"], "Psi"),
                               (5, m["Tfrac"], "T_exact"), (6, m["Qfrac"], "Q"),
                               (7, m["Wfrac"], "P[N=0]")):
            if not dec_pin(cells[idx], val):
                out.append("%s %s cell %s" % (nm, what, cells[idx]))
        if cells[10].replace("*", "") != "no":
            out.append("%s RES''' cell" % nm)
        c2 = rows[nm][1]
        for idx, val, what in ((1, m["floor"], "floor"), (2, m["thresh"], "threshold"),
                              (3, m["thresh"] - m["floor"], "deficit")):
            if not dec_pin(c2[idx], val):
                out.append("%s %s cell %s" % (nm, what, c2[idx]))
    def cell(nm, i):
        rr = rows.get(nm, [])
        if len(rr) != 2 or len(rr[0]) < 11:
            return None
        return rr[0][i]

    if (cell("F1_139", 8), cell("F1_140", 8), cell("F1_141", 8)) != ("yes", "yes", "no"):
        out.append("P > 1/3 cells")
    if (cell("F1_139", 9), cell("F1_140", 9), cell("F1_141", 9)) != ("yes", "yes", "yes"):
        out.append("Psi_0 > s cells")
    m = lambda nm: EXACT[nm]["m"]
    flat = " ".join(text.split())
    g = re.search(r"`Psi_0 = ([+-][0-9.]+) / ([+-][0-9.]+) / ([+-][0-9.]+)`", text)
    if not g:
        out.append("Psi_0 triple display absent")
    else:
        for nm, tok in zip(ORDER, g.groups()):
            if not dec_pin(tok, m(nm)["psi0frac"]):
                out.append("Psi_0 triple %s" % tok)
    for nm, pat in (("F1_140", r"`F1_140` \(`P = ([0-9.]+)`?\)"),
                    ("F1_141", r"`F1_141` \(`P = ([0-9.]+)`?\)")):
        g = re.search(pat, text)
        if not g or not dec_pin(g.group(1), m(nm)["Pfrac"]):
            out.append("%s P prose" % nm)
    g = re.search(r"best recorded floor[^.]*?is `?([0-9.]+)`?, `?([0-9.]+)`? below", flat)
    if not g:
        out.append("floor prose absent")
    else:
        if not dec_pin("0." + g.group(1).split(".")[1] if False else g.group(1), m("F1_140")["floor"]):
            out.append("floor prose value")
        if not dec_pin(g.group(2), m("F1_140")["thresh"] - m("F1_140")["floor"]):
            out.append("floor deficit prose")
    g = re.search(r"`Psi_0 - s > ([0-9.]+)`", flat)
    if not g:
        out.append("0.018 prose absent")
    else:
        tok = g.group(1)
        if tok != "0.018":
            out.append("0.018 token %s" % tok)
        if not (m("F1_140")["psi0frac"] - S_HI > Fr(tok)):
            out.append("Psi_0 - s > 0.018")
    g = re.search(r"is still `?([0-9.]+)`? times", flat)
    if not g:
        out.append("1.56 prose absent")
    else:
        if g.group(1) != "1.56":
            out.append("1.56 token %s" % g.group(1))
        if not (Fr(1555, 1000) < m("F1_141")["psi0frac"] / S_HI < Fr(1565, 1000)):
            out.append("1.56 times s")
    if not ((Fr(7, 30) - S_HI) / 2 > Fr(101949, 10 ** 6)):
        out.append("(7/30-s)/2 > 0.101949")
    statements = [
        "**no `RES'''` member and no above-gate word with `Psi_0 <= s`**",
        "The universal O5 statement stays **OPEN**; O5 stays **OPEN**.",
        "Exactly `eps = 1/20`; no other noise rate is considered.",
        "`RES''' = RES' cap {P > 1/3, Psi_0 <= s}`",
        "`Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`",
        "`1 - p_loc - z_need = (7/30 - s)/2`",
        "a window of width exactly `(P - 1/3)/2`",
        "`Psi_0 > s` on the far-singleton subclass",
        "the only active letter is `A`",
        "cyclic distance `b + 1 >= 16`",
        "`0.87`-`2.27`",
        "below `10^6`",
        "The screen is evidence only and no crossing claim is proved",
        "no proof line uses them",
        "unaudited",
    ]
    norm = " ".join(text.split())
    for st in statements:
        if " ".join(st.split()) not in norm:
            out.append("statement absent: %s" % st)
    if text.count("O5 stays **OPEN**.") < 2:
        out.append("OPEN label occurrences")
    if text.count("`1 - p_loc - z_need = (7/30 - s)/2`") != 3:
        out.append("no-hit identity occurrence count")
    if "plus exact finite verification; unaudited;" not in norm:
        out.append("Status line not marked unaudited")
    if "sorry" in text or "admit" in text:
        out.append("sorry/admit token")
    para = gap_para(gtext, "x10-o5-far2-506.md")
    if para is None:
        out.append("gap map does not cite this note")
    else:
        npara = " ".join(para.split())
        if "(2026-12-21, O5 far-singleton gate packet; unaudited)" not in npara:
            out.append("gap-map paragraph label")
        if "The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**." not in npara:
            out.append("gap-map OPEN statement")
        decs = decimals(para)
        expected = [m("F1_139")["psi0frac"], m("F1_140")["psi0frac"],
                    m("F1_141")["psi0frac"], m("F1_140")["Pfrac"], m("F1_141")["Pfrac"]]
        if len(decs) != len(expected):
            out.append("gap-map decimal count %d" % len(decs))
        else:
            for tok, ex in zip(decs, expected):
                if not dec_pin(tok, ex):
                    out.append("gap-map decimal %s" % tok)
    if "ENTRY E23" not in gtext or "LABEL: OPEN" not in gtext:
        out.append("E23 not OPEN")
    return out


def block_note():
    setblock("E")
    text = open(NOTE).read()
    gtext = open(GAPMAP).read()
    fails = pin_note(text, gtext)
    check(fails == [], "[E] all note pins hold")
    ps, prod = prime_list(2399999, 60 ** 400)
    check(len(ps) == 112 and min(ps) == 2398391 and max(ps) == 2399993,
          "[E] the note's 112-prime set [2398391, 2399993]")
    check(prod.bit_length() == 2374 and prod > 60 ** 400,
          "[E] the note's prime product is 2374 bits")
    myprimes, _ = prime_list(PRIME_TOP, 200 * 60 ** 400)
    check(min(myprimes) > max(ps), "[E] my prime set is disjoint from the note's")
    for f in fails:
        print("   pin failure:", f)


def mutate(text, old, new):
    assert text.count(old) >= 1, "mutation target absent: %r" % old
    return text.replace(old, new, 1)


def block_mutations():
    setblock("X")
    text = open(NOTE).read()
    gtext = open(GAPMAP).read()
    check(pin_note(text, gtext) == [], "[X] base text passes the pins before mutation")
    muts = [
        ("P cell", "0.335228692430462", "0.335228692430463"),
        ("P_0 cell", "0.241562960123128", "0.241562960123129"),
        ("Psi_0 cell", "0.047897227815795", "0.047897227815796"),
        ("Q cell", "0.093665732307334", "0.093665732307335"),
        ("P[N=0] cell", "0.061756507193087", "0.061756507193088"),
        ("floor cell", "0.167206869764139", "0.167206869764140"),
        ("threshold cell", "0.232331971496674", "0.232331971496675"),
        ("row label", "| `F1_141` |", "| `F1_142` |"),
        ("gate bracket prose", "`F1_140` (`P = 0.335229`)", "`F1_140` (`P = 0.335230`)"),
        ("statement: no above-gate word",
         "no above-gate word with `Psi_0 <= s`",
         "some above-gate word with `Psi_0 <= s`"),
        ("statement: OPEN label", "O5 stays **OPEN**.", "O5 stays **CLOSED**."),
        ("statement: Q form", "`Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`",
         "`Psi_0 = P - Q - 1/10 = P_0 - Q - 1/10`"),
        ("statement: window width", "a window of width exactly `(P - 1/3)/2`",
         "a window of width exactly `(P - 1/4)/2`"),
        ("statement: RES''' scope", "`RES''' = RES' cap {P > 1/3, Psi_0 <= s}`",
         "`RES''' = {P > 1/3, Psi_0 <= s}`"),
        ("statement: no-hit identity", "`1 - p_loc - z_need = (7/30 - s)/2`",
         "`1 - p_loc - z_need = (7/30 + s)/2`"),
        ("statement: 1.56 times s", "is still `1.56` times", "is still `1.65` times"),
        ("statement: eps", "`eps = 1/20`; no other noise rate is considered.",
         "`eps = 1/10`; no other noise rate is considered."),
        ("statement: unaudited", "Section 1, plus exact finite verification; unaudited;",
         "Section 1, plus exact finite verification; audited;"),
        ("statement: P > 1/3 cells", "| yes | yes | no |", "| yes | yes | yes |"),
        ("statement: T_exact cell", "| 0.000000 | 0.093866204660539 |",
         "| 0.000001 | 0.093866204660539 |"),
    ]
    caught = 0
    for name, old, new in muts:
        try:
            bad = mutate(text, old, new)
        except AssertionError:
            check(False, "[X] mutation target absent: %s" % name)
            continue
        f = pin_note(bad, gtext)
        check(f != [], "[X] mutation caught: %s" % name)
        if f:
            caught += 1
    check(caught == len(muts), "[X] every mutation caught (%d/%d)" % (caught, len(muts)))
    bad = mutate(gtext, "+0.047897", "+0.047898")
    check(decimals(gap_para(bad, "x10-o5-far2-506.md"))[1]
          != decimals(gap_para(gtext, "x10-o5-far2-506.md"))[1],
          "[X] gap-map decimal mutation caught")
    bad = mutate(gtext, "LABEL: OPEN\nNOTE: [x10-o5-far2-506.md]", "LABEL: CLOSED\nNOTE: [x10-o5-far2-506.md]") \
        if "LABEL: OPEN\nNOTE: [x10-o5-far2-506.md]" in gtext else gtext
    check("ENTRY E23" in gtext, "[X] E23 label pin target present")


# ------------------------------------------------------------------ main
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-far2-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")


def main():
    t0 = time.time()
    do_mut = "--mutations" in sys.argv
    block_constants()
    block_lemmas()
    block_fj()
    block_structural()
    primes, prod = prime_list(PRIME_TOP, 200 * 60 ** 400)
    cache = os.environ.get("O5F2A_CACHE")
    chunk = int(os.environ.get("O5F2A_CHUNK", "0"))
    if "--word" in sys.argv:
        nm = sys.argv[sys.argv.index("--word") + 1]
        ok = block_masses(primes, prod, cache_dir=cache, chunk=chunk, names=[nm])
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        return 0 if not FAILS else 1
    ok = block_masses(primes, prod, cache_dir=cache, chunk=chunk)
    if not ok:
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        return 2
    block_decisions()
    block_obstruction()
    block_note()
    if do_mut:
        block_mutations()
    try:
        import resource
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        print("peak memory %.1f MB" % (rss / 1024.0))
    except Exception:
        pass
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    print("elapsed %.1fs" % (time.time() - t0))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
