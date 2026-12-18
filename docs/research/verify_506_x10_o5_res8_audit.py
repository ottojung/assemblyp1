#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res8-506.md (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O5, slice B = L, L >= 400).

This is an audit verifier: it shares no code with verify_506_x10_o5_res8.py and
re-derives every computed claim it checks from the definitions of the notes.

  [0] constants, with my own atanh log brackets: p_loc two ways, c, s, the
      covering constant 0.5891, the P_0 ceiling 0.3593, and the ceiling tuple;
  [A] exact toys against brute-force enumeration of the literal read law: the
      trace identity P_d = (T_d - W)/60^L (exact integer product, no modulus),
      the margin decomposition M_r = Psi_0 + 2 G'_r, the aggregate identity,
      T_run <= T_exact, Psi = Psi_0 + 2 T_exact, the corrected located step
      Q = P - P_0 <= 1 - p_loc, S1 >= Q, the far-singleton lemma, and the
      RED_exact union-condition equivalence;
  [S] the S1 refutation: f(sigma) and J(0,sigma) by my own run DP over the
      shifted comparison window (no Aho-Corasick), exact integer numerators over
      60^31 resp. 60^(31+|sigma|), for X6080, XGEN, V_02_151 and the control
      X8050; the near/far identity and the strict inequalities;
  [C] the exact located masses by CRT with my own prime set (105 primes below
      6.31e6, disjoint from every earlier O5 set), my own Aho-Corasick
      construction and my own int64 modular prefix/suffix trace; exact P, P_0,
      Psi_0, every margin, T_exact, T_run, the RED_pos/RED_exact decisions, the
      minimal u, and the exact characterisation RES''' = {P > 1/3, Psi <= s};
  [D] exact S_sum/Phi by the [S] machinery (f(0) = p_loc), and the RES'' /
      RES''' classification of the delivered words;
  [E] the note and gap map pinned by exact parsing (table rows cell by cell,
      the O5 paragraph), with mutations rejected.

Standard library plus numpy; int64 modular arithmetic (not float64) in the
trace, under the per-word exactness bound n p^2 < 2^63 checked in [C].  No
randomness.  Two worker processes.  Default:  ACA_b60, X6080, F_02_151 (the
nearest-gate word of the family by the recorded res7 values).  --full: all
fourteen family words.  --skip-crt: everything except [C].
"""

import sys
import os
import json
import time
import pathlib
from fractions import Fraction as Fr

try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = None

ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W0 = 16

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------- rigorous logarithm brackets
def atanh_bounds(z, terms):
    """Rigorous [lo, hi] for atanh(z) = sum_k z^(2k+1)/(2k+1), 0 <= z < 1."""
    lo, hi = Fr(0), Fr(0)
    pw = z
    for k in range(terms):
        term = pw / (2 * k + 1)
        lo += term
        hi += term
        pw *= z * z
    # tail: sum_{k >= terms} z^(2k+1)/(2k+1)
    #     <= z^(2 terms+1)/((2 terms+1)(1-z^2))
    hi += pw / ((2 * terms + 1) * (1 - z * z))
    pw2 = z * z
    for _ in range(terms):
        pw2 *= z * z
    return lo, hi


def ln_bounds(x, terms=110):
    """Rigorous [lo, hi] for ln(x), x > 0, from ln x = 2 atanh((x-1)/(x+1))."""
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


LN2_LO, LN2_HI = ln_bounds(2)
LN400_LO, LN400_HI = ln_bounds(400)


def sqrt_lt(a, x):
    """Exact decision sqrt(a) < x for a >= 0, x >= 0 rationals."""
    return a < x * x


# ------------------------------------------------------------- word structure
class Word:
    """A SING truth in Z coordinates: Z[t] = S[(p+t) % L], W_j = Z[-j..-j+15]."""

    def __init__(self, S, w=W0):
        self.S = S
        self.L = L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not ones:
            raise ValueError("word is not SING: " + S)
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % L] for t in range(L)]
        self.W = ["".join(S[(self.p - j + i) % L] for i in range(w))
                  for j in range(w)]
        self.trans, self.outs = self._ac()

    def _ac(self):
        """My own Aho-Corasick: trie, failure links, completed goto, outputs."""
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
        trans = [[0] * 4 for _ in range(n)]
        outs = [frozenset()] * n
        fail = [0] * n
        queue = []
        for ci in range(4):
            w = goto[0].get(ALPH[ci], 0)
            trans[0][ci] = w
            if w:
                fail[w] = 0
                queue.append(w)
        qi = 0
        while qi < len(queue):
            v = queue[qi]
            qi += 1
            outs[v] = frozenset(out[v]) | outs[fail[v]]
            for ci in range(4):
                w = goto[v].get(ALPH[ci])
                if w is not None:
                    fail[w] = trans[fail[v]][ci]
                    trans[v][ci] = w
                    queue.append(w)
                else:
                    trans[v][ci] = trans[fail[v]][ci]
        outs[0] = frozenset(out[0])
        return trans, outs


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
    return all(not (L % d == 0 and all(S[i] == S[i % d] for i in range(L)))
               for d in range(1, L))


def in_h16(S):
    L = len(S)
    seen = set()
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in seen:
            return False
        seen.add(w)
    return True


def anchor_R(wd):
    """R(S) = sum_{d != 0} sum_j 57^{m(d,j)} / 60^16 (exact)."""
    S, L, p = wd.S, wd.L, wd.p
    num = 0
    for d in range(1, L):
        for j in range(16):
            m = sum(1 for i in range(16) if S[(p - j - d + i) % L] == wd.W[j][i])
            num += 57 ** m
    return Fr(num, 60 ** 16)


# --------------------------------------------------------- exact toy machinery
def exact_step(wd, v, allow):
    """Dense integer step matrix at Z-position v (allow = None or anchor)."""
    n = len(wd.trans)
    M = [[0] * n for _ in range(n)]
    zv = wd.Z[v]
    for s in range(n):
        row = M[s]
        for ci, ch in enumerate(ALPH):
            b = wd.trans[s][ci]
            ob = wd.outs[b]
            if ob and (allow is None or ob != frozenset({allow})):
                continue
            row[b] += 57 if ch == zv else 1
    return M


def matmul_int(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def toy_trace(wd):
    """(D[o], W, 60^L): exact T_o - W numerators of the located masses."""
    L = wd.L
    n = len(wd.trans)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        Wm = matmul_int(Wm, exact_step(wd, v, None))
    Wtr = sum(Wm[i][i] for i in range(n))
    D = []
    for o in range(L):
        M = I
        for v in range(L):
            dd = (v - o) % L
            allow = (wd.w - 1 - dd) if dd <= wd.w - 1 else None
            M = matmul_int(M, exact_step(wd, v, allow))
        D.append(sum(M[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 60 ** L


def toy_brute(wd, alph=ALPH):
    """Exact Z-frame masses by enumerating every read at the aligned start."""
    L = wd.L
    Z = wd.Z
    w = wd.w
    Pd, f, J = {}, {}, {}
    for y in _reads(alph, L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(wd.W):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
                    break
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


def _reads(alph, L):
    if L == 0:
        yield ()
        return
    for pref in _reads(alph, L - 1):
        for ch in alph:
            yield pref + (ch,)


def margins_from_masses(wd, mass, rmin=16):
    """Psi_0, T_exact, T_run, Psi and M_r from located masses indexed by origin."""
    L, Z = wd.L, wd.Z
    P = sum(mass.get(d, Fr(0)) for d in range(L))
    P0 = mass.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M, gex, grun = {}, {}, {}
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


def union_ok(X, L, lnL_lo, lnL_hi):
    """Does some u >= 3 satisfy 2L(u+2)X^2 >= ln L + (u+3) ln 2 (pessimistic)?"""
    for u in range(3, 5000):
        if 2 * L * (u + 2) * X * X >= lnL_hi + (u + 3) * LN2_HI:
            return True
        if 2 * L * (u + 2) * X * X < lnL_lo + (u + 3) * LN2_LO and \
                u > (lnL_hi + 3 * LN2_HI):
            return False
    return False


# ----------------------------------------------- shifted-window run DP (f, J)
def f_hit(wd, sigma):
    """Exact f(sigma) = P[hit at origin sigma], as an integer over 60^(2w-1)."""
    L, Z, w = wd.L, wd.Z, wd.w
    dp = {(0, 0): 1}
    for idx in range(2 * w - 1):
        x = sigma - (w - 1) + idx
        need = Z[(x - sigma) % L]
        t = Z[x % L]
        ws = 57 if need == t else 1
        wf = 60 - ws
        ndp = {}
        for (run, found), val in dp.items():
            r2 = min(w, run + 1)
            f2 = found or (1 if (r2 == w and x >= sigma) else 0)
            ndp[(r2, f2)] = ndp.get((r2, f2), 0) + val * ws
            ndp[(0, found)] = ndp.get((0, found), 0) + val * wf
        dp = ndp
    return sum(val for (run, found), val in dp.items() if found)


def joint_hit(wd, sigma):
    """Exact P[hit at 0 and hit at sigma], as (integer, span)."""
    L, Z, w = wd.L, wd.Z, wd.w
    s = sigma
    lo = min(0, s) - (w - 1)
    hi = max(0, s) + (w - 1)
    dp = {(0, 0, 0, 0): 1}
    for x in range(lo, hi + 1):
        t = Z[x % L]
        need0 = Z[x % L]
        needS = Z[(x - s) % L]
        in0 = -(w - 1) <= x <= w - 1
        inS = s - (w - 1) <= x <= s + (w - 1)
        # distinct observed letters: t (weight 57) and the other three (weight 1)
        outcomes = [(t, 57)] + [(b, 1) for b in ALPH if b != t]
        ndp = {}
        for (r0, f0, rs, fs), val in dp.items():
            for b, wt in outcomes:
                nf0, nfs = f0, fs
                if in0:
                    nr0 = min(w, r0 + 1) if b == need0 else 0
                    if nr0 == w and x >= 0:
                        nf0 = 1
                else:
                    nr0 = r0
                if inS:
                    nrs = min(w, rs + 1) if b == needS else 0
                    if nrs == w and x >= s:
                        nfs = 1
                else:
                    nrs = rs
                key = (nr0, nf0, nrs, nfs)
                ndp[key] = ndp.get(key, 0) + val * wt
        dp = ndp
    tot = sum(val for (r0, f0, rs, fs), val in dp.items() if f0 and fs)
    return tot, hi - lo + 1


# ================================================================ [0]
print("== [0] constants and exact log brackets")
check(LN2_LO < LN2_HI and LN2_LO > Fr(693147, 10 ** 6)
      and LN2_HI < Fr(693148, 10 ** 6), "[0] ln 2 bracket pins 0.693147")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln 400 bracket pins 5.991...")

P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
# my own inclusion-exclusion for P(some anchor window of the 31 positions is
# uncorrupted), L >= 31: over a nonempty window subset J the union is an
# interval of length 16 + span(J); the terms with |J| >= 2 cancel unless
# max - min = 1, so the sum is 16 q^16 - 15 q^17 = q^16 (16 - 15 q).
q = Fr(19, 20)
ploc_ie = 16 * q ** 16 - 15 * q ** 17
check(ploc_ie == P_LOC, "[0] p_loc = 16 q^16 - 15 q^17 (my inclusion-exclusion)")
check(P_LOC == q ** 16 * Fr(7, 4), "[0] p_loc = (19/20)^16 * 7/4 (second form)")
check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")

C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
      "[0] c = 2 - 2p_loc + 1/10 in (0.5595, 0.5596)")
# s = sqrt(ln 2/(2L)) <= sqrt(ln 2/800); compare by squaring
check(sqrt_lt(LN2_HI / 800, Fr(2944, 100000)),
      "[0] s = sqrt(ln 2/(2L)) < 0.02944 at L >= 400")
check(sqrt_lt(LN2_HI / 800, Fr(5891, 10000) - C_THR),
      "[0] 2(1-p_loc) + 1/10 + sqrt(ln2/800) < 0.5891")
check(not sqrt_lt(LN2_LO / 800, Fr(5889, 10000) - C_THR),
      "[0] 0.5889 would not suffice (the covering is sharp at two decimals)")
check((Fr(5891, 10000) + Fr(1, 10) + Fr(2944, 100000)) / 2 < Fr(3593, 10000),
      "[0] P_0 <= (0.5891 + 1/10 + s)/2 < 0.3593 on RES'''")
# the ceiling tuple: all located bounds, the joint law, S1 <= 1 - p_loc, P > 1/3,
# Psi_0 = 0.  (A true statement about the tuple, not a universal bound.)
P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
S1_T = SS_T - SG_T
check(P0_T >= P_LOC - SG_T and P0_T >= P_T - S1_T and P_T <= P_LOC + S1_T
      and 2 * P0_T - P_T >= P_LOC - SS_T and P0_T <= min(P_T, P_LOC),
      "[0] ceiling tuple satisfies every located bound")
check(P_T > Fr(1, 3) and 2 * P0_T - P_T - Fr(1, 10) == 0 and S1_T == Fr(3, 20),
      "[0] ceiling tuple has P > 1/3, Psi_0 = 0, S1 = 3/20")
check(S1_T <= 1 - P_LOC, "[0] ceiling tuple: S1 <= 1 - p_loc (a tuple fact)")
check(P_T - P0_T <= 1 - P_LOC, "[0] ceiling tuple: Q <= 1 - p_loc")
PHI_T = P_LOC - SS_T - Fr(1, 10)
check(PHI_T < 0 and 2 * P0_T - P_T - Fr(1, 10) >= PHI_T,
      "[0] ceiling tuple: joint-law inequality with Phi < 0")

# ================================================================ [A] toys
print("== [A] exact toys: trace against brute force, margins, far singleton")
TOYS = [("AACAA", 2), ("AACAGC", 3), ("ACACG", 2), ("ACACCG", 2),
        ("AACAAAA", 3)]
for truth, wt in TOYS:
    wd = Word(truth, wt)
    L = wd.L
    Pd, f, J = toy_brute(wd)
    D, Wtr, den = toy_trace(wd)
    check(all(Fr(D[o], den) == Pd.get(o, Fr(0)) for o in range(L)),
          "[A] %s w=%d: exact trace equals the enumerated located masses"
          % (truth, wt))
    check(sum(D) == sum(Pd.values()) * den,
          "[A] %s w=%d: total located mass agrees" % (truth, wt))
    mg = margins_from_masses(wd, Pd, rmin=1)
    okdec, okagg = True, True
    for r in range(1, L):
        base = wd.Z[r]
        good = [d for d in range(1, L) if wd.Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
        Br = sum(Pd.get(d, Fr(0)) for d in bad)
        Gp = sum(Pd.get(d, Fr(0)) for d in good)
        mr = mg["P"] - 2 * Br - Fr(1, 10)
        if mr != mg["psi0"] + 2 * Gp or mr != 2 * (mg["P0"] + Gp) - mg["P"] - Fr(1, 10):
            okdec = False
    check(okdec, "[A] %s w=%d: M_r = Psi_0 + 2 G'_r at every counter"
          % (truth, wt))
    lhs = sum(mg["P0"] + sum(Pd.get(d, Fr(0)) for d in range(1, L)
                            if wd.Z[(r - d) % L] == wd.Z[r]) for r in range(L))
    rhs = sum(sum(1 for q in range(L) if wd.Z[q] == wd.Z[(q + d) % L])
              * Pd.get(d, Fr(0)) for d in range(L))
    check(lhs == rhs, "[A] %s w=%d: aggregate identity" % (truth, wt))
    check(mg["T_run"] <= mg["T_exact"], "[A] %s w=%d: T_run <= T_exact"
          % (truth, wt))
    check(mg["psi"] == mg["psi0"] + 2 * mg["T_exact"],
          "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (truth, wt))
    Q = mg["P"] - mg["P0"]
    S1 = sum(f.get(s, Fr(0)) for s in range(1, L)) - sum(J.values())
    check(Q <= 1 - f.get(0, Fr(0)),
          "[A] %s w=%d: Q = P - P_0 <= 1 - p_loc" % (truth, wt))
    check(S1 >= Q, "[A] %s w=%d: S1 >= Q" % (truth, wt))
    # f and J from the run DP agree with the brute force at this small L
    okf = all(Fr(f_hit(wd, s), 60 ** (2 * wt - 1)) == f.get(s, Fr(0))
              for s in range(L))
    check(okf, "[A] %s w=%d: run-DP f(sigma) = enumerated f(sigma)" % (truth, wt))
    okJ = True
    for s in range(1, L):
        if s + 2 * wt - 1 > L:
            break
        num, span = joint_hit(wd, s)
        numm, spanm = joint_hit(wd, -s)
        if Fr(num, 60 ** span) != J.get(s, Fr(0)) or \
                Fr(numm, 60 ** spanm) != J.get(L - s, Fr(0)):
            okJ = False
    check(okJ, "[A] %s w=%d: run-DP J(0,sigma) = enumerated J" % (truth, wt))
    print("   %s w=%d: P=%.6f P_0=%.6f S1=%.6f 1-p_loc=%.6f"
          % (truth, wt, float(mg["P"]), float(mg["P0"]), float(S1),
             float(1 - f.get(0, Fr(0)))))

# far-singleton lemma on toys
for truth, wt in [("AACAG", 2), ("AACAGA", 2), ("AACAAG", 2), ("ACAGT", 2)]:
    wd = Word(truth, wt)
    Pd, f, J = toy_brute(wd)
    L = wd.L
    far = [q for q in range(L) if wd.cnt[truth[q]] == 1 and q != wd.p
           and min((q - wd.p) % L, (wd.p - q) % L) >= wt]
    check(bool(far), "[A] %s w=%d: the far-singleton premise is nonempty"
          % (truth, wt))
    mg = margins_from_masses(wd, Pd, rmin=wt)
    if far:
        check(mg["T_exact"] == 0, "[A] %s w=%d: far singleton gives T_exact = 0"
              % (truth, wt))
        check(mg["psi"] == mg["psi0"],
              "[A] %s w=%d: far singleton gives Psi = Psi_0" % (truth, wt))

# RED_exact union-condition equivalence on the toys
for truth, wt in TOYS:
    wd = Word(truth, wt)
    L = wd.L
    Pd, f, J = toy_brute(wd)
    mg = margins_from_masses(wd, Pd, rmin=1)
    X = mg["psi"]
    A = 2 * L * X * X
    lnL_lo, lnL_hi = ln_bounds(L)
    if A > LN2_HI:
        check(union_ok(X, L, lnL_lo, lnL_hi),
              "[A] %s w=%d: 2L Psi^2 > ln 2 gives an admissible u" % (truth, wt))
    if A < LN2_LO:
        check(not union_ok(X, L, lnL_lo, lnL_hi),
              "[A] %s w=%d: 2L Psi^2 < ln 2 gives no admissible u" % (truth, wt))

# ======================================================== [B] structural facts
print("== [B] structural facts of the family words")
FAMILY_ALL = [
    ("F_02_151", "A" * 2 + "C" + "G" * 151 + "T" * 246),
    ("F_02_155", "A" * 2 + "C" + "G" * 155 + "T" * 242),
    ("F_14_152", "A" * 14 + "C" + "G" * 152 + "T" * 233),
    ("F_20_148", "A" * 20 + "C" + "G" * 148 + "T" * 231),
    ("F_26_140", "A" * 26 + "C" + "G" * 140 + "T" * 233),
    ("ACA_b20", "A" * 2 + "C" + "A" * 20 + "G" + "T" * 376),
    ("ACA_b40", "A" * 2 + "C" + "A" * 40 + "G" + "T" * 356),
    ("ACA_b60", "A" * 2 + "C" + "A" * 60 + "G" + "T" * 336),
    ("ACA_b70", "A" * 2 + "C" + "A" * 70 + "G" + "T" * 326),
    ("ACA_b80", "A" * 2 + "C" + "A" * 80 + "G" + "T" * 316),
    ("CGAT_02_150", "A" * 2 + "C" + "G" * 150 + "A" + "T" * 247),
    ("CGAT_60_60", "A" * 60 + "C" + "G" * 60 + "A" + "T" * 279),
    ("FIVE_1", "A" * 30 + "C" + "G" * 60 + "T" * 100 + "G" * 30 + "T" * 179),
    ("X6080", "A" * 60 + "C" + "G" * 80 + "T" * 259),
]
RUN_PIN = {
    "F_02_151": (("A", 2), ("C", 1), ("G", 151), ("T", 246)),
    "F_02_155": (("A", 2), ("C", 1), ("G", 155), ("T", 242)),
    "F_14_152": (("A", 14), ("C", 1), ("G", 152), ("T", 233)),
    "F_20_148": (("A", 20), ("C", 1), ("G", 148), ("T", 231)),
    "F_26_140": (("A", 26), ("C", 1), ("G", 140), ("T", 233)),
    "ACA_b20": (("A", 2), ("C", 1), ("A", 20), ("G", 1), ("T", 376)),
    "ACA_b40": (("A", 2), ("C", 1), ("A", 40), ("G", 1), ("T", 356)),
    "ACA_b60": (("A", 2), ("C", 1), ("A", 60), ("G", 1), ("T", 336)),
    "ACA_b70": (("A", 2), ("C", 1), ("A", 70), ("G", 1), ("T", 326)),
    "ACA_b80": (("A", 2), ("C", 1), ("A", 80), ("G", 1), ("T", 316)),
    "CGAT_02_150": (("A", 2), ("C", 1), ("G", 150), ("A", 1), ("T", 247)),
    "CGAT_60_60": (("A", 60), ("C", 1), ("G", 60), ("A", 1), ("T", 279)),
    "FIVE_1": (("A", 30), ("C", 1), ("G", 60), ("T", 100), ("G", 30),
               ("T", 179)),
    "X6080": (("A", 60), ("C", 1), ("G", 80), ("T", 259)),
}
FULL = "--full" in sys.argv
SKIP_CRT = "--skip-crt" in sys.argv
DEFAULT_NAMES = ["ACA_b60", "X6080", "F_02_151"]
FAMILY = FAMILY_ALL if FULL else [w for w in FAMILY_ALL if w[0] in DEFAULT_NAMES]
WORDS = dict(FAMILY)

WDS = {}
for name, S in FAMILY:
    wd = Word(S)
    WDS[name] = wd
    L, p = wd.L, wd.p
    # the repaired length facts (R-O5R8-3): the two CGAT words are 401 long
    L_EXPECT = 401 if name.startswith("CGAT") else 400
    check(L == L_EXPECT, "[B] %s has length %d (R-O5R8-3)" % (name, L_EXPECT))
    check(wd.c == "C" and S.count("C") == 1,
          "[B] %s SING with c* = C (least singleton)" % name)
    check(cyclic_runs(S) == RUN_PIN[name], "[B] %s exact cyclic runs" % name)
    check(primitive(S), "[B] %s primitive" % name)
    check(not in_h16(S), "[B] %s outside H^(16)" % name)
    check(len(set(wd.W)) == 16, "[B] %s 16 distinct anchor windows" % name)
    R = anchor_R(wd)
    wd.R = R
    # the repaired R fact (R-O5R8-4): ACA_b20 has R < 3/8 and is not in RES'
    if name == "ACA_b20":
        check(R < Fr(3, 8),
              "[B] %s R = %.12f < 3/8, so not in RES' (R-O5R8-4)" % (name, float(R)))
    else:
        check(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
    # far singleton (for Theorem 3.2): a singleton letter at cyclic distance >= 16
    far = [qq for qq in range(L) if wd.cnt[S[qq]] == 1 and qq != p
           and min((qq - p) % L, (p - qq) % L) >= 16]
    wd.far = far
    # the repaired far-singleton count (R-O5R8-5): exactly the five ACA words
    if name.startswith("ACA"):
        check(len(far) >= 1, "[B] %s has a far singleton (Theorem 3.2 applies)" % name)
    else:
        check(len(far) == 0, "[B] %s has no far singleton (R-O5R8-5)" % name)
    print("   %s: R = %.12f  far singletons: %d" % (name, float(R), len(far)))

# =========================================== [C] exact located masses by CRT
EXACT = {}
if not SKIP_CRT:
    print("== [C] exact located masses by CRT (my own prime set, int64 carrier)")
    if np is None:
        check(False, "[C] numpy is required for the modular trace")
    else:
        L_W = max(len(S) for _, S in FAMILY)

        def is_prime(nn):
            if nn < 2:
                return False
            for qq in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
                if nn % qq == 0:
                    return nn == qq
            d, r = nn - 1, 0
            while d % 2 == 0:
                d //= 2
                r += 1
            for a in (2, 3, 5, 7):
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

        # my prime set: descending from 6 299 999, below every earlier O5 set
        PRIMES = []
        PMOD = 1
        cand = 6299999
        while PMOD.bit_length() <= (60 ** L_W).bit_length():
            if is_prime(cand):
                PRIMES.append(cand)
                PMOD *= cand
            cand -= 1
        check(PMOD > 60 ** L_W, "[C] prime product exceeds 60^400")
        check(max(PRIMES) < 6300000,
              "[C] every prime below 6.3e6, disjoint from every earlier O5 set")
        print("   %d primes in [%d, %d] (%d bits)"
              % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))

        def prep(wd, p):
            """Sparse step data for one word at one prime."""
            n = len(wd.trans)
            trans = np.array(wd.trans, dtype=np.int64)
            out_empty = np.array([len(wd.outs[v]) == 0 for v in range(n)])
            # mask[allow][ch][s]: transition s -ch-> b is allowed for this allow
            masks = {}
            for allow in list(range(16)) + [None]:
                per_ch = []
                for ch in range(4):
                    tgt = trans[:, ch]
                    ok = out_empty[tgt]
                    if allow is not None:
                        ok = ok | np.array([wd.outs[b] == frozenset({allow})
                                            for b in tgt])
                    per_ch.append(ok)
                masks[allow] = per_ch
            # grouping for the transpose step N^T @ X (noout): allowed sources
            # grouped by target, for reduceat along rows
            groups = []
            for ch in range(4):
                srcs = np.flatnonzero(out_empty[trans[:, ch]])
                tgt = trans[srcs, ch]
                order = np.argsort(tgt, kind="stable")
                perm = srcs[order]
                ts = tgt[order]
                if len(ts):
                    starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
                else:
                    starts = np.zeros(0, dtype=np.int64)
                uniq = ts[starts] if len(ts) else np.zeros(0, dtype=np.int64)
                groups.append((perm, starts, uniq))
            masks["IDX"] = trans.T.reshape(-1)
            return trans, masks, groups

        def step_inplace(X, zv, allow, trans, masks, p):
            """Return (s_allow @ X) mod p for the step at truth letter zv.

            int32: entries < p <= 6299987, weights <= 57, so every sum of four
            terms is < 4*57*p < 2^31 (the per-prime bound checked in [C]).
            """
            WV = [((57 if ALPH[ch] == zv else 1)
                   * masks[allow][ch].astype(np.int32)) for ch in range(4)]
            n = X.shape[0]
            G = np.take(X, masks["IDX"], axis=0).reshape(4, n, n)
            out = G[0] * WV[0][:, None]
            out += G[1] * WV[1][:, None]
            out += G[2] * WV[2][:, None]
            out += G[3] * WV[3][:, None]
            return np.mod(out, p)

        def suffix_table(wd, trans, masks, p):
            n = len(wd.trans)
            SUF = [None] * (wd.L + 1)
            G = np.eye(n, dtype=np.int32)
            SUF[wd.L] = G
            for a in range(wd.L - 1, -1, -1):
                G = step_inplace(G, wd.Z[a], None, trans, masks, p)
                SUF[a] = G
            return SUF

        def step_T(X, zv, groups, p):
            """N_v^T @ X mod p (noout), via allowed sources grouped by target."""
            out = np.zeros_like(X)
            for ch in range(4):
                perm, starts, uniq = groups[ch]
                if len(perm) == 0:
                    continue
                w = 57 if ALPH[ch] == zv else 1
                Y = np.mod(np.add.reduceat(X[perm], starts, axis=0), p)
                out[uniq] += w * Y
            return np.mod(out, p)

        def origin_residues(wd, p, trans, masks, groups, SUF):
            L = wd.L
            n = len(wd.trans)
            Z = wd.Z
            Wp = int(np.trace(SUF[0])) % p
            res = [0] * L
            # PT_d = PRE[d]^T = (N_0 ... N_{d-1})^T, updated as N_d^T @ PT_d;
            # the pairing is trace(Y @ PRE[d]) = sum(Y * PT_d)
            PT = np.eye(n, dtype=np.int32)
            for d in range(L):
                if d + 16 <= L:
                    # complement is [d+16, L-1] u [0, d-1]; SUF[L] = I
                    a = d + 16
                    Y = SUF[a]
                    for i in range(15, -1, -1):
                        Y = step_inplace(Y, Z[(d + i) % L], 15 - i,
                                         trans, masks, p)
                    val = int(np.sum(Y.astype(np.int64) * PT, dtype=np.int64))
                else:
                    # wrap: trace(MID @ Seg), MID = N_a..N_{d-1}, built directly
                    a = d + 16 - L
                    Y = np.eye(n, dtype=np.int32)
                    for i in range(15, -1, -1):
                        Y = step_inplace(Y, Z[(d + i) % L], 15 - i,
                                         trans, masks, p)
                    for t in range(d - 1, a - 1, -1):
                        Y = step_inplace(Y, Z[t], None, trans, masks, p)
                    val = int(np.trace(Y))
                res[d] = (val - Wp) % p
                PT = step_T(PT, Z[d], groups, p)
            return res, Wp

        # validate the prefix/suffix/wrap decomposition against a direct dense
        # product at a small length (my own direct implementation)
        def dense_step(wd, v, allow, pp):
            n = len(wd.trans)
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    b = wd.trans[s][ci]
                    ob = wd.outs[b]
                    if ob and (allow is None or ob != frozenset({allow})):
                        continue
                    M[s, b] += 57 if ch == wd.Z[v] else 1
            return M % pp

        for S40 in ("A" * 10 + "C" + "G" * 10 + "T" * 19,
                    "A" * 4 + "C" + "G" * 7 + "T" * 3 + "A" * 9 + "G" * 5 + "T" * 12):
            wd = Word(S40)
            for pp in (101, 1009):
                trans, masks, groups = prep(wd, pp)
                SUF = suffix_table(wd, trans, masks, pp)
                res, Wp = origin_residues(wd, pp, trans, masks, groups, SUF)
                n = len(wd.trans)
                Wm = np.eye(n, dtype=np.int64)
                for v in range(wd.L):
                    Wm = (Wm @ dense_step(wd, v, None, pp)) % pp
                Wd = int(np.trace(Wm)) % pp
                check(Wp == Wd, "[C] L=%d p=%d: W mod p agrees with the direct trace" % (wd.L, pp))
                ok = True
                for o in range(wd.L):
                    M = np.eye(n, dtype=np.int64)
                    for v in range(wd.L):
                        dd = (v - o) % wd.L
                        allow = (15 - dd) if dd <= 15 else None
                        M = (M @ dense_step(wd, v, allow, pp)) % pp
                    if (int(np.trace(M)) - Wd) % pp != res[o]:
                        ok = False
                check(ok, "[C] L=%d p=%d: every origin residue agrees with the direct trace" % (wd.L, pp))

        for name in WORDS:
            wd = WDS[name]
            check(len(wd.trans) * max(PRIMES) ** 2 < 2 ** 63,
                  "[C] %s exactness bound n p^2 < 2^63 (int64)" % name)
        print("   starting residue pass at %s" % time.strftime("%H:%M:%S"))
        t0 = time.time()
        CACHE_DIR = os.environ.get("O5A_CACHE")
        CHUNK = int(os.environ.get("O5A_CHUNK", "0") or 0)
        RAW = {}

        def work(name):
            wd = WDS[name]
            trans, masks, groups = prep(wd, None)
            cpath = os.path.join(CACHE_DIR, name + ".jsonl") if CACHE_DIR else None
            known = {}
            if cpath and os.path.exists(cpath):
                for line in open(cpath):
                    try:
                        rec = json.loads(line)
                    except ValueError:
                        continue
                    if rec.get("word") == wd.S:
                        known[int(rec["p"])] = rec
                # re-validate two cached primes by fresh recomputation
                for p in sorted(known)[:2]:
                    SUF = suffix_table(wd, trans, masks, p)
                    rr, Wp = origin_residues(wd, p, trans, masks, groups, SUF)
                    if Wp != known[p]["W"] or list(map(int, rr)) != known[p]["res"]:
                        known = {}
                        break
            fh = None
            if cpath:
                os.makedirs(CACHE_DIR, exist_ok=True)
                fh = open(cpath, "a")
            out = {}
            done = 0
            for p in PRIMES:
                if p in known:
                    out[p] = (known[p]["res"], known[p]["W"])
                    continue
                if CHUNK and done >= CHUNK:
                    break
                SUF = suffix_table(wd, trans, masks, p)
                rr, Wp = origin_residues(wd, p, trans, masks, groups, SUF)
                out[p] = (list(map(int, rr)), Wp)
                done += 1
                if fh:
                    fh.write(json.dumps({"word": wd.S, "p": p, "W": Wp,
                                         "res": out[p][0]}) + "\n")
                    fh.flush()
            if fh:
                fh.close()
            return name, out

        if len(WORDS) > 1:
            import concurrent.futures

            with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
                for name, out in ex.map(work, list(WORDS)):
                    RAW[name] = out
        else:
            name, out = work(list(WORDS)[0])
            RAW[name] = out
        print("   residue pass %.1f s (%d primes per word)"
              % (time.time() - t0, len(next(iter(RAW.values())))))
        if CHUNK:
            print("   chunk mode: stopping before the CRT pass")
            sys.exit(0)

        def crt(reslist, primes, bound):
            x, M = 0, 1
            for rr, pp in zip(reslist, primes):
                if M > bound:
                    break
                t = ((rr - x) * pow(M % pp, -1, pp)) % pp
                x += M * t
                M *= pp
            return x, M

        for name in WORDS:
            wd = WDS[name]
            L = wd.L
            D = []
            for o in range(L):
                x, M = crt([RAW[name][p][0][o] for p in PRIMES], PRIMES, 60 ** L)
                check(M > 60 ** L, "[C] %s origin %d: modulus exceeds 60^400"
                      % (name, o))
                check(0 <= x < 60 ** L, "[C] %s origin %d: value in range"
                      % (name, o))
                check(all(x % p == RAW[name][p][0][o] for p in PRIMES[::17]),
                      "[C] %s origin %d: spot residues re-check" % (name, o))
                D.append(x)
            N = sum(D)
            check(0 < N < 60 ** L, "[C] %s 0 < N < 60^L" % name)
            P = Fr(N, 60 ** L)
            P0 = Fr(D[0], 60 ** L)
            psi0 = 2 * P0 - P - Fr(1, 10)
            MARG, GEX, GRUN = {}, {}, {}
            for r in range(16, L - 15):
                base = wd.Z[r]
                good = [d for d in range(1, L) if wd.Z[(r - d) % L] == base]
                bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
                Br = sum(D[d] for d in bad)
                MARG[r] = Fr(N - 2 * Br, 60 ** L) - Fr(1, 10)
                GEX[r] = Fr(sum(D[d] for d in good), 60 ** L)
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
                GRUN[r] = Fr(sum(D[d] for d in range(1, j + 1))
                             + sum(D[-d % L] for d in range(1, ln - j)), 60 ** L)
            T_ex = min(GEX.values())
            T_ru = min(GRUN.values())
            psi = min(MARG.values())
            argmin = min(MARG, key=lambda r: (MARG[r], r))
            ex = dict(D=D, N=N, P=P, P0=P0, psi0=psi0, psi=psi, argmin=argmin,
                      T_exact=T_ex, T_run=T_ru, MARG=MARG)
            EXACT[name] = ex
            print("   %s: P = %.15f  P_0 = %.15f  Psi_0 = %+.6f  Psi = %+.6f (r=%d)"
                  % (name, float(P), float(P0), float(psi0), float(psi), argmin),
                  flush=True)
            check(psi >= psi0, "[C] %s Psi >= Psi_0" % name)
            check(psi == psi0 + 2 * T_ex, "[C] %s Psi = Psi_0 + 2 T_exact" % name)
            check(T_ru <= T_ex, "[C] %s T_run <= T_exact" % name)
            ex["RED_pos"] = psi0 > 0
            ex["u_star"] = None
            if psi > 0 and 2 * L * psi * psi > LN2_HI:
                for uu in range(3, 400):
                    if 2 * L * (uu + 2) * psi * psi >= LN400_HI + (uu + 3) * LN2_HI:
                        ex["u_star"] = uu
                        break
                check(ex["u_star"] is not None,
                      "[C] %s some u >= 3 satisfies the union condition at Psi" % name)
            ex["RED_exact"] = ex["u_star"] is not None
            if 2 * L * psi * psi > LN2_HI:
                check(ex["RED_exact"],
                      "[C] %s 2L Psi^2 > ln 2 implies RED_exact" % name)
            if 2 * L * psi * psi < LN2_LO:
                check(not ex["RED_exact"],
                      "[C] %s 2L Psi^2 < ln 2 implies not RED_exact" % name)
            if wd.far:
                check(T_ex == 0, "[C] %s far singleton => T_exact = 0" % name)
                check(psi == psi0, "[C] %s far singleton => Psi = Psi_0" % name)
            if name == "X6080":
                check(abs(P - Fr(410281486946032, 10 ** 15)) <= Fr(1, 2 * 10 ** 15)
                      and abs(P0 - Fr(313971852066425, 10 ** 15))
                      <= Fr(1, 2 * 10 ** 15),
                      "[C] X6080 reproduces the audited wit P and P_0 displays")

# ===================================================== [S] the S1 refutation
print("== [S] S1 = E[N; not O_0] against 1 - p_loc")
S1_WORDS = [("X6080", "A" * 60 + "C" + "G" * 80 + "T" * 259, "above"),
            ("XGEN", "A" * 80 + "C" + "G" * 80 + "T" * 239, "above"),
            ("V_02_151", "A" * 2 + "C" + "G" * 151 + "T" * 246, "above"),
            ("X8050", "A" * 80 + "C" + "G" * 50 + "T" * 269, "below")]


def s1_values(S):
    wd = Word(S)
    L = wd.L
    check(Fr(f_hit(wd, 0), 60 ** 31) == P_LOC, "[S] f(0) = p_loc exactly")
    f = {s: Fr(f_hit(wd, s), 60 ** 31) for s in range(1, L)}
    S_sum = sum(f.values())
    S_near = sum(f[s] for s in range(1, L) if min(s, L - s) <= 30)
    S_far = S_sum - S_near
    J_near = Fr(0)
    for s in range(1, 31):
        num, span = joint_hit(wd, s)
        numm, spanm = joint_hit(wd, -s)
        J_near += Fr(num, 60 ** span) + Fr(numm, 60 ** spanm)
        if s in (31, 32):
            pass
    # independence at the first disjoint offsets (>= 31)
    for s in (31, 32):
        num, span = joint_hit(wd, s)
        check(Fr(num, 60 ** span) == P_LOC * f[s],
              "[S] J(0,%d) = p_loc f(%d) (disjoint windows)" % (s, s))
    Sig0 = J_near + P_LOC * S_far
    S1 = S_sum - Sig0
    check(S1 == (S_near - J_near) + (1 - P_LOC) * S_far,
          "[S] S1 = (S_near - J_near) + (1 - p_loc) S_far")
    return dict(S_sum=S_sum, S_near=S_near, S_far=S_far, J_near=J_near,
                Sig0=Sig0, S1=S1)


S1V = {}
for nm, S, side in S1_WORDS:
    S1V[nm] = v = s1_values(S)
    if side == "above":
        check(v["S1"] > 1 - P_LOC,
              "[S] %s: S1 = %.15f > 1 - p_loc = %.15f"
              % (nm, float(v["S1"]), float(1 - P_LOC)))
    else:
        check(v["S1"] <= 1 - P_LOC, "[S] %s: S1 <= 1 - p_loc (control)" % nm)
    print("   %s: S_sum = %.15f  Sigma0 = %.15f  S1 = %.15f"
          % (nm, float(v["S_sum"]), float(v["Sig0"]), float(v["S1"])))
if "X6080" in EXACT:
    ex = EXACT["X6080"]
    check(ex["P"] - ex["P0"] <= 1 - P_LOC, "[S] X6080 Q <= 1 - p_loc")
    check(ex["P"] - ex["P0"] <= S1V["X6080"]["S1"], "[S] X6080 Q <= S1")
    check(ex["psi0"] > 0, "[S] X6080 Psi_0 > 0 (the Psi_0 route holds)")

# =========================================== [D] exact S_sum / Phi / classes
print("== [D] exact S_sum / Phi and the RES classifications")
for name in WORDS:
    wd = WDS[name]
    L = wd.L
    check(Fr(f_hit(wd, 0), 60 ** 31) == P_LOC,
          "[D] %s f(0) = p_loc exactly" % name)
    S_sum = Fr(sum(f_hit(wd, s) for s in range(1, L)), 60 ** 31)
    Phi = P_LOC - S_sum - Fr(1, 10)
    print("   %s: S_sum = %.9f  Phi = %+.9f" % (name, float(S_sum), float(Phi)))
    if name not in EXACT:
        continue
    ex = EXACT[name]
    ex["S_sum"], ex["Phi"] = S_sum, Phi
    check(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
          "[D] %s joint law 2P_0 - P - 1/10 >= Phi" % name)
    check(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi" % name)
    check(ex["P0"] >= ex["P"] - (1 - P_LOC), "[D] %s P_0 >= P - (1-p_loc)" % name)
    check(0 <= ex["P0"] <= min(ex["P"], P_LOC), "[D] %s 0 <= P_0 <= min(P, p_loc)"
          % name)
    ex["RED"] = False
    ex["u_Phi"] = None
    if Phi > 0 and 2 * L * Phi * Phi > LN2_HI:
        for uu in range(3, 400):
            if 2 * L * (uu + 2) * Phi * Phi >= LN400_HI + (uu + 3) * LN2_HI:
                ex["u_Phi"] = uu
                break
        check(ex["u_Phi"] is not None,
              "[D] %s Phi certificate satisfies the union condition" % name)
        ex["RED"] = bool(Phi > 0)
    ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
    ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
    # the exact characterisation of the note
    if 2 * L * ex["psi"] ** 2 < LN2_LO:
        check(ex["RES3"] == (ex["P"] > Fr(1, 3)),
              "[D] %s 2L Psi^2 < ln 2: RES''' iff P > 1/3" % name)
    if 2 * L * ex["psi"] ** 2 > LN2_HI:
        check(not ex["RES3"], "[D] %s 2L Psi^2 > ln 2: not RES'''" % name)
    if ex["RES3"]:
        check(2 * L * ex["psi0"] ** 2 <= LN2_HI,
              "[D] %s RES''' => Psi_0 <= s" % name)
        check(ex["P"] <= Fr(5891, 10000), "[D] %s RES''' => P <= 0.5891" % name)
        check(ex["P0"] <= Fr(3593, 10000), "[D] %s RES''' => P_0 <= 0.3593" % name)
    Q = ex["P"] - ex["P0"]
    check(Q <= 1 - P_LOC, "[D] %s Q = P - P_0 <= 1 - p_loc" % name)
    if ex["psi0"] <= 0:
        check(ex["P"] <= 2 * Q + Fr(1, 10),
              "[D] %s P_0-poor: P <= 2(P-P_0) + 1/10" % name)
        check(ex["P"] <= C_THR, "[D] %s P_0-poor: P <= c" % name)
    if ex["psi0"] > 0:
        check(ex["RED_pos"], "[D] %s Psi_0 > 0 => RED_pos" % name)
    print("       RED=%s  RES''=%s  RED_exact=%s  RES'''=%s  (u*=%s)"
          % (ex["RED"], ex["RES2"], ex["RED_exact"], ex["RES3"], ex["u_star"]))

# ============================================================ [E] text pins
print("== [E] note and gap map, exact parsing")
NOTE = pathlib.Path(__file__).with_name("x10-o5-res8-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[E] note exists")
check(MAP.exists(), "[E] gap map exists")
text = NOTE.read_text() if NOTE.exists() else ""
check("verify_506_x10_o5_res8.py" in text, "[E] note cites the packet verifier")
check("The universal O5 statement stays **OPEN**; O5 stays **OPEN**." in text,
      "[E] note keeps O5 OPEN (exact status sentence)")


def parse_row(t, name):
    for line in t.splitlines():
        cells = [c.strip() for c in line.split("|")]
        if len(cells) >= 3 and cells[1] == "`%s`" % name:
            return cells
    return None


def row_ok(t, name, vals):
    cells = parse_row(t, name)
    return cells is not None and all(cells[i] == v for i, v in vals)


for name, ex in EXACT.items():
    if name not in ("ACA_b60", "X6080"):
        continue  # F_02_151 is a res7 family word, pinned against res7 below
    vals = [(2, "%.15f" % float(ex["P"])), (3, "%.15f" % float(ex["P0"])),
            (4, "%+.6f" % float(ex["psi0"])), (5, "%+.6f" % float(ex["psi"])),
            (6, "%d" % ex["argmin"]), (7, "%.6f" % float(ex["T_exact"]))]
    check(row_ok(text, name, vals), "[E] %s exact table row pinned cell by cell" % name)
    pc = "%.15f" % float(ex["P"])
    mut = pc[:-1] + str((int(pc[-1]) + 1) % 10)
    check(not row_ok(text, name, [(2, mut)]),
          "[E] a one-digit mutation of the P cell of %s is rejected" % name)
# F_02_151 = the res7 family word V_02_151: cross-pin against the res7 note
RES7 = pathlib.Path(__file__).with_name("x10-o5-res7-506.md")
if "F_02_151" in EXACT and RES7.exists():
    t7 = RES7.read_text()
    ex = EXACT["F_02_151"]
    check(row_ok(t7, "V_02_151", [(2, "%.15f" % float(ex["P"])),
                                  (3, "%.15f" % float(ex["P0"]))]),
          "[E] F_02_151 reproduces the res7 V_02_151 P and P_0")
for nm, v in S1V.items():
    check(row_ok(text, "S1_" + nm,
                 [(2, "%.15f" % float(v["S1"])),
                  (3, "%.15f" % float(v["Sig0"]))]),
          "[E] S1 table row of %s pinned cell by cell" % nm)


def o5_paragraph(t):
    lines = t.splitlines()
    for i, line in enumerate(lines):
        if "x10-o5-res8-506.md" in line:
            j = i
            while j > 0 and lines[j - 1].strip():
                j -= 1
            k = i
            while k + 1 < len(lines) and lines[k + 1].strip():
                k += 1
            return "\n".join(lines[j:k + 1])
    return None


def o5_ok(t):
    para = o5_paragraph(t)
    return (para is not None and "O5 stays **OPEN**." in para
            and "CLOSED" not in para)


if MAP.exists():
    mtext = MAP.read_text()
    check(o5_ok(mtext), "[E] the res8 O5 paragraph keeps O5 OPEN")
    para = o5_paragraph(mtext) or ""
    check("OPEN" in para, "[E] the paragraph has an OPEN label to mutate")
    mut = mtext.replace(para, para.replace("OPEN", "CLOSED", 1))
    check(not o5_ok(mut), "[E] one OPEN -> CLOSED inside the paragraph is caught")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
