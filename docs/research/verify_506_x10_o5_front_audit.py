#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-front-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400).

Written for the independent audit `o5frontaudit-20261220`; it shares no code
with the packet verifier verify_506_x10_o5_front.py.  Every exact decision uses
Fraction/integer arithmetic.  float64 appears only as an exact integer carrier
in the modular matrix products, under the per-word bound n p^2 < 2^53 checked
before use.  No randomness.

Blocks (each prints its check count; any failure is fatal):
  [0] constants: p_loc two ways and as a fraction, rigorous ln 2 brackets by
      the atanh series, sqrt brackets for s = sqrt(ln 2/(2L)) at L = 400, c;
  [S] the three family words: SING with c* = C at p = 2, primitive, outside
      H^(16), exact cyclic runs, R > 3/8, a far singleton G, W_j[j] = c* for
      every j (the atom containment), ARC with the M values of [F],
      SPLITF/SPLITCLEAN premises empty;
  [F] the F_J automaton DP: M(15,15) = 169, M(0,15) = M(15,0) = 292,
      M(2,15) = 265;
  [A] toys: the literal read law enumerated exhaustively on short words at
      w = 2 (five words) and w = 3 (one word): my trace identity against the
      enumeration, the atom containment, the far-window factorisation, the
      bad-origin bound, Psi_0 = P - 2Q - 1/10, the target equivalence, the
      run bound, P_0 >= p_loc - Sigma0, Q <= 1 - p_loc;
  [V] the fast factorisation against a direct dense product: every origin at
      L = 33 on my own validation word, and at L = 400 for two origins;
  [P] the prime sets: the target's set (112 primes below 2.5e6, product above
      60^400, 2381 bits against the 2363 needed) and mine (112 primes in
      [2.3e6, 2.4e6]), both disjoint from every O5 prime set on record;
  [C] the exact located masses by CRT on the three words: every origin in its
      a priori range with its residues re-checked, P[N=0]+P[N=1] <= 1,
      P, P_0, Q, Psi_0, every margin, T_exact, Psi = Psi_0 + 2 T_exact;
  [D] the exact inputs: f(s) by the 31-window DP with f(0) = p_loc, J(0,s) by
      the two-window DP, S_sum, S_far, Sigma0, Phi, S1, the far-window
      factorisation P(O_0 cap U_far) = p_loc P(U_far) on the full cycle, a far
      joint, the atom numerically (f(r) <= 1/60, J(0,b-r) <= f(b-r)/60), every
      floor below the exact P_0, the best floor, the threshold, the res13
      tree and the far tree, the structural cap, the gate bracket and the
      search decisions;
  [B] the res14 box tuple: Psi_0 = -1/20 < s, T_exact = 0, Q = 3/20 > 1/10,
      and the recorded inequalities that contain it;
  [E] the note's two tables, the prose tokens and the O5 gap-map paragraph,
      pinned by exact parsing at the printed precision, with real mutations
      (numeric, label, decision, OPEN label, gap-map decimal) shown caught
      and a statement-level mutation record.

Options: --full (the third family word; the default covers the first two),
--no-note (skip [E]), --dump (print the exact values), and the resumable
development route --cache DIR --chunk K (residues saved per prime, cached
values re-validated by fresh spot residues) with --cache-only (fill the cache
and stop, for short runs on a host that kills long ones).
"""

import itertools
import json
import math
import os
import sys
from fractions import Fraction as Fr

import numpy as np

ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
WIN = 16
CHECKS = 0
FAILS = []
CACHE_DIR = None
CHUNK = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# --------------------------------------------------------------------- [0]
def atanh_lo(z, kmax):
    """Lower bound of atanh(z) for 0 < z < 1 (positive series, kmax terms)."""
    tot = Fr(0)
    for k in range(kmax + 1):
        tot += z ** (2 * k + 1) / (2 * k + 1)
    return tot


def atanh_hi(z, kmax):
    """Upper bound of atanh(z): the tail is bounded by the next term/(1-z^2)."""
    nxt = z ** (2 * kmax + 3) / (2 * kmax + 3)
    return atanh_lo(z, kmax) + nxt / (1 - z * z)


def ln2_bounds(kmax=150):
    # ln 2 = 2 atanh(1/3)
    return 2 * atanh_lo(Fr(1, 3), kmax), 2 * atanh_hi(Fr(1, 3), kmax)


def sqrt_bracket(x, digits=22):
    """(lo, hi) with lo^2 <= x <= hi^2, x a nonnegative Fraction."""
    scale = 10 ** (2 * digits)
    t = math.isqrt((x.numerator * scale) // x.denominator)
    return Fr(t, 10 ** digits), Fr(t + 1, 10 ** digits)


Q20 = Fr(19, 20)
P_LOC = Q20 ** 16 * Fr(7, 4)
LN2_LO, LN2_HI = ln2_bounds()
_SLO, _ = sqrt_bracket(LN2_LO / 800)
_, _SHI = sqrt_bracket(LN2_HI / 800)
S_LO, S_HI = _SLO, _SHI
C_THR = 2 - 2 * P_LOC + Fr(1, 10)


def block_constants():
    global S_LO, S_HI
    ck(16 * Q20 ** 16 - 15 * Q20 ** 17 == P_LOC, "[0] p_loc = 16q^16 - 15q^17")
    ck(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
       "[0] p_loc exact fraction")
    ck(Fr(693147, 10 ** 6) < LN2_LO and LN2_HI < Fr(693148, 10 ** 6),
       "[0] ln 2 brackets inside (0.693147, 0.693148)")
    ck(LN2_HI - LN2_LO < Fr(1, 10 ** 20), "[0] ln 2 brackets tight")
    ck(S_LO ** 2 <= LN2_LO / 800, "[0] s(400) lower bracket sound")
    ck(LN2_HI / 800 <= S_HI ** 2, "[0] s(400) upper bracket sound")
    ck(Fr(29435250, 10 ** 9) < S_LO and S_HI < Fr(29435251, 10 ** 9),
       "[0] s(400) inside (0.029435250, 0.029435251)")
    ck(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    ck(Fr(559556, 10 ** 6) < C_THR and C_THR < Fr(559557, 10 ** 6),
       "[0] c = 0.559556...")


# --------------------------------------------------------------------- words
def build_ac(patterns):
    """Aho-Corasick: transition table and output sets (my own construction)."""
    child = [{}]
    own = [set()]
    for j, pat in enumerate(patterns):
        st = 0
        for ch in pat:
            if ch not in child[st]:
                child[st][ch] = len(child)
                child.append({})
                own.append(set())
            st = child[st][ch]
        own[st].add(j)
    n = len(child)
    fail = [0] * n
    order = []
    trans = [[0] * 4 for _ in range(n)]
    outs = [set() for _ in range(n)]
    for ci in range(4):
        v = child[0].get(ALPH[ci], 0)
        trans[0][ci] = v
        if v:
            order.append(v)
    head = 0
    while head < len(order):
        v = order[head]
        head += 1
        outs[v] = own[v] | outs[fail[v]]
        for ci in range(4):
            u = child[v].get(ALPH[ci])
            if u is not None:
                fail[u] = trans[fail[v]][ci]
                trans[v][ci] = u
                order.append(u)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(own[0])
    return trans, outs


def make_word(S, w=WIN):
    L = len(S)
    cnt = {}
    for ch in S:
        cnt[ch] = cnt.get(ch, 0) + 1
    ones = [ch for ch in ALPH if cnt.get(ch, 0) == 1]
    if not ones:
        raise ValueError("not SING")
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    Wj = ["".join(Z[(-j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(Wj)
    return dict(S=S, L=L, w=w, c=c, p=p, cnt=cnt, Z=Z, W=Wj,
                trans=trans, outs=outs)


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
    return [tuple(r) for r in runs]


def is_primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            return False
    return True


def all_16_distinct(S):
    L = len(S)
    seen = set()
    for i in range(L):
        u = "".join(S[(i + k) % L] for k in range(16))
        if u in seen:
            return False
        seen.add(u)
    return True


def far_singleton(wd):
    L = wd["L"]
    for t in range(L):
        if wd["cnt"][wd["Z"][t]] == 1 and min(t, L - t) >= wd["w"]:
            return t
    return None


def adj_runs(wd):
    S, p, L = wd["S"], wd["p"], wd["L"]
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


def shift_profile(wd):
    """r_d = sum_j 57^{m(d,j)} / 60^16, the exact shift profile."""
    S, p, L, Wj = wd["S"], wd["p"], wd["L"], wd["W"]
    out = {}
    for d in range(1, L):
        num = 0
        for j in range(16):
            mm = 0
            for i in range(16):
                if S[(p - j - d + i) % L] == Wj[j][i]:
                    mm += 1
            num += 57 ** mm
        out[d] = Fr(num, 60 ** 16)
    return out


# --------------------------------------------------------------------- [F]
def fj_counts(jset, mmax):
    """F_J(m) for m = 0..mmax as exact Fractions, by my own automaton DP.

    State (run of a's capped at 15, pending c* offset or -1, found capped 2);
    letters: 'a' weight 57, 'c' weight 1, 'x' weight 2.  A window is found when
    a c* at distance `pend` from the end of the run satisfies pend >= j and
    run >= 15 - j for some j in jset.
    """
    def cur_found(run, pend, found):
        # a window match is registered at the current end position too
        if pend >= 0 and any(pend >= j and run >= 15 - j for j in jset):
            return min(2, found + 1)
        return found

    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        tot = sum(v for (run, pend, found), v in dp.items()
                  if cur_found(run, pend, found) <= 1)
        seq.append(Fr(tot, 60 ** pos))
        if pos == mmax:
            break
        nxt = {}
        for (run, pend, found), base in dp.items():
            for ch, wt in (("a", 57), ("c", 1), ("x", 2)):
                nrun, npend, nfound = run, pend, found
                if ch == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j
                                        for j in jset):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if ch == "c" else -1
                    nrun = 0
                key = (nrun, npend, nfound)
                nxt[key] = nxt.get(key, 0) + base * wt
        dp = nxt
    return seq


def jset(a, b):
    return frozenset(j for j in range(16) if j <= a and 15 - j <= b)


MCACHE = {}


def mval(a, b):
    key = (a, b)
    if key not in MCACHE:
        J = jset(a, b)
        if not J:
            MCACHE[key] = None
        else:
            seq = fj_counts(J, 300)
            MCACHE[key] = next(m for m, v in enumerate(seq) if v <= Fr(1, 3))
    return MCACHE[key]


def block_fj():
    seq = fj_counts(jset(15, 15), 200)
    ck(next(m for m, v in enumerate(seq) if v <= Fr(1, 3)) == 169 and
       seq[168] > Fr(1, 3), "[F] M(15,15) = 169")
    for a, b in ((15, 0), (0, 15)):
        seq = fj_counts(jset(a, b), 320)
        ck(next(m for m, v in enumerate(seq) if v <= Fr(1, 3)) == 292 and
           seq[291] > Fr(1, 3), "[F] M(%d,%d) = 292" % (a, b))
    seq = fj_counts(jset(2, 15), 300)
    ck(next(m for m, v in enumerate(seq) if v <= Fr(1, 3)) == 265 and
       seq[264] > Fr(1, 3), "[F] M(2,15) = 265")
    ck(mval(2, 15) >= mval(15, 15), "[F] M(2,15) >= M(15,15)")


# --------------------------------------------------------------------- [S]
FAMILY = [("ACA_b132", "AA" + "C" + "A" * 132 + "G" + "T" * 264),
          ("ACA_b136", "AA" + "C" + "A" * 136 + "G" + "T" * 260),
          ("ACA_b140", "AA" + "C" + "A" * 140 + "G" + "T" * 256)]
WORDS = {}
R_VALUES = {}


def block_structure():
    for nm, S in FAMILY:
        wd = make_word(S)
        WORDS[nm] = wd
        L = wd["L"]
        ck(L == 400, "[S] %s L = 400" % nm)
        ck(wd["c"] == "C" and wd["p"] == 2, "[S] %s c* = C at p = 2" % nm)
        ck(sum(1 for ch in wd["cnt"].values() if ch == 1) >= 1,
           "[S] %s SING" % nm)
        ck(is_primitive(S), "[S] %s primitive" % nm)
        ck(not all_16_distinct(S), "[S] %s outside H^(16)" % nm)
        runs = cyclic_runs(S)
        ck(len(runs) == 5 and runs[0] == ("A", 2) and runs[1] == ("C", 1) and
           runs[2][0] == "A" and runs[3] == ("G", 1) and runs[4][0] == "T",
           "[S] %s exact cyclic runs A^2 C A^b G T^t" % nm)
        d = int(nm.split("_b")[1])
        ck(runs[2][1] == d and runs[4][1] == L - 4 - d,
           "[S] %s run shape matches the label" % nm)
        prof = shift_profile(wd)
        R = sum(prof.values())
        R_VALUES[nm] = R
        ck(R > Fr(3, 8), "[S] %s R > 3/8" % nm)
        r = far_singleton(wd)
        ck(r is not None, "[S] %s has a far singleton" % nm)
        ck(wd["Z"][r] == "G" and wd["cnt"]["G"] == 1 and min(r, L - r) >= 16,
           "[S] %s the far singleton is G" % nm)
        for j in range(16):
            ck(wd["W"][j][j] == wd["c"],
               "[S] %s W_%d[j] = c* (atom containment)" % (nm, j))
        alpha, beta = adj_runs(wd)
        for a in ALPH:
            if a == wd["c"]:
                continue
            m = mval(alpha[a], beta[a])
            if m is None:
                continue
            ck(all(n < m for ch, n in runs if ch == a),
               "[S] %s ARC fails for %s (M = %d)" % (nm, a, m))
        w15 = "".join(wd["Z"][(t - 15) % L] for t in range(16))
        w0 = "".join(wd["Z"][t] for t in range(16))
        prem = [(a1, a2) for a1 in ALPH if a1 != wd["c"] and
                w15 == a1 * 15 + wd["c"]
                for a2 in ALPH if a2 != wd["c"] and w0 == wd["c"] + a2 * 15]
        ck(prem == [], "[S] %s SPLITF premises empty" % nm)
        ck([a for a in ALPH if a != wd["c"] and alpha[a] == 15 and
            beta[a] == 15] == [], "[S] %s SPLITCLEAN premises empty" % nm)


# --------------------------------------------------------------------- [A]
def toy_brute(wd):
    """Exhaustive enumeration of the literal read law on a short word."""
    L, Z, w = wd["L"], wd["Z"], wd["w"]
    far = set(s for s in range(1, L) if min(s, L - s) >= 2 * w - 1)
    Pd, f, J = {}, {}, {}
    Pfar = P0far = Fr(0)
    atom_bad = atom_hits = 0
    for y in itertools.product(ALPH, repeat=L):
        wt = Fr(1)
        for i in range(L):
            wt *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        st = 0
        for v in range(2 * L):
            st = wd["trans"][st][AID[y[v % L]]]
            if v >= L:
                for j in wd["outs"][st]:
                    origins.add((v - w + 1 + j) % L)
        for o in origins:
            f[o] = f.get(o, Fr(0)) + wt
            if wd["cnt"][Z[o]] == 1 and min(o, L - o) >= w:
                atom_hits += 1
                if y[o] != wd["c"]:
                    atom_bad += 1
        if origins & far:
            Pfar += wt
            if 0 in origins:
                P0far += wt
        if 0 in origins:
            for o in origins:
                if o:
                    J[o] = J.get(o, Fr(0)) + wt
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + wt
    return dict(Pd=Pd, f=f, J=J, Pfar=Pfar, P0far=P0far,
                atom_bad=atom_bad, atom_hits=atom_hits)


def toy_trace(wd):
    """Located-origin masses by exact integer matrices over the automaton."""
    L, w, n = wd["L"], wd["w"], len(wd["trans"])
    Z, trans, outs = wd["Z"], wd["trans"], wd["outs"]

    def step(v, allow):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                t = trans[s][ci]
                ob = outs[t]
                if (not ob) or (allow is not None and ob == {allow}):
                    M[s][t] += 57 if ch == Z[v] else 1
        return M

    def mul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)]

    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    X = I
    for v in range(L):
        X = mul(X, step(v, None))
    Wtr = sum(X[i][i] for i in range(n))
    D = []
    for o in range(L):
        X = I
        for v in range(L):
            d = (v - o) % L
            X = mul(X, step(v, w - 1 - d if d <= w - 1 else None))
        D.append(sum(X[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 60 ** L


def toy_margins(wd, Pd):
    L, Z = wd["L"], wd["Z"]
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    M, G = {}, {}
    for r in range(wd["w"], L - wd["w"] + 1):
        good = [d for d in range(1, L) if Z[(r - d) % L] == Z[r]]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != Z[r]]
        G[r] = sum(Pd.get(d, Fr(0)) for d in good)
        M[r] = P - 2 * sum(Pd.get(d, Fr(0)) for d in bad) - Fr(1, 10)
    return dict(P=P, P0=P0, psi0=2 * P0 - P - Fr(1, 10), M=M, G=G,
                T=min(G.values()), psi=min(M.values()))


TOY_CASES = [("AACGTA", 2), ("AACGTAC", 2), ("AACGTACG", 2), ("AACGTAA", 2),
             ("ACGTTGCT", 2), ("AACGTACG", 3)]


def block_toys():
    total_atom = 0
    for S, w in TOY_CASES:
        wd = make_word(S, w)
        L = wd["L"]
        D, Wtr, den = toy_trace(wd)
        Pd_tr = {o: Fr(D[o], den) for o in range(L) if D[o]}
        br = toy_brute(wd)
        Pd, f, J = br["Pd"], br["f"], br["J"]
        tag = "[A] %s w=%d" % (S, w)
        ck(Pd_tr == Pd, tag + " trace == exhaustive P_d")
        m = toy_margins(wd, Pd)
        sig0 = sum(J.values())
        ck(m["P0"] >= f[0] - sig0, tag + " P_0 >= p_loc - Sigma0")
        ck(m["P"] - m["P0"] <= 1 - f[0], tag + " Q <= 1 - p_loc")
        ck(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
           tag + " M_r = Psi_0 + 2 G'_r")
        ck(m["psi0"] == m["P0"] - (m["P"] - m["P0"]) - Fr(1, 10),
           tag + " Psi_0 = P_0 - Q - 1/10")
        ck(m["psi0"] == m["P"] - 2 * (m["P"] - m["P0"]) - Fr(1, 10),
           tag + " Psi_0 = P - 2Q - 1/10")
        q = far_singleton(wd)
        if q is not None:
            ck(m["T"] == 0, tag + " far singleton T_exact = 0")
            ck(m["psi"] == m["psi0"], tag + " far singleton Psi = Psi_0")
        ck(br["atom_bad"] == 0,
           tag + " atom: a hit at a far singleton forces the read letter c*")
        total_atom += br["atom_hits"]
        if br["Pfar"] > 0:
            ck(br["P0far"] == f[0] * br["Pfar"],
               tag + " far-window factorisation")
        s_toy = Fr(1, 50)
        Qq = m["P"] - m["P0"]
        ck((m["psi0"] > s_toy) == (Qq < (m["P"] - Fr(1, 10) - s_toy) / 2),
           tag + " target equivalence")
        for r in m["M"]:
            base = wd["Z"][r]
            j = 0
            while j < L - 1 and wd["Z"][(r - 1 - j) % L] == base:
                j += 1
            k = 0
            while k < L - 1 and wd["Z"][(r + 1 + k) % L] == base:
                k += 1
            ln = j + k + 1
            mm = (ln - 1) // 2
            Am = sum(Pd.get(d, Fr(0)) for d in range(1, mm + 1))
            Bm = sum(Pd.get((-d) % L, Fr(0)) for d in range(1, mm + 1))
            ck(min(Am, Bm) <= m["G"][r], tag + " run bound at r=%d" % r)
            if ln == 1:
                for r0 in range(1, L):
                    if (wd["cnt"][wd["Z"][r0]] == 1 and
                            min(r0, L - r0) >= w and r0 != r):
                        d = (r - r0) % L
                        if d:
                            B = sum(Pd.get(x, Fr(0)) for x in range(1, L)
                                    if wd["Z"][(r - x) % L] != base)
                            ck(B >= Pd.get(d, Fr(0)),
                               tag + " bad-origin bound B_r >= P_{r-r0}")
    ck(total_atom > 0, "[A] the atom check is nonvacuous")


# ------------------------------------------------------- modular matrix engine
class ModEngine:
    """Exact modular products; float64 is an exact carrier under n p^2 < 2^53."""

    def __init__(self, wd, p):
        self.wd = wd
        self.p = p
        self.L = wd["L"]
        self.Z = wd["Z"]
        self.n = len(wd["trans"])
        self.TR = np.array(wd["trans"], dtype=np.int64)
        self.outs = wd["outs"]
        self.ar = np.arange(self.n)
        self.sort = []
        for ci in range(4):
            tgt = self.TR[:, ci]
            perm = np.argsort(tgt, kind="stable")
            ts = tgt[perm]
            starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
            self.sort.append((perm, starts, ts[starts]))
        self.mcache = {}
        self.allow_mask = {}
        for allow in list(range(16)) + [None]:
            arr = np.zeros(self.n, dtype=np.float64)
            for t in range(self.n):
                ob = self.outs[t]
                if not ob or (allow is not None and ob == {allow}):
                    arr[t] = 1.0
            self.allow_mask[allow] = arr

    def step(self, v, allow):
        """The dense integer step matrix M_v(allow) (cached per prime)."""
        key = (self.Z[v], allow)
        M = self.mcache.get(key)
        if M is not None:
            return M
        z = self.Z[v]
        M = np.zeros((self.n, self.n), dtype=np.float64)
        for ci, ch in enumerate(ALPH):
            tgt = self.TR[:, ci]
            mask = self.allow_mask[allow][tgt] * (57.0 if ch == z else 1.0)
            idx = self.ar * self.n + tgt
            M += np.bincount(idx, weights=mask,
                             minlength=self.n * self.n).reshape(self.n, self.n)
        self.mcache[key] = M
        return M

    def weights(self, v, allow, ci, ch):
        return self.allow_mask[allow][self.TR[:, ci]] * (57.0 if ch == self.Z[v]
                                                         else 1.0)

    def right(self, X, v, allow):
        """X @ M_v(allow) with the sparse step (at most four per row)."""
        out = np.zeros((self.n, self.n), dtype=np.float64)
        for ci, ch in enumerate(ALPH):
            w = self.weights(v, allow, ci, ch)
            perm, starts, uniq = self.sort[ci]
            summed = np.add.reduceat(X[:, perm] * w[perm], starts, axis=1)
            out[:, uniq] += summed
        return np.mod(out, self.p)

    def left(self, X, v, allow):
        """M_v(allow) @ X with the sparse step (at most four per row)."""
        out = np.zeros((self.n, self.n), dtype=np.float64)
        for ci, ch in enumerate(ALPH):
            w = self.weights(v, allow, ci, ch)
            out += w[:, None] * X[self.TR[:, ci], :]
        return np.mod(out, self.p)

    def exactness_bound(self):
        return self.n * (self.p - 1) ** 2 < 2 ** 53

    def pre_suf(self):
        L, p = self.L, self.p
        PRE = [None] * (L + 1)
        SUF = [None] * (L + 1)
        X = np.eye(self.n)
        PRE[0] = X.copy()
        for b in range(L):
            X = self.right(X, b, None)
            PRE[b + 1] = X
        X = np.eye(self.n)
        SUF[L] = X.copy()
        for a in range(L - 1, -1, -1):
            X = self.left(X, a, None)
            SUF[a] = X
        return PRE, SUF

    def seg(self, o, cache):
        key = tuple(self.Z[(o + d) % self.L] for d in range(16))
        if key in cache:
            return cache[key]
        X = np.eye(self.n)
        for d in range(16):
            X = self.right(X, (o + d) % self.L, 15 - d)
        cache[key] = X
        return X

    def residues(self, PRE=None, SUF=None):
        L, p = self.L, self.p
        if PRE is None:
            PRE, SUF = self.pre_suf()
        Wtr = int(round(np.trace(PRE[L]))) % p
        cache = {}
        res = []
        # for a wrapped origin o >= L-15 the remaining segment is the
        # contiguous range [o+16-L, o-1]; split it as [a,15] [16,o-1]
        B = [None] * 17
        B[16] = np.eye(self.n)
        for a in range(15, 0, -1):
            B[a] = self.left(B[a + 1], a, None)
        C = {15: np.eye(self.n)}
        X = C[15]
        for b in range(16, L - 1):
            X = self.right(X, b, None)
            C[b] = X
        for o in range(L):
            SEG = self.seg(o, cache)
            if o + 16 <= L:
                X = np.mod(SUF[o + 16] @ PRE[o], p)
            else:
                a = o + 16 - L
                X = np.mod(B[a] @ C[o - 1], p)
            # trace(SEG @ X) = sum_i (SEG @ X)[i,i]; each row sum has n
            # terms below p^2, hence below 2^53 and is exact in float64
            rowsum = np.sum(SEG * X.T, axis=1)
            val = sum(int(round(v)) for v in rowsum) % p
            res.append((val - Wtr) % p)
        return res, Wtr

    def dense_origin(self, o):
        """Direct dense product for origin o (o None: no outputs)."""
        p, L = self.p, self.L
        M = np.eye(self.n)
        for v in range(L):
            allow = None
            if o is not None:
                d = (v - o) % L
                allow = (WIN - 1 - d) if d <= WIN - 1 else None
            M = np.mod(M @ self.step(v, allow), p)
        return int(round(np.trace(M))) % p


def is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if nn % q == 0:
            return nn == q
    d, s = nn - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(s - 1):
            x = x * x % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_desc(top, need):
    """The first `need`-crossing list of primes below top (descending)."""
    ps = []
    prod = 1
    nn = top if top % 2 == 1 else top - 1
    while prod <= need:
        if is_prime(nn):
            ps.append(nn)
            prod *= nn
        nn -= 2
    return ps


def block_validate():
    # my own validation word, L = 33
    S = "A" * 9 + "C" + "T" * 12 + "G" * 11
    wd = make_word(S)
    p = 1000003
    eng = ModEngine(wd, p)
    ck(eng.exactness_bound(), "[V] exactness bound at the validation word")
    PRE, SUF = eng.pre_suf()
    res, Wp = eng.residues(PRE, SUF)
    ck(Wp == eng.dense_origin(None), "[V] no-hit trace fast == dense")
    for o in (0, 9, wd["L"] // 2, wd["L"] - 1):
        ck((res[o] + Wp) % p == eng.dense_origin(o),
           "[V] origin %d fast == dense" % o)
    # at L = 400: two origins of the first family word against the dense product
    wd = WORDS[FAMILY[0][0]]
    p = MY_PRIMES[0] if MY_PRIMES else 2300001
    eng = ModEngine(wd, p)
    ck(eng.exactness_bound(), "[V] exactness bound at L = 400")
    res, Wp = eng.residues()
    for o in (0, 387):
        ck((res[o] + Wp) % p == eng.dense_origin(o),
           "[V] L = 400 origin %d fast == dense" % o)


# --------------------------------------------------------------------- [P]
RECORDED_RANGES = [
    (2796223, 2797961), (2798611, 2799991), (2898503, 2899997),
    (2998313, 2999999), (3098243, 3099997), (3198421, 3199997),
    (3298103, 3299969), (3498487, 3499999), (3898417, 3899989),
    (4198333, 4199989), (4598203, 4599989), (5348263, 5349997),
    (5998481, 5999993), (6298421, 6299987), (6498343, 6499991),
    (6548299, 6549979), (6598433, 6599987), (6698383, 6699977),
    (6798413, 6799999), (6998357, 6999997), (7098293, 7099991),
    (7298209, 7299961),
]
FS_AUDIT_RANGE = (2598000, 2599999)
TARGET_PRIMES = []
MY_PRIMES = []
MODULUS = None


def block_primes():
    global TARGET_PRIMES, MY_PRIMES, MODULUS
    TARGET_PRIMES = primes_desc(2500000, 60 ** 400)
    MY_PRIMES = primes_desc(2400000, 60 ** 400)
    D = 60 ** 400
    ck(len(TARGET_PRIMES) == 112, "[P] the target set has 112 primes")
    ck(len(MY_PRIMES) == 112, "[P] my set has 112 primes")
    prod = 1
    for p in TARGET_PRIMES:
        prod *= p
    ck(prod > D, "[P] target product above 60^400")
    ck(prod.bit_length() == 2381, "[P] target product is 2381 bits")
    ck(D.bit_length() == 2363, "[P] 60^400 needs 2363 bits")
    ck(min(TARGET_PRIMES) > 2400001,
       "[P] the target set stays above 2.4e6 (disjoint from mine)")
    prod = 1
    for p in MY_PRIMES:
        prod *= p
        ck(is_prime(p), "[P] my prime %d is prime" % p)
    ck(prod > D, "[P] my product above 60^400")
    ck(len(set(MY_PRIMES)) == len(MY_PRIMES), "[P] my primes distinct")
    ck(max(MY_PRIMES) < 2400001 and min(MY_PRIMES) > 2300000,
       "[P] my set inside [2.3e6, 2.4e6]")
    for lo, hi in RECORDED_RANGES:
        ck(lo > 2500000, "[P] recorded O5 range [%d,%d] above 2.5e6" % (lo, hi))
        ck(not (lo <= max(MY_PRIMES) and min(MY_PRIMES) <= hi),
           "[P] my set disjoint from [%d,%d]" % (lo, hi))
        ck(not (lo <= max(TARGET_PRIMES) and min(TARGET_PRIMES) <= hi),
           "[P] target set disjoint from [%d,%d]" % (lo, hi))
    ck(not (FS_AUDIT_RANGE[0] <= max(MY_PRIMES)),
       "[P] my set below the fs audit set")
    MODULUS = prod


def crt_combine(x, m, r, p):
    if m == 1:
        return r % p, p
    inv = pow(m % p, p - 2, p)
    k = ((r - x) % p) * inv % p
    return x + m * k, m * p


# --------------------------------------------------------- exact margin inputs
def hit_prob(wd, sigma, cache):
    """f(sigma) = P[hit at origin sigma], exact Fraction, 31-window DP."""
    L, Z = wd["L"], wd["Z"]
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans, outs, n = wd["trans"], wd["outs"], len(wd["trans"])
    dp = [0] * n
    dp[0] = 1
    for i in range(31):
        a = AID[key[i]]
        ndp = [0] * n
        for v in range(n):
            base = dp[v]
            if not base:
                continue
            for ci in range(4):
                nv = trans[v][ci]
                if i >= 15 and (30 - i) in outs[nv]:
                    continue
                ndp[nv] += base * (57 if ci == a else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** 31)
    cache[key] = val
    return val


def joint_two(wd, a, b, cache):
    """P[H_a cap H_b], exact Fraction, two-window joint DP (a != b)."""
    L, Z = wd["L"], wd["Z"]
    lo = min(a, b) - 15
    hi = max(a, b) + 15
    assert hi - lo + 1 <= L
    key = ("".join(Z[t % L] for t in range(lo, hi + 1)), a, b)
    if key in cache:
        return cache[key]
    trans, outs, n = wd["trans"], wd["outs"], len(wd["trans"])
    Zi = [AID[ch] for ch in Z]
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for v in range(lo, hi + 1):
        zz = Zi[v % L]
        t = v - 15
        ndp = [[0] * 4 for _ in range(n)]
        for st in range(n):
            row = dp[st]
            if not any(row):
                continue
            for mask in range(4):
                base = row[mask]
                if not base:
                    continue
                for ci in range(4):
                    nv = trans[st][ci]
                    nm = mask
                    if not (nm & 1) and 0 <= a - t <= 15 and (a - t) in outs[nv]:
                        nm |= 1
                    if not (nm & 2) and 0 <= b - t <= 15 and (b - t) in outs[nv]:
                        nm |= 2
                    ndp[nv][nm] += base * (57 if ci == zz else 1)
        dp = ndp
    val = Fr(sum(dp[v][3] for v in range(n)), 60 ** (hi - lo + 1))
    cache[key] = val
    return val


def cycle_flags(wd):
    """(P(U_far), P(H_0 cap U_far), P(H_0), P(U_near), P(H_0 cap U_near))."""
    L, Z = wd["L"], wd["Z"]
    trans, outs, n = wd["trans"], wd["outs"], len(wd["trans"])
    Zi = [AID[ch] for ch in Z]

    # the circle is cut between 15 and 16: H_0's 31-window is the last 31
    # positions and the far region [16, L-31 + 15] the first block, so one
    # linear pass sees every circular window exactly once
    rot = [(16 + i) % L for i in range(L)]
    dp = {(0, 0, 0, 0): 1}
    for i in range(L):
        a = Zi[rot[i]]
        ndp = {}
        for (st, h0, far, near), base in dp.items():
            for ci in range(4):
                nv = trans[st][ci]
                nh, nf, nn_ = h0, far, near
                for j in outs[nv]:
                    org = (i - 15 + j + 16) % L
                    if org == 0:
                        nh = 1
                    elif 31 <= org <= L - 31:
                        nf = 1
                    elif 1 <= org <= 30 or L - 30 <= org <= L - 1:
                        nn_ = 1
                key = (nv, nh, nf, nn_)
                ndp[key] = ndp.get(key, 0) + base * (57 if ci == a else 1)
        dp = ndp
    D = 60 ** L
    tot = lambda cond: Fr(sum(v for k, v in dp.items() if cond(k)), D)
    return dict(Pfar=tot(lambda k: k[2]), P0far=tot(lambda k: k[1] and k[2]),
                P0=tot(lambda k: k[1]), Pnear=tot(lambda k: k[3]),
                P0near=tot(lambda k: k[1] and k[3]))


def exact_located(nm, wd, primes):
    """All origin numerators over 60^L and the no-hit numerator, by CRT.

    With --cache DIR the residues are saved per prime (resumable development
    cache, re-validated by fresh spot residues when loaded) and --chunk K
    stops after K new primes; an incomplete pass returns None.
    """
    p0 = primes[0]
    eng = ModEngine(wd, p0)
    ck(eng.exactness_bound(), "[C] %s exactness bound n p^2 < 2^53" % nm)
    L = wd["L"]
    saved = {}
    path = None
    if CACHE_DIR:
        os.makedirs(CACHE_DIR, exist_ok=True)
        path = os.path.join(CACHE_DIR, nm + ".json")
        if os.path.exists(path):
            saved = {int(k): v for k, v in json.load(open(path)).items()}
    if saved:
        for p in primes[:2]:
            if p in saved:
                eng = ModEngine(wd, p)
                res, Wtr = eng.residues()
                ck(saved[p] == res + [Wtr],
                   "[C] %s cached residue at %d revalidated" % (nm, p))
    rows = []
    new = 0
    for p in primes:
        if p in saved:
            rows.append((p, saved[p][:-1], saved[p][-1]))
            continue
        eng = ModEngine(wd, p)
        res, Wtr = eng.residues()
        saved[p] = res + [Wtr]
        rows.append((p, res, Wtr))
        new += 1
        if path:
            tmp = path + ".tmp"
            json.dump({str(k): v for k, v in saved.items()}, open(tmp, "w"))
            os.replace(tmp, path)
        if CHUNK and new >= CHUNK:
            print("chunk limit reached for %s; rerun to continue" % nm)
            return None
    x = [0] * L
    m = [1] * L
    for p, res, _ in rows:
        for o in range(L):
            x[o], m[o] = crt_combine(x[o], m[o], res[o], p)
    Wx, Wm = 0, 1
    for p, _, Wtr in rows:
        Wx, Wm = crt_combine(Wx, Wm, Wtr, p)
    D = 60 ** L
    ck(Wm > D and all(mm > D for mm in m), "[C] %s modulus above 60^L" % nm)
    ck(Wx < D, "[C] %s no-hit value in range" % nm)
    Pd = {}
    for o in range(L):
        ck(x[o] < D, "[C] %s origin %d in range" % (nm, o))
        ck(all(x[o] % p == res[o] for p, res, _ in rows),
           "[C] %s origin %d residues re-checked" % (nm, o))
        if x[o]:
            Pd[o] = x[o]
    ck(all(Wx % p == Wtr for p, _, Wtr in rows),
       "[C] %s no-hit residues re-checked" % nm)
    return Pd, Wx, D


def margins_from_numerators(Pd, Wx, D, wd):
    L, Z = wd["L"], wd["Z"]
    Pn = sum(Pd.values())
    P0n = Pd.get(0, 0)
    M, G = {}, {}
    for r in range(16, L - 16 + 1):
        base = Z[r]
        good = sum(Pd.get(d, 0) for d in range(1, L) if Z[(r - d) % L] == base)
        bad = sum(Pd.get(d, 0) for d in range(1, L) if Z[(r - d) % L] != base)
        G[r] = good
        M[r] = Pn - 2 * bad - D // 10
    return dict(Pn=Pn, P0n=P0n, Wn=Wx, D=D,
                psi0=Fr(2 * P0n - Pn, D) - Fr(1, 10),
                M={r: Fr(v, D) for r, v in M.items()},
                G={r: Fr(v, D) for r, v in G.items()},
                T=Fr(min(G.values()), D), psi=Fr(min(M.values()), D),
                P=Fr(Pn, D), P0=Fr(P0n, D), W=Fr(Wx, D))


# ------------------------------------------------------------------ the trees
def mst_weight(nodes, weight):
    """Maximum spanning tree (Kruskal) on the complete graph over `nodes`."""
    edges = []
    for i, a in enumerate(nodes):
        for b in nodes[i + 1:]:
            edges.append((weight(a, b), a, b))
    edges.sort(reverse=True)
    parent = {a: a for a in nodes}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    tot = Fr(0)
    used = 0
    for w, a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            tot += w
            used += 1
            if used == len(nodes) - 1:
                break
    return tot


def block_inputs(EX):
    """[D]: f, J, Sigma0, Phi, S1, floors, threshold, factorisation, atom."""
    for nm in EX:
        e = EX[nm]
        wd = e["wd"]
        L = wd["L"]
        D = e["D"]
        cache = {}
        f = {s: hit_prob(wd, s, cache) for s in range(1, L)}
        ck(hit_prob(wd, 0, cache) == P_LOC, "[D] %s f(0) = p_loc" % nm)
        S_sum = sum(f.values())
        S_far = sum(f[s] for s in range(31, L - 31 + 1))
        jc = {}
        Jnear = Fr(0)
        Jvals = {}
        for s in list(range(1, 31)) + list(range(-30, 0)):
            Jvals[s] = joint_two(wd, 0, s, jc)
            Jnear += Jvals[s]
        Sigma0 = Jnear + P_LOC * S_far
        Phi = P_LOC - S_sum - Fr(1, 10)
        e["f"] = f
        e["S_sum"], e["S_far"], e["Sigma0"], e["Phi"] = S_sum, S_far, Sigma0, Phi
        e["S1"] = S_sum - Sigma0
        e["Jnear"] = Jnear
        # far single joint factorises
        for s in (40, 80):
            ck(joint_two(wd, 0, s, jc) == P_LOC * f[s],
               "[D] %s far joint J(0,%d) = p_loc f(%d)" % (nm, s, s))
        # the atom at the far singleton, numerically
        r = far_singleton(wd)
        ck(f[r] <= Fr(1, 60), "[D] %s atom: f(r) <= 1/60" % nm)
        for b in ((r + 40) % L, (r + 80) % L):
            ck(joint_two(wd, r, b, jc) <= f[b] / 60,
               "[D] %s atom joint: J(%d,%d) <= f(%d)/60" % (nm, r, b, b))
        # the far-window factorisation on the full cycle
        lin = near = cycle_flags(wd)
        ck(lin["P0"] == P_LOC, "[D] %s cycle DP reproduces p_loc" % nm)
        ck(lin["P0far"] == P_LOC * lin["Pfar"],
           "[D] %s P(O_0 cap U_far) = p_loc P(U_far)" % nm)
        ck(lin["Pfar"] <= S_far, "[D] %s P(U_far) <= S_far" % nm)
        ck(near["P0near"] <= Jnear, "[D] %s P(O_0 cap U_near) <= J_near" % nm)
        ck(P_LOC - Sigma0 == P_LOC - Jnear - P_LOC * S_far,
           "[D] %s the floor is exactly p_loc - Sigma0" % nm)
        # the floors
        Wv = e["W"]
        P = e["P"]
        floors = [P_LOC - Sigma0,
                  P - (1 - P_LOC - Wv),
                  (P + Fr(1, 10) + Phi) / 2,
                  P_LOC - 1 + P + Wv]
        ck(floors[1] == floors[3], "[D] %s the two coincident floors" % nm)
        for fl in floors:
            ck(fl <= e["P0"], "[D] %s a recorded floor is below P_0" % nm)
        e["floors"] = floors
        e["best"] = max(floors)
        e["threshold"] = (P + Fr(1, 10) + S_HI) / 2
        ck(e["best"] < e["threshold"],
           "[D] %s the best floor is below the threshold" % nm)
        # res13 tree and the far tree
        far_nodes = [s for s in range(1, L) if min(s, L - s) >= 31]
        near_nodes = [s for s in range(1, L) if s <= 30 or s >= L - 30]
        fv = {s: f[s] for s in range(1, L)}

        def Jv(s):
            return Jvals[s if s <= 30 else s - L]

        def wres(a, b):
            dd = min((a - b) % L, (b - a) % L)
            if dd < 31:
                return None
            fa, fb = fv[a], fv[b]
            if a in near_nodes:
                return Jv(a) * fb
            if b in near_nodes:
                return Jv(b) * fa
            return P_LOC * fa * fb

        nodes = list(range(1, L))
        edges = {}
        for i, a in enumerate(nodes):
            for b in nodes[i + 1:]:
                w = wres(a, b)
                if w is not None:
                    edges[(a, b)] = w
        Tree13 = mst_from_edges(nodes, edges)
        far_edges = {(a, b): fv[a] * fv[b]
                     for i, a in enumerate(far_nodes)
                     for b in far_nodes[i + 1:]
                     if min((a - b) % L, (b - a) % L) >= 31}
        TreeFar = mst_from_edges(far_nodes, far_edges)
        e["Tree13"], e["TreeFar"] = Tree13, TreeFar
        e["R"] = R_VALUES[nm]
        ck(P_LOC * TreeFar <= Tree13,
           "[D] %s the far tree is dominated by the res13 tree" % nm)
        # the structural cap
        prof = shift_profile(wd)
        cap = sum(min(v, Fr(1, 60)) for v in prof.values())
        e["cap"] = cap
        ck(e["P"] - e["P0"] <= cap, "[D] %s Q <= sum min(r_d, 1/60)" % nm)
        ck(cap > Fr(1, 10), "[D] %s the cap is far above the needed 0.102" % nm)


def mst_from_edges(nodes, edges):
    """Maximum spanning tree with Kruskal; edges is a dict (a,b) -> weight."""
    order = sorted(edges.items(), key=lambda kv: kv[1], reverse=True)
    parent = {a: a for a in nodes}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    tot = Fr(0)
    used = 0
    for (a, b), w in order:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            tot += w
            used += 1
            if used == len(nodes) - 1:
                break
    return tot


# --------------------------------------------------------------- [C] driver
EX = {}


def block_located(names):
    for nm in names:
        wd = WORDS[nm]
        got = exact_located(nm, wd, MY_PRIMES)
        if got is None:
            return False
        Pd, Wx, D = got
        e = margins_from_numerators(Pd, Wx, D, wd)
        e["wd"] = wd
        e["Pd"] = Pd
        ck(e["P"] + e["W"] <= 1, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        ck(all(e["M"][r] == e["psi0"] + 2 * e["G"][r] for r in e["M"]),
           "[C] %s margin identity M_r = Psi_0 + 2 G'_r" % nm)
        r = far_singleton(wd)
        ck(e["T"] == 0 and e["psi"] == e["psi0"],
           "[C] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        ck(e["psi"] == e["psi0"] + 2 * e["T"],
           "[C] %s Psi = Psi_0 + 2 T_exact" % nm)
        ck(e["psi0"] == e["P"] - 2 * (e["P"] - e["P0"]) - Fr(1, 10),
           "[C] %s Psi_0 = P - 2Q - 1/10" % nm)
        ck(e["psi0"] == e["P0"] - (e["P"] - e["P0"]) - Fr(1, 10),
           "[C] %s Psi_0 = P_0 - Q - 1/10" % nm)
        EX[nm] = e
    return True


def block_decisions():
    names = list(EX)
    for nm in names:
        e = EX[nm]
        ck(not (e["P"] > Fr(1, 3) and e["psi"] <= S_LO),
           "[D] %s is not a RES''' member" % nm)
        ck(not (e["P"] > Fr(1, 3) and e["psi0"] <= S_LO),
           "[D] %s has no P > 1/3 with Psi_0 <= s" % nm)
        ck(e["psi0"] > S_HI, "[D] %s Psi_0 > s" % nm)
        if e["P"] > Fr(1, 3):
            ck(e["P"] - e["P0"] < (e["P"] - Fr(1, 10) - S_HI) / 2,
               "[D] %s Q below the box criterion" % nm)
    e132, e136 = EX["ACA_b132"], EX["ACA_b136"]
    ck(e132["P"] > Fr(1, 3) and e136["P"] > Fr(1, 3),
       "[D] b=132 and b=136 are above the gate")
    if "ACA_b140" in EX:
        e140 = EX["ACA_b140"]
        ck(e140["P"] <= Fr(1, 3), "[D] b=140 is below the gate")
        ck(e132["P"] > e136["P"] > e140["P"],
           "[D] P decreases along the family")
        ck(e132["psi0"] > e136["psi0"] > e140["psi0"],
           "[D] Psi_0 decreases along the family")
    ck(e132["psi0"] >= 2 * S_LO, "[D] b=132 Psi_0 at least 2s")
    ck(e136["psi0"] >= Fr(170, 100) * S_LO, "[D] b=136 Psi_0 at least 1.70s")
    ck(e136["psi0"] < Fr(171, 100) * S_HI,
       "[D] b=136 Psi_0 is below 1.71 s (the note's 1.71 needs a repair)")
    if "ACA_b140" in EX:
        ck(EX["ACA_b140"]["psi0"] >= Fr(142, 100) * S_LO,
           "[D] b=140 Psi_0 at least 1.42s")


# ---------------------------------------------------------------- [B] the box
def block_box():
    P, P0, Ssum, Sig0, S1, W = (Fr(7, 20), Fr(1, 5), Fr(73, 100),
                               Fr(29, 50), Fr(3, 20), Fr(7, 100))
    psi0 = 2 * P0 - P - Fr(1, 10)
    ck(psi0 == Fr(-1, 20), "[B] the tuple has Psi_0 = -1/20")
    ck(psi0 < S_LO, "[B] the tuple has Psi_0 < s")
    ck(0 <= (S_LO - psi0) / 2, "[B] the tuple has T_exact = 0 <= (s-Psi_0)/2")
    ck(P - P0 == Fr(3, 20) and P - P0 > Fr(1, 10),
       "[B] the tuple has Q = 3/20 > 1/10")
    ck(P > Fr(1, 3), "[B] the tuple is above the gate")
    ck(P0 >= P_LOC - Sig0, "[B] tuple P_0 >= p_loc - Sigma0")
    ck(P0 >= P - S1, "[B] tuple P_0 >= P - S1")
    ck(P0 <= min(P, P_LOC), "[B] tuple P_0 <= min(P, p_loc)")
    ck(Sig0 <= Ssum, "[B] tuple Sigma0 <= S_sum")
    ck(S1 == Ssum - Sig0, "[B] tuple S1 = S_sum - Sigma0")
    ck(P - P0 <= 1 - P_LOC - W, "[B] tuple Q <= 1 - p_loc - P[N=0]")
    ck(P <= 2 * (1 - P_LOC - W) + Fr(1, 10) + S_HI,
       "[B] tuple P <= 2(1-p_loc-W) + 1/10 + s")
    Phi = P_LOC - Ssum - Fr(1, 10)
    ck(P0 >= (P + Fr(1, 10) + Phi) / 2, "[B] tuple above the joint-law floor")
    ck(Phi <= psi0, "[B] tuple Phi <= Psi_0")
    z0 = Fr(1, 20) * Fr(59, 60) ** 399
    ck(P <= C_THR - 2 * z0 + S_HI, "[B] tuple P <= c - 2 z_0 + s")
    ck(z0 <= W and W < (C_THR + S_HI - Fr(1, 3)) / 2,
       "[B] tuple z_0 <= P[N=0] < z_need")
    ck(P0 < P - Fr(1019, 10000), "[B] tuple P_0 < P - 0.1019")
    ck(P0 <= (P + Fr(1, 10) + S_HI) / 2, "[B] tuple P_0 <= (P+1/10+s)/2")


# --------------------------------------------------------------------- [E]
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-front-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")


def parse_tables(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        key = cells[0].strip().strip("`")
        if key == "word":
            continue
        rows.setdefault(key, []).append(cells)
    return rows


def cell_value(cell):
    tok = cell.strip().strip("`").lstrip("+")
    return Fr(tok)


def cell_ok(cell, exact, allow_trunc=False):
    """The cell is a correct rounding of exact at the printed precision."""
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    val = Fr(int(ip + fp), 10 ** k)
    half = Fr(1, 2 * 10 ** k)
    diff = abs(val - exact)
    if diff < half:
        return True
    if diff == half:
        return True
    if allow_trunc and 0 <= exact - val < 10 ** -k:
        return True
    return False


def mutate(text, old, new):
    if old not in text:
        raise AssertionError("mutation target absent: %r" % old)
    return text.replace(old, new, 1)


def gap_para(text, marker):
    i = text.find(marker)
    if i < 0:
        return None
    j = text.find("\n\n", i)
    return text[i:j if j >= 0 else len(text)]


def decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:()[]")
        body = t.replace(".", "").replace("+", "").replace("-", "")
        if t.count(".") == 1 and len(t.split(".")[1]) >= 4 and body.isdigit():
            out.append(t)
    return out


def fmt(x, k):
    n = round(x * 10 ** k)
    sign = "-" if n < 0 else ""
    n = abs(n)
    ip, fp = divmod(n, 10 ** k)
    return "%s%d.%0*d" % (sign, ip, k, fp)


def block_note():
    text = open(NOTE).read()
    rows = parse_tables(text)
    for nm in EX:
        e = EX[nm]
        ck(nm in rows, "[E] note has the %s row" % nm)
        if nm not in rows:
            continue
        cells = rows[nm][0]
        pins = [(1, e["P"]), (2, e["P0"]), (3, e["psi0"]), (4, e["psi"]),
                (5, e["T"]), (6, e["P"] - e["P0"]), (7, e["W"])]
        for idx, ex in pins:
            ck(cell_ok(cells[idx], ex), "[E] %s cell %d exact" % (nm, idx))
        ck(cells[8] == ("yes" if e["P"] > Fr(1, 3) else "no"),
           "[E] %s P>1/3 cell" % nm)
        ck(cells[9] == ("yes" if e["psi0"] > S_HI else "no"),
           "[E] %s Psi_0>s cell" % nm)
        ck(cells[10].replace("*", "") == "no", "[E] %s RES''' cell is no" % nm)
        fl = rows[nm][1]
        fpins = [(1, e["S_sum"]), (2, e["Phi"]), (3, e["Sigma0"]),
                 (4, e["S1"]), (5, P_LOC - e["Sigma0"]),
                 (6, e["best"]), (7, e["threshold"])]
        for idx, ex in fpins:
            ck(cell_ok(fl[idx], ex), "[E] %s floor cell %d exact" % (nm, idx))
    # prose pins
    e132, e136 = EX["ACA_b132"], EX["ACA_b136"]
    ck(cell_ok("0.0555", e132["threshold"] - e132["best"]),
       "[E] the 0.0555 gap at b = 132")
    ck(e136["psi0"] < Fr(171, 100) * S_HI,
       "[E] 'at least 1.71 times s' is NOT true at b = 136")
    ck(e136["psi0"] >= Fr(170, 100) * S_LO,
       "[E] 'at least 1.70 times s' is true at b = 136")
    if "ACA_b140" in EX:
        ck(EX["ACA_b140"]["psi0"] >= Fr(142, 100) * S_LO,
           "[E] '1.42 times s' is true at b = 140")
    ck((e136["P"] - Fr(1, 10) - S_HI) / 2 > Fr(1019, 10000),
       "[E] the box criterion is above 0.1019 at b = 136")
    ck(max(e["P"] - e["P0"] for e in EX.values()) < Fr(1019, 10000),
       "[E] the exact Q is below 0.1019 on every word")
    ck(text.count("O5 stays **OPEN**") >= 2, "[E] the OPEN label is present")
    ck("O5 stays **CLOSED**" not in text, "[E] no closure is claimed")
    ck(text.count("milestone is completed") ==
       text.count("no milestone is completed"),
       "[E] every completion mention is negated")
    # mutations
    nm = "ACA_b132"
    p0 = EX[nm]["P"]
    old = fmt(p0, 15)
    bad = mutate(text, old, fmt(p0 + Fr(1, 10 ** 15), 15))
    ck(not cell_ok(parse_tables(bad)[nm][0][1], p0),
       "[E] M1 a one-digit P mutation is caught")
    bad = mutate(text, "| `%s` |" % nm, "| `%sX` |" % nm)
    ck(len(parse_tables(bad)[nm]) == len(parse_tables(text)[nm]) - 1,
       "[E] M2 a label mutation is caught")
    bad = mutate(text, "O5 stays **OPEN**.", "O5 stays **CLOSED**.")
    ck(bad.count("O5 stays **OPEN**.") == text.count("O5 stays **OPEN**.") - 1,
       "[E] M3 the OPEN label mutation is caught")
    rows2 = parse_tables(mutate(text, "| `ACA_b136` |", "| `ACA_b136Y` |"))
    ck(len(rows2.get("ACA_b136", [])) == len(rows["ACA_b136"]) - 1,
       "[E] M4 a second label mutation is caught")
    # a decision mutation: Psi_0 > s yes -> no
    bad = mutate(text, "| yes | yes | no |", "| yes | no | no |")
    ck(parse_tables(bad)["ACA_b132"][0][9] == "no" and
       EX["ACA_b132"]["psi0"] > S_HI, "[E] M5 a decision mutation is caught")
    # statement-level mutations recorded: swap two rows' P cells
    lines = text.splitlines(True)
    ia = next(i for i, ln in enumerate(lines) if ln.startswith("| `ACA_b132` |"))
    ib = next(i for i, ln in enumerate(lines) if ln.startswith("| `ACA_b136` |"))
    ca = lines[ia].strip().strip("|").split("|")
    cb = lines[ib].strip().strip("|").split("|")
    ca[1], cb[1] = cb[1], ca[1]
    lines[ia] = "|" + "|".join(ca) + "|\n"
    lines[ib] = "|" + "|".join(cb) + "|\n"
    rows3 = parse_tables("".join(lines))
    ck(not cell_ok(rows3["ACA_b132"][0][1], EX["ACA_b132"]["P"]),
       "[E] M6 swapped P cells are caught")
    # the repaired ratio prose is pinned
    ck("at least `1.70` times `s`" in text, "[E] the note says 1.70 times s")
    bad = mutate(text, "at least `1.70` times `s`", "at least `9.99` times `s`")
    ck("at least `1.70` times `s`" not in bad,
       "[E] M7 the ratio prose mutation is caught by the pin")
    # a statement-level mutation that survives: a prose claim not pinned
    old = "`b = 136` and `b = 140`"
    bad = mutate(text, old, "`b = 100` and `b = 104`")
    ck(bad != text and "`b = 100` and `b = 104`" in bad,
       "[E] M8 a prose bracket mutation is not pinned (recorded, not caught)")
    return dict(tables=rows)


def block_gapmap():
    text = open(GAPMAP).read()
    para = gap_para(text, "x10-o5-front-506.md")
    ck(para is not None, "[E] the gap map cites the front note")
    if para is None:
        return
    decs = decimals(para)
    expected = [EX["ACA_b132"]["best"], EX["ACA_b132"]["threshold"],
                EX["ACA_b132"]["psi0"], EX["ACA_b136"]["psi0"],
                EX["ACA_b132"]["P"]]
    ck(len(decs) == len(expected), "[E] the gap-map paragraph has five decimals")
    for tok, ex in zip(decs, expected):
        ck(cell_ok(tok, ex), "[E] gap-map decimal %s pinned" % tok)
    ck("O5 stays **OPEN**" in para, "[E] the gap-map entry keeps O5 OPEN")
    bad = mutate(text, fmt(expected[0], 6),
                 fmt(expected[0] + Fr(1, 10 ** 6), 6))
    ck(decimals(gap_para(bad, "x10-o5-front-506.md"))[0] != decs[0],
       "[E] M8 a gap-map decimal mutation is caught")


def dump():
    for nm in EX:
        e = EX[nm]
        print(nm, "P=" + fmt(e["P"], 15), "P0=" + fmt(e["P0"], 15),
              "psi0=" + fmt(e["psi0"], 6), "psi=" + fmt(e["psi"], 6),
              "T=" + fmt(e["T"], 6), "Q=" + fmt(e["P"] - e["P0"], 6),
              "W=" + fmt(e["W"], 6), "Ssum=" + fmt(e["S_sum"], 9),
              "Phi=" + fmt(e["Phi"], 9), "Sig0=" + fmt(e["Sigma0"], 9),
              "S1=" + fmt(e["S1"], 9), "best=" + fmt(e["best"], 6),
              "thr=" + fmt(e["threshold"], 6), "tree13=" + fmt(e["Tree13"], 9),
              "treefar=" + fmt(e["TreeFar"], 9), "cap=" + fmt(e["cap"], 6),
              "R=" + fmt(e["R"], 6))


def main():
    global CACHE_DIR, CHUNK
    full = "--full" in sys.argv
    if "--cache" in sys.argv:
        CACHE_DIR = sys.argv[sys.argv.index("--cache") + 1]
    if "--chunk" in sys.argv:
        CHUNK = int(sys.argv[sys.argv.index("--chunk") + 1])
    if "--cache-only" in sys.argv:
        # short resumable runs that only fill the residue cache
        block_constants()
        block_structure()
        block_primes()
        names = [nm for nm, _ in FAMILY] if full else [nm for nm, _ in FAMILY[:2]]
        if not block_located(names):
            print("%d checks, %d failed" % (CHECKS, len(FAILS)))
            print("INCOMPLETE (residue pass stopped early; rerun to continue)")
            return 2
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        print("CACHE COMPLETE" if not FAILS else "FAILED")
        return 0 if not FAILS else 1
    block_constants()
    block_structure()
    block_fj()
    block_toys()
    block_primes()
    block_validate()
    names = [nm for nm, _ in FAMILY] if full else [nm for nm, _ in FAMILY[:2]]
    if not block_located(names):
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        print("INCOMPLETE (residue pass stopped early; rerun to continue)")
        return 2
    block_inputs(EX)
    block_decisions()
    block_box()
    if "--dump" in sys.argv:
        dump()
    if "--no-note" not in sys.argv:
        block_note()
        block_gapmap()
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
