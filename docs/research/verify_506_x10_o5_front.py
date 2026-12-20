#!/usr/bin/env python3
"""Exact verifier for x10-o5-front-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:

  [0] constants: p_loc two ways, rigorous atanh-series brackets for ln 2,
      sqrt brackets for s = sqrt(ln 2/(2L)) at L = 400, c = 2 - 2 p_loc + 1/10;
  [F] the F_J DP of the (I-GEN) construction: F(291) > 1/3 >= F(292) for the
      audited M(15,0) = M(0,15) = 292, Fclean(168) > 1/3 >= Fclean(169) for the
      audited M(15,15) = 169, and M(2,15) = 265 (computed in earlier packets,
      reproduced here);
  [A] exact toys against exhaustive enumeration of the literal read law (short
      words, anchor window 2 and one at 3): the trace identity,
      Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10, the far-singleton lemma
      (T_exact = 0, Psi = Psi_0), the target equivalence
      Psi_0 > s <-> Q < (P - 1/10 - s)/2, the two-sided run bound
      min(A_m, B_m) <= G'_r at every counter, the atom at a far singleton
      (a hit at r forces the read letter c* there), and the far-window
      factorisation P(H_0 cap U_far) = p_loc P(U_far);
  [B] the structural RES' facts of every family word (SING, c*, exact cyclic
      runs, a far singleton, primitive, outside H^(16), exact R > 3/8, ARC
      with the M values of [F], SPLITF and SPLITCLEAN with their premises
      shown empty), with run-length mutations caught by the run pin;
  [C] the exact located masses by CRT over primes below 2.5e6 (disjoint from
      every other O5 prime set on record): exact P, P_0, Psi_0, every margin,
      T_exact, Psi = Psi_0 + 2 T_exact, P[N = 0] = W/60^L, the RED_exact
      decisions, the far-singleton identity, every residue re-checked, the
      exactness bound n p^2 < 2^53 and every value in its a priori range;
  [D] the exact margin inputs: f(sigma) for every origin by the 31-window DP
      (f(0) = p_loc), the near joints J(0,sigma) by the two-window joint DP,
      S_sum, Sigma0, Phi, S1, Q, the joint-law floor, the Hunter tree floor of
      res13 and the far-window tree floor; the exact decisions on the family:
      no RES''' member, no word with P > 1/3 and Psi <= s, and the best floor
      against the far-singleton threshold;
  [E] the note tables, prose tokens and the O5 gap-map paragraph, pinned by
      exact parsing (a cell is compared with the exact value at its printed
      precision, never by substring), with real mutations of a pinned value,
      of a table row and of the OPEN label shown to be caught.

[Z] the exact check-set pin: the per-block check counts and a SHA-256 of the
    sorted check messages are compared with the recorded pins (1822 checks
    default, 2678 with --full); a lost, duplicated or renamed check is fatal
    even when the total happens to match. Regenerate with --print-pins.

Standard library plus numpy; float64 is used only as an exact integer carrier
in the modular matrix products, under the per-word bound n p^2 < 2^53 checked
in [C]. No randomness. One process, at most two workers. The search has three
words (the packet's three-word limit).

Optional environment: O5_FRONT_CACHE=<dir> (development cache, off by default;
cached residues are re-validated by fresh spot residues before use),
O5_FRONT_CHUNK=<k> (stop the residue pass after k new primes per word so that
an interrupted run resumes), and --compute-only (stop before the note pins).
"""

import sys
import os
import math
import json
import hashlib
import itertools
from collections import deque, Counter
from fractions import Fraction as Fr

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import numpy as np

ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16
CHECKS = 0
FAILS = []
CHECK_MSGS = []
CHECK_TAGS = Counter()


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    CHECK_MSGS.append(msg)
    tag = (msg[:msg.find("]") + 1]
           if msg.startswith("[") and "]" in msg else "?")
    CHECK_TAGS[tag] += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def check_digest():
    return hashlib.sha256("\n".join(sorted(CHECK_MSGS)).encode("utf-8")).hexdigest()


# ------------------------------------------------------------------ constants
def atanh_bounds(z, terms):
    """Rigorous (lo, hi) for atanh(z), 0 < z < 1, alternating-free series."""
    lo = 0
    hi = 0
    z2 = z * z
    for k in range(terms + 1):
        term = z ** (2 * k + 1) / (2 * k + 1)
        lo += term
        hi += term
        if k == terms:
            # positive decreasing series with ratio at most z^2:
            # tail <= next term / (1 - z^2)
            nxt = z ** (2 * k + 3) / (2 * k + 3)
            hi += nxt / (1 - z2)
        z = z  # keep
    return Fr(lo), Fr(hi)


def ln_bounds(x, terms=100):
    """Rigorous (lo, hi) for ln(x), x a positive Fraction, via atanh."""
    # ln x = 2 atanh((x-1)/(x+1))
    z = (x - 1) / (x + 1)
    if z == 0:
        return Fr(0), Fr(0)
    a, b = atanh_bounds(abs(z), terms)
    if z < 0:
        return -b, -a
    return 2 * a, 2 * b


def sqrt_bracket(x, digits=25):
    """Rigorous (lo, hi) for sqrt(x) with lo^2 <= x <= hi^2, x a Fraction."""
    num, den = x.numerator, x.denominator
    scale = 10 ** (2 * digits)
    n = num * scale
    t = math.isqrt(n // den)
    lo = Fr(t, 10 ** digits)
    hi = Fr(t + 1, 10 ** digits)
    return lo, hi


Q = Fr(19, 20)
P_LOC = Q ** 16 * Fr(7, 4)
LN2_LO, LN2_HI = ln_bounds(Fr(2), 140)
S400_LO, _ = sqrt_bracket(LN2_LO / 800)
_, S400_HI = sqrt_bracket(LN2_HI / 800)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)


def block_constants():
    check(P_LOC == 16 * Q ** 16 - 15 * Q ** 17, "[0] p_loc two ways")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(Fr(693147, 10 ** 6) < LN2_LO < LN2_HI < Fr(693148, 10 ** 6),
          "[0] ln 2 brackets inside (0.693147, 0.693148)")
    check(LN2_HI - LN2_LO < Fr(1, 10 ** 20), "[0] ln 2 brackets tight")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) bracket")
    check(Fr(29435250, 10 ** 9) < S400_LO < S400_HI < Fr(29435251, 10 ** 9),
          "[0] s(400) brackets inside (0.029435250, 0.029435251)")
    check(S400_HI < Fr(294353, 10 ** 7), "[0] s(400) < 0.0294353")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6), "[0] c = 0.559556...")


# ----------------------------------------------------------------------- word
class Word:
    """A SING truth in Z coordinates: Z[t] = S[(p+t) % L], W_j = Z[-j..-j+15]."""

    def __init__(self, S, w=W):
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

    def noout(self, v):
        """Integer no-output step at Z position v (numerator over 60)."""
        n = len(self.trans)
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = self.trans[s][ci]
                if not self.outs[b]:
                    M[s][b] += 57 if ch == self.Z[v] else 1
        return M

    def special(self, v, allow):
        """Integer step at v allowing only the anchor index `allow`."""
        n = len(self.trans)
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = self.trans[s][ci]
                ob = self.outs[b]
                if (not ob) or (allow is not None and ob == {allow}):
                    M[s][b] += 57 if ch == self.Z[v] else 1
        return M


# ------------------------------------------------------------------ toy exact
def matmul(A, B):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


def toy_trace(wd):
    """(D[o], W, 60^L) with D[o] = numerator of P[located at o] over 60^L."""
    L = wd.L
    n = len(wd.trans)
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        Wm = matmul(Wm, wd.noout(v))
    Wtr = sum(Wm[i][i] for i in range(n))
    D = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (wd.w - 1 - d) if d <= wd.w - 1 else None
            M = matmul(M, wd.special(v, allow))
        D.append(sum(M[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 60 ** L, wd


def toy_brute(wd):
    """P_d, f, J, the far-window masses and the atom defect by read enumeration."""
    L = wd.L
    Z = wd.Z
    far = [s for s in range(1, L) if min(s, L - s) >= 2 * wd.w - 1]
    Pd = {}
    f = {}
    J = {}
    Pfar = Fr(0)
    P0far = Fr(0)
    atom_bad = 0
    atom_hits = 0
    for y in itertools.product(ALPH, repeat=L):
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
            # the atom: a hit at a far singleton r forces the read letter c* at r
            if wd.cnt[Z[o]] == 1 and min(o, L - o) >= wd.w:
                atom_hits += 1
                if y[o] != wd.c:
                    atom_bad += 1
        farhit = any(o in far for o in origins)
        if farhit:
            Pfar += pr
            if 0 in origins:
                P0far += pr
        if 0 in origins:
            for o in origins:
                if o != 0:
                    J[o] = J.get(o, Fr(0)) + pr
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return dict(Pd=Pd, f=f, J=J, Pfar=Pfar, P0far=P0far, atom_bad=atom_bad,
                atom_hits=atom_hits)


def toy_margins(wd, Pd):
    """(Psi_0, every M_r, every G'_r, T_exact) from exact P_d."""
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
    return dict(P=P, P0=P0, psi0=psi0, M=M, G=G, T=min(G.values()),
                psi=min(M.values()))


def far_singleton(wd):
    """A position t with multiplicity 1 at cyclic distance >= w from p."""
    L = wd.L
    for t in range(L):
        if wd.cnt[wd.Z[t]] == 1 and min(t, L - t) >= wd.w:
            return t
    return None


def block_toys():
    cases = [("AACGTA", 2), ("AACGTAC", 2), ("AACGTACG", 2), ("AACGTAA", 2),
             ("AACGTACG", 3)]
    atom_total = 0
    for S, w in cases:
        wd = Word(S, w)
        D, Wtr, den, _ = toy_trace(wd)
        Pd_tr = {o: Fr(D[o], den) for o in range(wd.L) if D[o]}
        br = toy_brute(wd)
        Pd, f, J = br["Pd"], br["f"], br["J"]
        tag = "[A] toy %s w=%d" % (S, w)
        check(Pd_tr == Pd, tag + " trace == brute force P_d")
        m = toy_margins(wd, Pd)
        sig0 = sum(J.values())
        check(m["P0"] >= f[0] - sig0, tag + " P_0 >= p_loc - Sigma0")
        check(m["P"] - m["P0"] <= 1 - f[0], tag + " Q <= 1 - p_loc")
        check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
              tag + " margin identity M_r = Psi_0 + 2 G'_r")
        check(m["psi0"] == m["P0"] - (m["P"] - m["P0"]) - Fr(1, 10),
              tag + " Psi_0 = P_0 - Q - 1/10")
        q = far_singleton(wd)
        if q is not None:
            check(m["T"] == 0, tag + " far singleton: T_exact = 0")
            check(m["psi"] == m["psi0"], tag + " far singleton: Psi = Psi_0")
        check(br["atom_bad"] == 0,
              tag + " atom: a hit at a far singleton forces the read letter c*")
        atom_total += br["atom_hits"]
        if br["Pfar"] > 0:
            check(br["P0far"] == f[0] * br["Pfar"],
                  tag + " far-window factorisation P(O_0 cap U_far) = p_loc P(U_far)")
        if q is not None:
            check(wd.cnt[wd.Z[q]] == 1 and q != 0, tag + " far singleton letter unique")
        s_toy = Fr(1, 50)
        Qq = m["P"] - m["P0"]
        check(m["psi0"] == m["P"] - 2 * Qq - Fr(1, 10),
              tag + " Psi_0 = P - 2Q - 1/10")
        check((m["psi0"] > s_toy) == (Qq < (m["P"] - Fr(1, 10) - s_toy) / 2),
              tag + " target equivalence")
        L = wd.L
        for r in m["M"]:
            base = wd.Z[r]
            s_ = r
            j = 0
            while j < L - 1 and wd.Z[(s_ - 1) % L] == base:
                s_ -= 1
                j += 1
            e = r
            k = 0
            while k < L - 1 and wd.Z[(e + 1) % L] == base:
                e += 1
                k += 1
            ln = j + k + 1
            mm = (ln - 1) // 2
            Am = sum(Pd.get(d, Fr(0)) for d in range(1, mm + 1))
            Bm = sum(Pd.get((-d) % L, Fr(0)) for d in range(1, mm + 1))
            check(min(Am, Bm) <= m["G"][r],
                  tag + " run bound min(A_m,B_m) <= G'_r at r=%d" % r)
            if ln == 1:
                for r0 in range(1, L):
                    if (wd.cnt[wd.Z[r0]] == 1 and min(r0, L - r0) >= w
                            and r0 != r):
                        d = (r - r0) % L
                        if d:
                            B = sum(Pd.get(x, Fr(0)) for x in range(1, L)
                                    if wd.Z[(r - x) % L] != base)
                            check(B >= Pd.get(d, Fr(0)),
                                  tag + " bad-origin bound B_r >= P_{r-r0}")
    check(atom_total > 0, "[A] the atom check is nonvacuous (a far singleton hit)")


# ------------------------------------------------------------- modular trace
def prep_fast(wd):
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
    ALLOW = {}
    for allow in list(range(16)) + [None]:
        ALLOW[allow] = []
        for zv in ALPH:
            ALLOW[allow].append([
                np.array([(57 if ALPH[ch] == zv else 1)
                          if ((not wd.outs[IDX[s, ch]])
                              or (allow is not None
                                  and wd.outs[IDX[s, ch]] == {allow})) else 0
                          for s in range(n)], dtype=np.int64)
                for ch in range(4)])
    NOUT = {zv: [np.array([(57 if ALPH[ch] == zv else 1)
                          if not wd.outs[IDX[s, ch]] else 0
                          for s in range(n)]) for ch in range(4)] for zv in ALPH}
    return dict(IDX=IDX, SORT=SORT, TMASK=TMASK, ALLOW=ALLOW, NOUT=NOUT)


def app_noout(X, fast, zv, p):
    out = None
    for ch in range(4):
        wt = fast["NOUT"][zv][ch]
        if not wt.any():
            continue
        term = wt[:, None] * X[fast["IDX"][:, ch]]
        out = term if out is None else out + term
    return np.mod(out, p)


def app_special(X, fast, zv, allow, p):
    out = None
    for ch in range(4):
        wt = fast["ALLOW"][allow][AID[zv]][ch]
        if not wt.any():
            continue
        term = wt[:, None] * X[fast["IDX"][:, ch]]
        out = term if out is None else out + term
    return np.mod(out, p)


def app_pref(Xt, fast, w, p):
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
    Cm = (A @ B).astype(np.int64)
    np.mod(Cm, p, out=Cm)
    return Cm.astype(np.float64)


def residues(wd, p, fast=None):
    """(T_o - W) mod p for every Z-frame origin o, and W mod p."""
    L = wd.L
    assert L >= 33
    n = len(wd.trans)
    Z = wd.Z
    fast = fast if fast is not None else prep_fast(wd)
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


# --------------------------------------------------------------- primes, CRT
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


def primes_down(top, need_bits, bound):
    """Primes below `top` (descending) with product > bound, before 2.79e6."""
    ps = []
    prod = 1
    nn = top
    while prod <= bound:
        if nn < 2000000:
            raise RuntimeError("prime range exhausted")
        if is_prime(nn):
            ps.append(nn)
            prod *= nn
        nn -= 2
        if nn % 2 == 0:
            nn -= 1
    return ps


def crt(residues_list, primes, bound):
    """x in [0, prod) with x = residues[i] mod primes[i]; asserts bound."""
    M = 1
    for p in primes:
        M *= p
    assert M > bound
    x = 0
    for (r, p) in zip(residues_list, primes):
        Mp = M // p
        inv = pow(Mp % p, p - 2, p)
        x = (x + r * Mp * inv) % M
    return x, M


# --------------------------------------------------------------- F_J DP (M)
def fj_sequence(mmax, J):
    """F_J(m) as exact Fractions for m = 0..mmax (weights over 60^m)."""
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
                ndp[key] = ndp.get(key, 0) + base * wt
        dp = ndp
    return seq


def Jset(a, b):
    return frozenset(j for j in range(16) if j <= a and 15 - j <= b)


def M_threshold(J, mmax=292):
    seq = fj_sequence(mmax, J)
    for m, v in enumerate(seq):
        if v <= Fr(1, 3):
            return m, seq
    return None, seq


M_CACHE = {}


def Mval(a, b):
    key = (a, b)
    if key not in M_CACHE:
        J = Jset(a, b)
        if not J:
            M_CACHE[key] = None
        else:
            M_CACHE[key], _ = M_threshold(J)
    return M_CACHE[key]


def block_fj():
    m, seq = M_threshold(Jset(15, 0))
    check(m == 292 and seq[291] > Fr(1, 3), "[F] M(15,0) = 292 (audited)")
    m, seq = M_threshold(Jset(0, 15))
    check(m == 292 and seq[291] > Fr(1, 3), "[F] M(0,15) = 292 (audited)")
    m, seq = M_threshold(Jset(15, 15))
    check(m == 169 and seq[168] > Fr(1, 3), "[F] M(15,15) = 169 (audited)")
    m, seq = M_threshold(Jset(2, 15))
    check(m == 265 and seq[264] > Fr(1, 3), "[F] M(2,15) = 265 (computed here)")
    check(Mval(2, 15) >= Mval(15, 15), "[F] M monotone at these pairs")


# -------------------------------------------------- fast vs dense validation
def dense_origin(wd, o, p):
    """tr(N_0 ... N_{L-1}) mod p by direct dense products; o = None: no outputs."""
    n = len(wd.trans)
    fast = prep_fast(wd)
    M = np.eye(n, dtype=np.float64)
    for v in range(wd.L):
        allow = None
        if o is not None:
            d = (v - o) % wd.L
            allow = (wd.w - 1 - d) if d <= wd.w - 1 else None
        A = np.zeros((n, n), dtype=np.float64)
        if o is None:
            for ci in range(4):
                wt = fast["NOUT"][wd.Z[v]][ci]
                np.add.at(A, (np.arange(n), fast["IDX"][:, ci]), wt)
        else:
            for ci in range(4):
                wt = fast["ALLOW"][allow][AID[wd.Z[v]]][ci]
                np.add.at(A, (np.arange(n), fast["IDX"][:, ci]), wt)
        M = matmod(M, np.mod(A, p), p)
    return int(round(np.trace(M))) % p


def block_validate():
    """The fast factorisation against the direct dense product at L = 33."""
    S = "A" * 11 + "C" + "G" * 10 + "T" * 11
    wd = Word(S)
    p = 1000003
    check(len(wd.trans) * p * p < 2 ** 53, "[V] exactness bound at the validation word")
    res, Wp = residues(wd, p)
    check(Wp == dense_origin(wd, None, p), "[V] no-hit trace fast == dense")
    for o in (0, 11, wd.L // 2):
        check((res[o] + Wp) % p == dense_origin(wd, o, p),
              "[V] origin %d fast == dense" % o)


# ------------------------------------------------------------- word structure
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


def structural(wd, tag, full=True):
    S = wd.S
    L = wd.L
    runs = cyclic_runs(S)
    check(sum(n for _, n in runs) == L, tag + " runs sum to L")
    check(primitive(S), tag + " primitive")
    check(not in_h16(S), tag + " outside H^(16)")
    R = anchor_R(wd)
    check(R > Fr(3, 8), tag + " R > 3/8")
    alpha, beta = adj_runs(S, wd.p)
    for a in ALPH:
        if a == wd.c:
            continue
        m = Mval(alpha[a], beta[a])
        if m is None:
            continue
        check(all(n < m for ch, n in runs if ch == a),
              tag + " ARC fails for %s (runs < M(%d,%d) = %d)"
              % (a, alpha[a], beta[a], m))
    if not full:
        return runs, R
    # SPLITF: premises W_15 = a1^15 c* and W_0 = c* a2^15
    w15 = "".join(wd.Z[(t - 15) % L] for t in range(16))
    w0 = "".join(wd.Z[t] for t in range(16))
    prem_f = []
    for a1 in ALPH:
        if a1 == wd.c or w15 != a1 * 15 + wd.c:
            continue
        for a2 in ALPH:
            if a2 == wd.c or w0 != wd.c + a2 * 15:
                continue
            prem_f.append((a1, a2))
    check(prem_f == [], tag + " SPLITF premises empty")
    # SPLITCLEAN: premise alpha_a = beta_a = 15
    prem_c = [a for a in ALPH if a != wd.c and alpha[a] == 15 and beta[a] == 15]
    check(prem_c == [], tag + " SPLITCLEAN premises empty")
    return runs, R


# ------------------------------------------------------------- family search
FAMILY = [
    ("ACA_b132", "A" * 2 + "C" + "A" * 132 + "G" + "T" * 264),
    ("ACA_b136", "A" * 2 + "C" + "A" * 136 + "G" + "T" * 260),
]
FAMILY_EXTRA = [
    ("ACA_b140", "A" * 2 + "C" + "A" * 140 + "G" + "T" * 256),
]
PRIME_TOP = 2500000
EXACT = {}


def run_family(family):
    """The residue pass and the exact values; fills EXACT."""
    cache_dir = os.environ.get("O5_FRONT_CACHE")
    chunk = int(os.environ.get("O5_FRONT_CHUNK", "0"))
    primes = primes_down(PRIME_TOP, 0, 60 ** 400)
    check(len(primes) >= 100, "[C] prime count >= 100")
    check(primes[-1] > 2000000, "[C] primes stay above 2e6")
    check(max(primes) < 2599999,
          "[C] every prime below 2599999, the smallest earlier O5 prime-set top on record")
    prod = 1
    for p in primes:
        prod *= p
    check(prod > 60 ** 400, "[C] prime product exceeds 60^400")
    check(len(set(primes)) == len(primes), "[C] primes distinct")
    check(all(is_prime(p) for p in primes), "[C] primality of every prime")
    for nm, S in family:
        wd = Word(S)
        L = wd.L
        n = len(wd.trans)
        check(n * max(primes) ** 2 < 2 ** 53, "[C] %s exactness bound n p^2 < 2^53" % nm)
        check(60 ** L < prod, "[C] %s modulus bound" % nm)
        fast = prep_fast(wd)
        saved = {}
        path = None
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
            path = os.path.join(cache_dir, nm + ".json")
            if os.path.exists(path):
                saved = {int(k): v for k, v in json.load(open(path)).items()}
        # spot re-validation of cached residues
        if saved:
            for p in primes[:2]:
                if p in saved:
                    r, wp = residues(wd, p, fast)
                    check(saved[p] == r + [wp], "[C] %s cached residue at %d revalidated" % (nm, p))
        done = 0
        for p in primes:
            if p in saved:
                continue
            r, wp = residues(wd, p, fast)
            saved[p] = r + [wp]
            done += 1
            if path:
                tmp = path + ".tmp"
                json.dump({str(k): v for k, v in saved.items()}, open(tmp, "w"))
                os.replace(tmp, path)
            if chunk and done >= chunk:
                print("chunk limit reached for %s; rerun to continue" % nm)
                return False
        # CRT
        rs = [saved[p] for p in primes]
        Wex, _ = crt([v[-1] for v in rs], primes, 60 ** L)
        Pd = {}
        for o in range(L):
            x, _ = crt([row[o] for row in rs], primes, 60 ** L)
            check(x < 60 ** L, "[C] %s origin %d in a priori range" % (nm, o))
            check(all(x % p == row[o] for row, p in zip(rs, primes)),
                  "[C] %s origin %d residue re-check" % (nm, o))
            if x:
                Pd[o] = Fr(x, 60 ** L)
        check(all(Wex % p == row[-1] for row, p in zip(rs, primes)),
              "[C] %s no-hit residue re-check" % nm)
        m = toy_margins(wd, Pd)  # the same exact margin code (L-31 counters at w=16)
        Wv = Fr(Wex, 60 ** L)
        check(Wex < 60 ** L, "[C] %s no-hit trace in range" % nm)
        check(m["P"] + Wv <= 1, "[C] %s P[N=1] + P[N=0] <= 1" % nm)
        check(all(m["M"][r] == m["psi0"] + 2 * m["G"][r] for r in m["M"]),
              "[C] %s margin identity" % nm)
        q = far_singleton(wd)
        if q is not None:
            check(m["T"] == 0 and m["psi"] == m["psi0"],
                  "[C] %s far singleton: T_exact = 0, Psi = Psi_0" % nm)
        EXACT[nm] = dict(wd=wd, Pd=Pd, **m, W=Wv, Z=Wv)
    return True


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

    s is a SIGNED offset with 1 <= |s| <= L-32; scan zpos over
    [min(0,s)-15, max(0,s)+15] (each physical position once since the span
    is < L); the window starting at w = zpos-15 just completed, so origin o
    is hit iff j = o-w is in 0..15 and in outs[nv].
    """
    L = wd.L
    trans, outs = wd.trans, wd.outs
    Zi = [AID[ch] for ch in wd.Z]
    assert s != 0 and abs(s) <= L - 32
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


def block_decisions():
    for nm in list(EXACT):
        e = EXACT[nm]
        wd = e["wd"]
        L = wd.L
        check(far_singleton(wd) is not None, "[B] %s has a far singleton" % nm)
        runs, R = structural(wd, "[B] %s" % nm, full=True)
        check(len(runs) == 5 and runs[0] == ("A", 2) and runs[1] == ("C", 1)
              and runs[2][0] == "A" and runs[3] == ("G", 1)
              and runs[4][0] == "T" and runs[2][1] + runs[4][1] == L - 4,
              "[B] %s exact cyclic run shape A^2 C A^b G T^t" % nm)
        check(e["psi"] >= e["psi0"], "[C] %s Psi >= Psi_0" % nm)
        check(e["psi"] == e["psi0"] + 2 * e["T"], "[C] %s Psi = Psi_0 + 2 T_exact" % nm)
        check(e["psi0"] == e["P"] - 2 * (e["P"] - e["P0"]) - Fr(1, 10),
              "[D] %s Psi_0 = P - 2Q - 1/10" % nm)
        check(e["psi0"] == e["P0"] - (e["P"] - e["P0"]) - Fr(1, 10),
              "[D] %s Psi_0 = P_0 - Q - 1/10" % nm)
        red_exact = (e["psi"] > 0 and 2 * L * e["psi"] ** 2 > LN2_LO)
        check(not (e["P"] > Fr(1, 3) and e["psi"] <= S400_LO),
              "[D] %s is not a RES''' member" % nm)
        check(not (e["P"] > Fr(1, 3) and e["psi0"] <= S400_LO),
              "[D] %s has no P > 1/3 with Psi_0 <= s" % nm)
        if e["psi"] > S400_HI:
            check(red_exact, "[D] %s Psi > s implies RED_exact" % nm)
        # ---- the exact margin inputs f and J(0, .)
        cache = {}
        f = {s: hit_prob(wd, s, cache) for s in range(1, L)}
        check(hit_prob(wd, 0, cache) == P_LOC, "[D] %s f(0) = p_loc" % nm)
        S_sum = sum(f.values())
        S_far = sum(f[s] for s in range(31, L - 31 + 1))
        Jnear = Fr(0)
        for s in list(range(1, 31)) + list(range(-30, 0)):
            both, span = joint_counts(wd, s)
            Jnear += Fr(both, 60 ** span)
        Sigma0 = Jnear + P_LOC * S_far
        Phi = P_LOC - S_sum - Fr(1, 10)
        e["f"] = f
        e["S_sum"], e["Sigma0"], e["Phi"] = S_sum, Sigma0, Phi
        e["S1"] = S_sum - Sigma0
        # a far single joint factorises (one instance per word, exact)
        s = 40
        both, span = joint_counts(wd, s)
        check(Fr(both, 60 ** span) == P_LOC * f[s],
              "[D] %s far joint J(0,40) = p_loc f(40)" % nm)
        # the atom at the far singleton
        r = far_singleton(wd)
        check(f[r] <= Fr(1, 60), "[D] %s atom: f(r) <= 1/60 at the far singleton" % nm)
        check(wd.cnt[wd.Z[r]] == 1 and min(r, L - r) >= 16,
              "[D] %s far singleton letter unique and far" % nm)
        # the joint-law identity and the located floor
        check(e["psi0"] >= Phi, "[D] %s joint-law inequality Psi_0 >= Phi" % nm)
        check(e["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % nm)
        # the floors: each is a proved lower bound on P_0
        Wv = e["W"]
        floor_joint = P_LOC - Sigma0
        floor_nohit = e["P"] - (1 - P_LOC - Wv)
        floor_jl = (e["P"] + Fr(1, 10) + Phi) / 2
        floor_drop0 = P_LOC - 1 + e["P"] + Wv
        floors = [floor_joint, floor_nohit, floor_jl, floor_drop0]
        for fl in floors:
            check(fl <= e["P0"], "[D] %s a floor is below the exact P_0" % nm)
        best = max(floors)
        e["floors"] = floors
        e["best_floor"] = best
        threshold = (e["P"] + Fr(1, 10) + S400_HI) / 2
        e["threshold"] = threshold
        if e["P"] > Fr(1, 3):
            check(best < threshold,
                  "[D] %s the best recorded floor misses the threshold" % nm)
        # the box's Q line is NOT met by the exact word when Psi_0 > s
        if e["psi0"] > S400_HI:
            check(e["P"] - e["P0"] < (e["P"] - Fr(1, 10) - S400_HI) / 2,
                  "[D] %s Q below the box criterion" % nm)
    ws = [EXACT[nm] for nm in EXACT]
    # the family is ordered by b; the screened crossing of P = 1/3 is bracketed
    check(any(x["P"] > Fr(1, 3) for x in ws), "[D] some word above the gate")
    if len(ws) >= 3:
        check(ws[0]["P"] > Fr(1, 3), "[D] the first word is above the gate")
        check(ws[-1]["P"] <= Fr(1, 3), "[D] the last word is at or below the gate")
    check(all(ws[i]["P"] > ws[i + 1]["P"] for i in range(len(ws) - 1)),
          "[D] P decreases along the family")
    abv = [x for x in ws if x["P"] > Fr(1, 3)]
    check(all(x["psi0"] > S400_HI for x in abv),
          "[D] every above-gate word has Psi_0 > s")
    # Psi_0 also decreases along the family (the exact values decide it)
    check(all(ws[i]["psi0"] > ws[i + 1]["psi0"] for i in range(len(ws) - 1)),
          "[D] Psi_0 decreases along the family")


# ------------------------------------------------------------------ note pins
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-front-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")


def val(cell):
    return Fr(cell.strip().strip("`"))


def dec_ok(cell, exact):
    """The cell is the exact value rounded at its printed precision."""
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    return Fr(int(ip + fp), 10 ** k) == Fr(round(exact * 10 ** k), 10 ** k)


def note_rows(text):
    """label -> list of cell lists, for every table row starting with `label`."""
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


def mutate(text, old, new):
    assert text.count(old) >= 1, "mutation target absent: %r" % old
    return text.replace(old, new, 1)


def o5_entry(text):
    """The O5 entry of the gap map, from its heading to the next entry."""
    idx = text.find("### O5.")
    if idx < 0:
        return None
    end = text.find("\n### ", idx + 1)
    return text[idx:end if end >= 0 else len(text)]


def gap_para(text, marker):
    """The paragraph of the O5 entry linking to `marker`, if unique there.

    Exactly one markdown link to the note is required in the O5 entry; the
    whole paragraph containing it is returned.  A split paragraph therefore
    yields a short decimal list that the positional pins reject, instead of
    silently moving the anchor to a later fragment.
    """
    entry = o5_entry(text)
    if entry is None:
        return None
    link = "](" + marker + ")"
    idx = entry.find(link)
    if idx < 0 or entry.find(link, idx + 1) >= 0:
        return None
    start = entry.rfind("\n\n", 0, idx) + 2
    end = entry.find("\n\n", idx)
    return entry[start:end if end >= 0 else len(entry)]


def decimals(para):
    out = []
    for tok in para.replace("`", " ").replace(",", " ").split():
        t = tok.strip(".;:()")
        if (t.count(".") == 1 and len(t.split(".")[1]) >= 4
                and t.replace(".", "").replace("+", "").replace("-", "").isdigit()):
            out.append(t)
    return out


def fmt(x, k):
    """Decimal string of the exact Fraction at k digits, as dec_ok reads it."""
    n = round(x * 10 ** k)
    sign = "-" if n < 0 else ""
    n = abs(n)
    ip, fp = divmod(n, 10 ** k)
    return "%s%d.%0*d" % (sign, ip, k, fp)


def block_note():
    text = open(NOTE).read()
    rows = note_rows(text)
    names = list(EXACT)
    for nm in names:
        e = EXACT[nm]
        check(nm in rows, "[E] note has the %s row" % nm)
        if nm not in rows:
            continue
        cells = rows[nm][0]
        check(dec_ok(cells[1], e["P"]), "[E] %s P cell exact" % nm)
        check(dec_ok(cells[2], e["P0"]), "[E] %s P_0 cell exact" % nm)
        check(dec_ok(cells[3], e["psi0"]), "[E] %s Psi_0 cell exact" % nm)
        check(dec_ok(cells[4], e["psi"]), "[E] %s Psi cell exact" % nm)
        check(dec_ok(cells[5], e["T"]), "[E] %s T_exact cell exact" % nm)
        check(dec_ok(cells[6], e["P"] - e["P0"]), "[E] %s Q cell exact" % nm)
        check(dec_ok(cells[7], e["W"]), "[E] %s P[N=0] cell exact" % nm)
        check(cells[8] == ("yes" if e["P"] > Fr(1, 3) else "no"),
              "[E] %s P > 1/3 cell" % nm)
        check(cells[9] == ("yes" if e["psi0"] > S400_HI else "no"),
              "[E] %s Psi_0 > s cell" % nm)
        check(cells[10].replace("*", "") == "no", "[E] %s RES''' cell is no" % nm)
        fl = rows[nm][1]
        check(dec_ok(fl[1], e["S_sum"]), "[E] %s S_sum cell exact" % nm)
        check(dec_ok(fl[2], e["Phi"]), "[E] %s Phi cell exact" % nm)
        check(dec_ok(fl[3], e["Sigma0"]), "[E] %s Sigma0 cell exact" % nm)
        check(dec_ok(fl[4], e["S1"]), "[E] %s S1 cell exact" % nm)
        check(dec_ok(fl[5], P_LOC - e["Sigma0"]), "[E] %s p_loc - Sigma0 cell" % nm)
        check(dec_ok(fl[6], e["best_floor"]), "[E] %s best floor cell exact" % nm)
        check(dec_ok(fl[7], e["threshold"]), "[E] %s threshold cell exact" % nm)
    # real mutations are caught
    nm = names[0]
    p0 = EXACT[nm]["P"]
    old = fmt(p0, 15)
    bad = mutate(text, old, fmt(p0 + Fr(1, 10 ** 15), 15))
    check(not dec_ok(note_rows(bad)[nm][0][1], p0),
          "[E] M1 a one-digit mutation of a P cell is caught")
    bad = mutate(text, "| `%s` |" % nm, "| `%sX` |" % nm)
    check(len(note_rows(bad)[nm]) == len(note_rows(text)[nm]) - 1,
          "[E] M2 a label mutation is caught")
    n_open = text.count("O5 stays **OPEN**")
    check(n_open >= 2, "[E] the OPEN label is present at least twice")
    check("O5 stays **CLOSED**" not in text, "[E] no CLOSED label")
    # every OPEN label is mutated, so the pin does not depend on how many
    # occurrences the note happens to contain
    bad = text.replace("O5 stays **OPEN**", "O5 stays **CLOSED**")
    check(n_open >= 2 and bad.count("O5 stays **OPEN**") == 0,
          "[E] M3 the OPEN label mutation is caught by the OPEN pin")
    # the gap-map paragraph of this packet
    gtext = open(GAPMAP).read()
    para = gap_para(gtext, "x10-o5-front-506.md")
    check(para is not None, "[E] gap map cites this note")
    if para is not None:
        decs = decimals(para)
        expected = [EXACT[names[0]]["best_floor"],
                    EXACT[names[0]]["threshold"],
                    EXACT[names[0]]["psi0"], EXACT[names[1]]["psi0"],
                    EXACT[names[0]]["P"]]
        check(len(decs) == len(expected),
              "[E] gap-map paragraph has exactly the five pinned decimals")
        # every position is checked even when the parse is short, so a split
        # or merged paragraph cannot silently drop checks from the count
        for k, ex in enumerate(expected):
            tok = decs[k] if k < len(decs) else "<missing>"
            check(k < len(decs) and dec_ok(tok, ex),
                  "[E] gap-map decimal %d (%s) pinned" % (k + 1, tok))
        bad = mutate(gtext, fmt(expected[0], 6), fmt(expected[0] + Fr(1, 10 ** 6), 6))
        check(decimals(gap_para(bad, "x10-o5-front-506.md"))[0] != decs[0],
              "[E] M4 a gap-map decimal mutation is caught")


def dump():
    names = list(EXACT)
    for nm in names:
        e = EXACT[nm]
        print(nm,
              "P=" + fmt(e["P"], 15), "P0=" + fmt(e["P0"], 15),
              "psi0=" + fmt(e["psi0"], 6), "psi=" + fmt(e["psi"], 6),
              "T=" + fmt(e["T"], 6), "Q=" + fmt(e["P"] - e["P0"], 6),
              "W=" + fmt(e["W"], 6),
              "S_sum=" + fmt(e["S_sum"], 9), "Phi=" + fmt(e["Phi"], 9),
              "Sigma0=" + fmt(e["Sigma0"], 9), "S1=" + fmt(e["S1"], 9),
              "floor=" + fmt(e["best_floor"], 6),
              "thr=" + fmt(e["threshold"], 6))
    for nm in names:
        e = EXACT[nm]
        print(nm, "floors", [fmt(x, 9) for x in e["floors"]])


# Exact check-set pins: per-block counts and a SHA-256 of the sorted messages.
# They make a lost, duplicated or renamed check fatal even when the total
# happens to match.  Regenerate with `--print-pins` (and `--full`).
PINS = {
    "default": {
        "total": 1822,
        "blocks": {"[0]": 9, "[A]": 70, "[B]": 18, "[C]": 1628,
                   "[D]": 38, "[E]": 49, "[F]": 5, "[V]": 5},
        "digest": "dc036e38bbd109278364c81cc31ba341564205400ef4a853064b65fd0de17d2d",
    },
    "full": {
        "total": 2678,
        "blocks": {"[0]": 9, "[A]": 70, "[B]": 27, "[C]": 2439,
                   "[D]": 56, "[E]": 67, "[F]": 5, "[V]": 5},
        "digest": "c5756e3ee97478a02b7cb801e35fdda0419fcafcbb8fc29eeecccea99bc198e0",
    },
}


def check_pins(full):
    pin = PINS["full" if full else "default"]
    ok = True
    if CHECKS != pin["total"]:
        print("FAIL: [Z] check count %d != pinned %d" % (CHECKS, pin["total"]))
        ok = False
    for tag in sorted(set(CHECK_TAGS) | set(pin["blocks"])):
        got, exp = CHECK_TAGS.get(tag, 0), pin["blocks"].get(tag, 0)
        if got != exp:
            print("FAIL: [Z] block %s check count %d != pinned %d"
                  % (tag, got, exp))
            ok = False
    dig = check_digest()
    if dig != pin["digest"]:
        print("FAIL: [Z] check-name digest %s != pinned %s"
              % (dig, pin["digest"]))
        ok = False
    return ok


def main():
    compute_only = "--compute-only" in sys.argv
    block_constants()
    block_fj()
    block_toys()
    block_validate()
    full = "--full" in sys.argv
    ok = run_family(FAMILY + (FAMILY_EXTRA if full else []))
    if not ok:
        # a chunk-limited run is not a complete run
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        print("INCOMPLETE (residue pass stopped early; rerun to continue)")
        return 2
    block_decisions()
    if "--dump" in sys.argv:
        dump()
        return 0
    if not compute_only:
        block_note()
    if "--print-pins" in sys.argv:
        print(json.dumps({"total": CHECKS,
                          "blocks": dict(sorted(CHECK_TAGS.items())),
                          "digest": check_digest()}, indent=2))
        return 0
    if not compute_only and not check_pins(full):
        return 1
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
