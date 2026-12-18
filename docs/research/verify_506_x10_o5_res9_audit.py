#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res9-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Written from scratch for the audit: its own Aho-Corasick construction, its own
exact dense integer traces and brute force for toys, its own sliding-window
modular trace (two-stack queue, no prefix/suffix split), its own CRT and prime
set (primes below 4 599 999, disjoint from the packet's [4198333, 4199989] and
from every O5 set above 5.99e6), its own 31-window hit DP and two-window joint
DP, and its own F_J DP for the M(alpha, beta) table.

Blocks:
  [0] constants: p_loc three ways, rigorous ln 2 / ln 400 brackets, c, s,
      the route arithmetic of Section 2 (side-condition emptiness, the T_exact
      direction, the band bounds), the ceiling tuple;
  [A] toys against exhaustive brute force: the trace identity, the margin
      decomposition, T_run <= T_exact, Psi = Psi_0 + 2 T_exact, the two-sided
      run bound, the case analysis of Lemma 3.1 (including that its remaining
      case is empty), the Corollary 3.2 chain, and the invalidity of the
      'in particular' sum step;
  [B] structural facts of the audited words (SING, c*, primitive, H^(16),
      exact runs, R > 3/8, exact M(alpha, beta) for ARC/SPLITF/SPLITCLEAN);
  [C] exact located masses by CRT for the audited words, the exact table
      cells, RED_pos/RED_exact/u*, the far-singleton checks;
  [D] exact S_sum, Phi, Sigma0, S1 for the same words, the joint-law floor,
      and the RES''/RES''' classification;
  [E] exact pins of the note's statements and of the O5 gap-map paragraph,
      with real (including statement-level) mutations shown to be caught.

Standard library plus numpy; float64 is only an exact integer carrier in the
modular products, under the per-word bound n p^2 < 2^53 checked in [C].
Optional development cache O5R9A_CACHE=<dir> (off by default, spot-validated).
"""

import os
import sys
import re
import time
import pathlib
import itertools
import concurrent.futures
import json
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


ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16


# ------------------------------------------------------------------ log brackets
def atanh_series(z, terms):
    """Rigorous [lo, hi] for atanh(z), 0 <= z < 1, by the alternating-free
    positive series with a geometric tail bound."""
    lo = Fr(0)
    hi = Fr(0)
    pw = z
    for k in range(terms):
        term = pw / (2 * k + 1)
        lo += term
        hi += term
        pw *= z * z
    hi += pw / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def ln_interval(x, terms=140):
    """Rigorous [lo, hi] for ln(x), x > 0, via ln x = 2 atanh((x-1)/(x+1))."""
    m = Fr(x)
    e = 0
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    z = (m - 1) / (m + 1)
    lo, hi = atanh_series(z, terms)
    l2lo, l2hi = atanh_series(Fr(1, 3), terms)
    return 2 * lo + e * 2 * l2lo, 2 * hi + e * 2 * l2hi


LN2_LO, LN2_HI = ln_interval(2)
LN400_LO, LN400_HI = ln_interval(400)


# ------------------------------------------------------------------ the automaton
class Anchor:
    """Aho-Corasick DFA over the w anchor windows W_j = S[p-j .. p-j+w-1]."""

    def __init__(self, word, w=W):
        self.w = w
        self.S = word
        self.L = len(word)
        cnt = {}
        for ch in word:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        self.c = ones[0]
        self.p = word.index(self.c)
        self.Z = [word[(self.p + t) % self.L] for t in range(self.L)]
        self.Wj = ["".join(word[(self.p - j + i) % self.L] for i in range(w))
                   for j in range(w)]
        goto = [{}]
        out = [set()]
        for idx, pat in enumerate(self.Wj):
            v = 0
            for ch in pat:
                if ch not in goto[v]:
                    goto[v][ch] = len(goto)
                    goto.append({})
                    out.append(set())
                v = goto[v][ch]
            out[v].add(idx)
        n = len(goto)
        fail = [0] * n
        trans = [[0] * 4 for _ in range(n)]
        order = [0]
        qi = 0
        while qi < len(order):
            v = order[qi]
            qi += 1
            for ci in range(4):
                ch = ALPH[ci]
                if v == 0:
                    u = goto[0].get(ch, 0)
                    trans[0][ci] = u
                    if u:
                        fail[u] = 0
                        order.append(u)
                else:
                    u = goto[v].get(ch)
                    if u is not None:
                        fail[u] = trans[fail[v]][ci]
                        trans[v][ci] = u
                        order.append(u)
                    else:
                        trans[v][ci] = trans[fail[v]][ci]
        outs = [set(o) for o in out]
        for v in order[1:]:
            outs[v] |= outs[fail[v]]
        self.n = n
        self.trans = trans
        self.outs = [frozenset(o) for o in outs]
        self.trans_np = np.array(trans, dtype=np.int64)

    def noout_matrix(self, v):
        n, Zv = self.n, self.Z[v]
        M = np.zeros((n, n), dtype=np.int64)
        for s in range(n):
            for ci in range(4):
                b = self.trans[s][ci]
                if not self.outs[b]:
                    M[s, b] += 57 if ALPH[ci] == Zv else 1
        return M

    def special_matrix(self, v, allow):
        key = (self.Z[v], allow)
        if not hasattr(self, "_spcache"):
            self._spcache = {}
        M = self._spcache.get(key)
        if M is None:
            n, Zv = self.n, self.Z[v]
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                for ci in range(4):
                    b = self.trans[s][ci]
                    ob = self.outs[b]
                    if (not ob) or ob == frozenset((allow,)):
                        M[s, b] += 57 if ALPH[ci] == Zv else 1
            self._spcache[key] = M
        return M


# ------------------------------------------------------------------ exact toys
def brute_masses(ac, full=False):
    """Exact located masses of a toy by enumerating every read at start p."""
    L = ac.L
    Pd = {}
    f = {}
    J = {}
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == ac.Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(ac.Wj):
                if all(y[(t + i) % L] == pat[i] for i in range(ac.w)):
                    origins.add((t + j) % L)
        if full:
            for o in origins:
                f[o] = f.get(o, Fr(0)) + pr
            if 0 in origins:
                for o in origins:
                    if o != 0:
                        J[o] = J.get(o, Fr(0)) + pr
        if len(origins) == 1:
            o = next(iter(origins))
            Pd[o] = Pd.get(o, Fr(0)) + pr
    return (Pd, f, J) if full else Pd


def dense_trace(ac):
    """Exact integer (T_o - W)_o and W by direct products (toys only)."""
    L = ac.L
    N = [ac.noout_matrix(v) for v in range(L)]
    Wm = np.eye(ac.n, dtype=object)
    for v in range(L):
        Wm = Wm @ N[v].astype(object)
    Wtr = sum(int(Wm[i, i]) for i in range(ac.n))
    Ts = []
    for o in range(L):
        M = np.eye(ac.n, dtype=object)
        for v in range(L):
            d = (v - o) % L
            if d <= ac.w - 1:
                Mm = ac.special_matrix(v, ac.w - 1 - d).astype(object)
            else:
                Mm = N[v].astype(object)
            M = M @ Mm
        Ts.append(sum(int(M[i, i]) for i in range(ac.n)) - Wtr)
    return Ts, Wtr


def word_margins(ac, Pd, rmin=1):
    """(Psi_0, Psi, T_exact, T_run, Tau, every M_r) from exact located masses."""
    L = ac.L
    Z = ac.Z
    P = sum(Pd.get(d, Fr(0)) for d in range(L))
    P0 = Pd.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M = {}
    gex = {}
    grun = {}
    tau = {}
    for r in range(rmin, L - rmin + 1):
        base = Z[r]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        gp = sum(Pd.get(d, Fr(0)) for d in good)
        Br = sum(Pd.get(d, Fr(0)) for d in bad)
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
        Aj = sum(Pd.get(d, Fr(0)) for d in range(1, j + 1))
        Bl = sum(Pd.get((-d) % L, Fr(0)) for d in range(1, ln - j))
        grun[r] = Aj + Bl
        m = (ln - 1) // 2
        Am = sum(Pd.get(d, Fr(0)) for d in range(1, m + 1))
        Bm = sum(Pd.get((-d) % L, Fr(0)) for d in range(1, m + 1))
        tau[r] = min(Am, Bm)
    return dict(P=P, P0=P0, psi0=psi0, M=M, psi=min(M.values()),
                T_exact=min(gex.values()), T_run=min(grun.values()),
                Tau=min(tau.values()), Gex=gex, Grun=grun, Tau_r=tau)


# ------------------------------------------------------- sliding-window mod trace
def mod_trace(ac, p):
    """(T_o - W) mod p for every origin o, and W mod p.

    The L-w no-output positions outside the 16-block are kept as a sliding
    window product by a two-stack queue; the 16 special steps are cached by
    their 16-mer.  float64 is an exact carrier because n p^2 < 2^53.
    """
    L, n, w = ac.L, ac.n, ac.w
    assert n * (p - 1) ** 2 < 2 ** 53
    Nm = [ac.noout_matrix(v).astype(np.float64) for v in range(L)]

    def mm(X, Y):
        Z = X @ Y
        np.mod(Z, p, out=Z)
        return Z

    Wm = np.eye(n)
    for v in range(L):
        Wm = mm(Wm, Nm[v])
    Wp = int(round(np.trace(Wm))) % p

    segcache = {}

    def segment(o):
        key = "".join(ac.Z[(o + i) % L] for i in range(w))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n)
            for i in range(w):
                Seg = mm(Seg, ac.special_matrix((o + i) % L, w - 1 - i).astype(np.float64))
            segcache[key] = Seg
        return Seg

    front = []   # [(matrix, suffix product to the end of front)]
    back = []    # [(matrix, prefix product from the start of back)]

    def push(x):
        back.append((x, mm(back[-1][1], x) if back else x))

    def pop():
        nonlocal front
        if not front:
            elems = [e for e, _ in back]
            back.clear()
            run = None
            tmp = []
            for e in reversed(elems):
                run = e if run is None else mm(e, run)
                tmp.append((e, run))
            front = tmp[::-1]
        front.pop(0)

    for v in range(w, L):
        push(Nm[v])
    res = []
    for o in range(L):
        F = front[0][1] if front else np.eye(n)
        B = back[-1][1] if back else np.eye(n)
        Seg = segment(o)
        X = mm(B, Seg)
        res.append((int(np.sum((X * F.T).astype(np.int64), dtype=np.int64)) - Wp) % p)
        pop()
        push(Nm[o])
    return res, Wp


# ------------------------------------------------------------------ primes, CRT
def is_prime(nn):
    if nn < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for q in small:
        if nn % q == 0:
            return nn == q
    d = nn - 1
    rr = 0
    while d % 2 == 0:
        d //= 2
        rr += 1
    for a in (2, 3, 5, 7, 11, 13):
        if a % nn == 0:
            continue
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(rr - 1):
            x = (x * x) % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_below(top, need_bits):
    out = []
    prod = 1
    cand = top
    while prod.bit_length() <= need_bits:
        if is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues_list, primes, bound):
    x = 0
    M = 1
    for r, p in zip(residues_list, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# --------------------------------------------------------- hit / joint DPs
class HitDP:
    """Exact 31-window hit probability and two-window joint probability.

    Integer DP over the anchor automaton (the weights 57/1 are integers), so
    every value is exact; the divide by 60^(window length) is a Fraction.
    """

    def __init__(self, ac):
        self.ac = ac
        self.cache = {}

    def f(self, sigma):
        """f(sigma) = P[some hit has origin sigma]: 1 - P[no such hit]."""
        ac = self.ac
        L = ac.L
        w = ac.w
        key = tuple(ac.Z[(sigma - (w - 1) + i) % L] for i in range(2 * w - 1))
        if key in self.cache:
            return self.cache[key]
        n = ac.n
        dp = [0] * n
        dp[0] = 1
        for k in range(2 * w - 1):
            a = AID[key[k]]
            jn = 2 * w - 2 - k
            ndp = [0] * n
            for v in range(n):
                b = dp[v]
                if not b:
                    continue
                for ci in range(4):
                    t = ac.trans[v][ci]
                    if k >= w - 1 and jn in ac.outs[t]:
                        continue
                    ndp[t] += b * (57 if ci == a else 1)
            dp = ndp
        val = Fr(1) - Fr(sum(dp), 60 ** (2 * w - 1))
        self.cache[key] = val
        return val

    def joint(self, s):
        """J(0, s) = P[hit at 0 and hit at s], 1 <= |s| <= 30, exact."""
        ac = self.ac
        L = ac.L
        Zi = [AID[ch] for ch in ac.Z]
        w = ac.w
        lo = min(0, s) - (w - 1)
        hi = max(0, s) + (w - 1)
        n = ac.n
        dp = [[0] * 4 for _ in range(n)]
        dp[0][0] = 1
        for zpos in range(lo, hi + 1):
            a = Zi[zpos % L]
            wpos = zpos - (w - 1)
            j0 = 0 - wpos
            js = s - wpos
            ndp = [[0] * 4 for _ in range(n)]
            for v in range(n):
                for mask in range(4):
                    b = dp[v][mask]
                    if not b:
                        continue
                    for ci in range(4):
                        t = ac.trans[v][ci]
                        nm = mask
                        if not (nm & 1) and 0 <= j0 <= w - 1 and j0 in ac.outs[t]:
                            nm |= 1
                        if not (nm & 2) and 0 <= js <= w - 1 and js in ac.outs[t]:
                            nm |= 2
                        ndp[t][nm] += b * (57 if ci == a else 1)
            dp = ndp
        both = sum(dp[v][3] for v in range(n))
        return Fr(both, 60 ** (hi - lo + 1))


# ------------------------------------------------------------------ F_J DP
def fj_sequence(mmax, J):
    """F_J(m) as integer numerator over 60^m, m = 0..mmax.

    Definition (x10-o5-gen Lemma 2.2): in a segment of m truth-a positions the
    J-active c* positions are counted (capped at 2) and F_J = P[count <= 1].
    A pending c* with left a-run L and right a-run R is active iff some j in J
    has L >= j and R >= 15-j.  Per position a: 57, c*: 1, other: 2 (over 60).
    """
    J = sorted(J)

    def active(pend, run):
        if pend < 0:
            return 0
        return 1 if any(pend >= j and run >= 15 - j for j in J) else 0

    dp = {(0, -1, 0): 1}
    seq = []
    for m in range(mmax + 1):
        tot = 0
        for (run, pend, found), v in dp.items():
            if min(2, found + active(pend, run)) <= 1:
                tot += v
        seq.append(tot)
        if m == mmax:
            break
        ndp = {}
        for (run, pend, found), v in dp.items():
            for wgt, ch in ((57, "a"), (1, "c"), (2, "x")):
                if ch == "a":
                    key = (min(15, run + 1), pend, found)
                else:
                    nf = min(2, found + active(pend, run))
                    key = (0, run if ch == "c" else -1, nf)
                ndp[key] = ndp.get(key, 0) + v * wgt
        dp = ndp
    return seq


def fj_brute(m, J):
    """F_J(m) numerator over 60^m by enumerating every word (small m)."""
    J = sorted(J)
    tot = 0
    for y in itertools.product(ALPH, repeat=m):
        na = y.count("A")
        wgt = 57 ** na * 1 ** y.count("C") * 2 ** (m - na - y.count("C"))
        # count J-active C positions
        cnt = 0
        for q in range(m):
            if y[q] != "C":
                continue
            Lx = 0
            while q - 1 - Lx >= 0 and y[q - 1 - Lx] == "A":
                Lx += 1
            Rx = 0
            while q + 1 + Rx < m and y[q + 1 + Rx] == "A":
                Rx += 1
            if any(Lx >= j and Rx >= 15 - j for j in J):
                cnt += 1
        if cnt <= 1:
            tot += wgt
    return tot


def m_threshold(alpha, beta, cap=400):
    J = set(range(15 - beta, alpha + 1))
    seq = fj_sequence(cap, J)
    for m in range(cap + 1):
        if seq[m] * 3 <= 60 ** m:
            return m
    return None


# --------------------------------------------------------------- word structure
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


def h16_distinct(S):
    """True iff every 16-window of S is distinct, i.e. S in H^(16)."""
    L = len(S)
    seen = set()
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in seen:
            return False
        seen.add(w)
    return True


def anchor_R(ac):
    S, L, p = ac.S, ac.L, ac.p
    num = 0
    for d in range(1, L):
        for j in range(16):
            m = sum(1 for i in range(16) if S[(p - j - d + i) % L] == ac.S[(p - j + i) % L])
            num += 57 ** m
    return Fr(num, 60 ** 16)


def adj_runs(S, p, cap=15):
    L = len(S)
    alpha, beta = {}, {}
    for ch in ALPH:
        k = 0
        while k < cap and S[(p - 1 - k) % L] == ch:
            k += 1
        alpha[ch] = k
        k = 0
        while k < cap and S[(p + 1 + k) % L] == ch:
            k += 1
        beta[ch] = k
    return alpha, beta


def dec_str(x, k):
    """Exact decimal expansion of a Fraction truncated (for display)."""
    sign = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    rem = x - ip
    out = []
    for _ in range(k):
        rem *= 10
        d = rem.numerator // rem.denominator
        out.append(str(d))
        rem -= d
    return sign + str(ip) + "." + "".join(out)


def pin(displayed, exact, k, what):
    """The displayed k-decimal value is the rounding of the exact value."""
    q = Fr(displayed.replace("+", ""))
    ok = abs(q - exact) <= Fr(1, 2 * 10 ** k) + Fr(1, 10 ** (k + 6))
    check(ok, "[pin] %s: displayed %s, exact %s" % (what, displayed, dec_str(exact, k + 3)))
    return ok


# =========================================================================== [0]
print("== [0] constants and the route arithmetic")
Q19 = Fr(19, 20)
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
check(P_LOC == Q19 ** 16 * Fr(7, 4), "[0] p_loc = (19/20)^16 * 7/4")
check(P_LOC == 16 * Q19 ** 16 - 15 * Q19 ** 17, "[0] p_loc = 16 q^16 - 15 q^17")
check(Fr(77, 100) < P_LOC < Fr(78, 100), "[0] 0.77 < p_loc < 0.78")
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln 2 bracket pins 0.693147")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln 400 bracket pins 5.991")
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
      "[0] c = 2 - 2 p_loc + 1/10 in (0.5595, 0.5596); c = " + dec_str(C_THR, 9))
S_LO2 = LN2_LO / 800   # lower bound for s^2 at L = 400
S_HI2 = LN2_HI / 800
check(Fr(29435, 10 ** 6) ** 2 < S_LO2 and S_HI2 < Fr(29436, 10 ** 6) ** 2,
      "[0] 0.029435 < s = sqrt(ln 2/800) < 0.029436 (the note's 0.029434 is one digit off)")
check(Fr(29434, 10 ** 6) ** 2 < S_LO2, "[0] 0.029434 is below s")
# the side-condition branch is empty: X <= s and X > 0 and 2L X^2 > ln 2 is impossible
check(Fr(2943, 100000) ** 2 * 800 < LN2_LO and Fr(2945, 100000) ** 2 * 800 > LN2_HI,
      "[0] 2L X^2 > ln 2 forces X > s on X >= 0 (bracketed at X = 0.02943/0.02945)")
check(Fr(55955, 100000) < C_THR and C_THR < Fr(55956, 100000),
      "[0] c to five digits")
# the band bounds of Theorem 2.1
check(Fr(1, 3) - Fr(1, 10) > Fr(2333, 10000), "[0] band: P - 1/10 > 0.2333 for P > 1/3")
BAND = 2 * P_LOC - Fr(5891, 10000) - Fr(1, 10)
check(Fr(8513, 10000) < BAND < Fr(8514, 10000),
      "[0] band: 2 p_loc - 0.5891 - 1/10 = %s in (0.8513, 0.8514)" % dec_str(BAND, 9))
check(BAND > 0, "[0] the available P_0 upper bounds stay positive on the band")
# c and the 1/3 evaluation of Corollary 3.2
check((Fr(29435, 10 ** 6) - Fr(1, 3) + C_THR) / 2 < Fr(12783, 100000),
      "[0] (s - 1/3 + c)/2 < 0.12783")
# Q <= 1 - p_loc gives Psi_0 >= P - c (the repaired located step R-O5R7-2)
check(Fr(2, 5) - 2 * (1 - P_LOC) - Fr(1, 10) == Fr(2, 5) - C_THR,
      "[0] Q = 1 - p_loc gives Psi_0 = P - c exactly")
check(Fr(2, 5) - 2 * Fr(23, 100) - Fr(1, 10) < Fr(2, 5) - C_THR,
      "[0] Q above 1 - p_loc loses the P - c bound")
# the ceiling tuple of the merged res7 audit (with the repaired Q step)
P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
S1_T = SS_T - SG_T
Q_T = P_T - P0_T
check(P0_T >= P_LOC - SG_T and P0_T >= P_T - S1_T and P_T <= P_LOC + S1_T
      and 2 * P0_T - P_T >= P_LOC - SS_T and P0_T <= min(P_T, P_LOC),
      "[0] ceiling tuple satisfies every located bound")
check(P_T > Fr(1, 3) and 2 * P0_T - P_T - Fr(1, 10) == 0,
      "[0] ceiling tuple has P > 1/3 and Psi_0 = 0")
check(Q_T <= 1 - P_LOC, "[0] ceiling tuple: Q = P - P_0 <= 1 - p_loc")
check(P_LOC - SS_T - Fr(1, 10) < 0 and 0 >= P_LOC - SS_T - Fr(1, 10),
      "[0] ceiling tuple: Phi < 0 with the joint-law inequality at equality")

# =========================================================================== [A]
print("== [A] exact toys against brute force; Lemma 3.1; the Corollary 3.2 chain")
TOYS = [("AACAA", 2), ("AACAGC", 3), ("ACACG", 2), ("ACACCG", 2), ("AACAAAA", 3)]
for truth, wt in TOYS:
    ac = Anchor(truth, wt)
    Pd = brute_masses(ac)
    D, Wtr = dense_trace(ac)
    den = 60 ** ac.L
    check(all(Fr(D[o], den) == Pd.get(o, Fr(0)) for o in range(ac.L)),
          "[A] %s w=%d: dense trace = P[located at o] at every o" % (truth, wt))
    mg = word_margins(ac, Pd, rmin=wt)
    check(mg["psi"] == mg["psi0"] + 2 * mg["T_exact"],
          "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (truth, wt))
    check(mg["T_run"] <= mg["T_exact"],
          "[A] %s w=%d: T_run <= T_exact" % (truth, wt))
    check(mg["Tau"] <= mg["T_run"],
          "[A] %s w=%d: Tau <= T_run" % (truth, wt))
    ok = True
    for r in range(wt, ac.L - wt + 1):
        base = ac.Z[r]
        good = [d for d in range(1, ac.L) if ac.Z[(r - d) % ac.L] == base]
        Gp = sum(Pd.get(d, Fr(0)) for d in good)
        if Gp < mg["Tau_r"][r]:
            ok = False
    check(ok, "[A] %s w=%d: min(A_m, B_m) <= G'_r at every counter" % (truth, wt))
for truth, wt in [("AACAG", 2), ("AACAAG", 2), ("AACAGCT", 2)]:
    ac = Anchor(truth, wt)
    Pd, f, J = brute_masses(ac, full=True)
    hd = HitDP(ac)
    check(all(hd.f(sig) == f.get(sig, Fr(0)) for sig in range(ac.L)),
          "[A] %s w=%d: f(sigma) = brute force at every sigma" % (truth, wt))
    smax = ac.L - (2 * wt - 1) - 1   # span 2w-1+|s| < L: each position once
    check(smax >= 1 and all(hd.joint(s) == J.get(s, Fr(0)) for s in range(1, smax + 1))
          and all(hd.joint(-s) == J.get((-s) % ac.L, Fr(0)) for s in range(1, smax + 1)),
          "[A] %s w=%d: J(0,s) = brute force for 1 <= |s| <= %d" % (truth, wt, smax))
for truth, wt in [("AACAG", 2), ("AACAAG", 2), ("ACAGT", 2)]:
    ac = Anchor(truth, wt)
    Pd = brute_masses(ac)
    L = ac.L
    far = [q for q in range(L) if ac.cnt[truth[q]] == 1 and q != ac.p
           and min((q - ac.p) % L, (ac.p - q) % L) >= wt]
    check(bool(far), "[A] %s w=%d: far-singleton premise nonempty" % (truth, wt))
    mg = word_margins(ac, Pd, rmin=wt)
    if far:
        check(mg["T_exact"] == 0 and mg["psi"] == mg["psi0"],
              "[A] %s w=%d: far singleton gives T_exact = 0 and Psi = Psi_0"
              % (truth, wt))
# Lemma 3.1: the case analysis for every run length, with generic positive weights
ok_case = True
ok_empty = True
for ln in range(1, 40):
    m = (ln - 1) // 2
    Aw = [0] * (ln + 1)
    Bw = [0] * (ln + 1)
    for d in range(1, ln + 1):
        Aw[d] = Aw[d - 1] + d
        Bw[d] = Bw[d - 1] + (2 * d + 1)
    for j in range(ln):
        if not (Aw[j] + Bw[ln - 1 - j] >= min(Aw[m], Bw[m])):
            ok_case = False
        if m < j < ln - 1 - m:
            ok_empty = False
check(ok_case, "[A] Lemma 3.1 case analysis: A_j + B_{len-1-j} >= min(A_m, B_m) for every len, j")
check(ok_empty, "[A] Lemma 3.1: the 'remaining case' m < j < len-1-m is empty for every len")
# Corollary 3.2 chain: Psi_0 >= P - c entails (s - Psi_0)/2 <= (s - P + c)/2
ok = True
for i in range(1, 40):
    P = Fr(i, 40)
    psi0 = P - C_THR + Fr(i % 7, 100)
    if psi0 >= P - C_THR:
        if not ((Fr(29435, 10 ** 6) - psi0) / 2 <= (Fr(29435, 10 ** 6) - P + C_THR) / 2):
            ok = False
check(ok, "[A] Corollary 3.2: Psi_0 >= P - c gives (s - Psi_0)/2 <= (s - P + c)/2")
# the 'in particular' step is not valid: min(A,B) <= M does not give A + B <= 2M
Aa, Bb, Mm = Fr(1, 100), Fr(2, 10), Fr(25, 1000)
check(min(Aa, Bb) <= Mm and Aa + Bb > 2 * Mm,
      "[A] min(A,B) <= M does NOT imply A + B <= 2M (A=0.01, B=0.2, M=0.025)")


# ------------------------------------------------------------ the search family
FAMILY_ALL = [
    ("F_02_155", "A" * 2 + "C" + "G" * 155 + "T" * 242),
    ("F_14_152", "A" * 14 + "C" + "G" * 152 + "T" * 233),
    ("F_26_140", "A" * 26 + "C" + "G" * 140 + "T" * 233),
    ("N_02_154", "A" * 2 + "C" + "G" * 154 + "T" * 243),
    ("N_02_160", "A" * 2 + "C" + "G" * 160 + "T" * 237),
    ("N_02_168", "A" * 2 + "C" + "G" * 168 + "T" * 229),
    ("N5_02_150_12", "A" * 2 + "C" + "G" * 150 + "T" * 120 + "G" * 12 + "T" * 115),
    ("ACA_b40", "A" * 2 + "C" + "A" * 40 + "G" + "T" * 356),
    ("X6080", "A" * 60 + "C" + "G" * 80 + "T" * 259),
]
RUN_PIN = {
    "F_02_155": (("A", 2), ("C", 1), ("G", 155), ("T", 242)),
    "F_14_152": (("A", 14), ("C", 1), ("G", 152), ("T", 233)),
    "F_26_140": (("A", 26), ("C", 1), ("G", 140), ("T", 233)),
    "N_02_154": (("A", 2), ("C", 1), ("G", 154), ("T", 243)),
    "N_02_160": (("A", 2), ("C", 1), ("G", 160), ("T", 237)),
    "N_02_168": (("A", 2), ("C", 1), ("G", 168), ("T", 229)),
    "N5_02_150_12": (("A", 2), ("C", 1), ("G", 150), ("T", 120), ("G", 12), ("T", 115)),
    "ACA_b40": (("A", 2), ("C", 1), ("A", 40), ("G", 1), ("T", 356)),
    "X6080": (("A", 60), ("C", 1), ("G", 80), ("T", 259)),
}
DEFAULT_NAMES = ["N_02_160", "N5_02_150_12", "N_02_168"]
USE_FULL = "--full" in sys.argv
if USE_FULL:
    DEFAULT_NAMES = DEFAULT_NAMES + ["X6080"]
WORDS = dict(FAMILY_ALL)
SEL = [nm for nm in WORDS if nm in DEFAULT_NAMES]
L = 400

# the note's table, as printed (cells parsed exactly in [E])
NOTE_TABLE = {
    "F_02_155": ("0.325260271845550", "0.231896973687594", "+0.038534", "+0.038735 (156)", "0.000101", "0.000101", "12", "no", "yes", "no"),
    "F_14_152": ("0.332255267229178", "0.238274768473549", "+0.044294", "+0.044475 (153)", "0.000090", "0.000090", "6", "no", "yes", "no"),
    "F_26_140": ("0.339216144555003", "0.247869691599691", "+0.056523", "+0.079108 (374)", "0.011292", "0.011292", "3", "yes", "yes", "no"),
    "N_02_154": ("0.327535823136539", "0.233961433842825", "+0.040387", "+0.040590 (155)", "0.000102", "0.000102", "9", "no", "yes", "no"),
    "N_02_160": ("0.314100731893329", "0.221844729150027", "+0.029589", "+0.029780 (161)", "0.000096", "0.000096", "408", "no", "yes", "no"),
    "N_02_168": ("0.296982453698633", "0.206659592435724", "+0.016337", "+0.016513 (169)", "0.000088", "0.000088", "none", "no", "no", "no"),
    "N5_02_150_12": ("0.336800391805835", "0.242417224682044", "+0.048034", "+0.048237 (151)", "0.000073", "0.000102", "4", "yes", "yes", "no"),
    "ACA_b40": ("0.688802243541796", "0.619749012439114", "+0.450696", "+0.450696 (41)", "0.000000", "0.000000", "3", "no (`RED`)", "yes", "no"),
    "X6080": ("0.410281486946032", "0.313971852066425", "+0.117662", "+0.199429 (340)", "0.040883", "0.040883", "3", "yes", "yes", "no"),
}
NOTE_TABLE2 = {   # S_sum, Phi, Sigma0, S1, p_loc - Sigma0, P_0
    "F_02_155": ("1.083084114", "-0.412862444", "0.813633164", "0.269450950", "-0.043411494", "0.231896974"),
    "F_14_152": ("1.059521466", "-0.389299796", "0.795364212", "0.264157254", "-0.025142542", "0.238274768"),
    "F_26_140": ("1.051808977", "-0.381587307", "0.770823462", "0.280985514", "-0.000601792", "0.247869692"),
    "N_02_154": ("1.075358078", "-0.405136408", "0.807682404", "0.267675675", "-0.037460733", "0.233961434"),
    "N_02_160": ("1.121714294", "-0.451492624", "0.843386966", "0.278327329", "-0.073165296", "0.221844729"),
    "N_02_168": ("1.183522582", "-0.513300912", "0.890993049", "0.292529534", "-0.120771378", "0.206659592"),
    "N5_02_150_12": ("1.044402296", "-0.374180626", "0.783839589", "0.260562707", "-0.013617919", "0.242417225"),
    "ACA_b40": ("0.228861398", "+0.441360272", "0.153833750", "0.075027648", "+0.616387920", "0.619749012"),
    "X6080": ("0.850870194", "-0.180648524", "0.614381772", "0.236488422", "+0.155839898", "0.313971852"),
}

# ========================================================================== [B]
print("== [B] structural facts of the audited words")
for nm, S in FAMILY_ALL:
    ac0 = Anchor(S)
    check(len(S) == 400 and ac0.c == "C" and ac0.p == S.index("C")
          and primitive(S) and not h16_distinct(S)
          and cyclic_runs(S) == RUN_PIN[nm],
          "[B] %s: L = 400, SING with c* = C, primitive, outside H^(16), exact runs" % nm)
    R0 = anchor_R(ac0)
    check(R0 > Fr(3, 8), "[B] %s R > 3/8 (R = %s)" % (nm, dec_str(R0, 12)))
    if nm == "X6080":
        pin("0.868946825139", R0, 12, "X6080 R as displayed")
F15 = fj_sequence(320, {15})
Fclean = fj_sequence(200, set(range(16)))
ACS = {}
for nm in SEL:
    S = WORDS[nm]
    ac = Anchor(S)
    ACS[nm] = ac
    check(len(S) == 400, "[B] %s has length 400" % nm)
    check(ac.c == "C" and S.count("C") == 1, "[B] %s SING with c* = C" % nm)
    check(ac.p == S.index("C"), "[B] %s p = index of C" % nm)
    check(primitive(S), "[B] %s primitive" % nm)
    check(not h16_distinct(S), "[B] %s outside H^(16)" % nm)
    check(cyclic_runs(S) == RUN_PIN[nm], "[B] %s exact cyclic runs" % nm)
    R = anchor_R(ac)
    check(R > Fr(3, 8), "[B] %s R > 3/8 (R = %s)" % (nm, dec_str(R, 12)))
    alpha, beta = adj_runs(S, ac.p)
    runs = cyclic_runs(S)
    for a in ALPH:
        if a == ac.c or alpha[a] + beta[a] < 15:
            continue
        Mv = m_threshold(alpha[a], beta[a])
        check(all(rl < Mv for ch, rl in runs if ch == a),
              "[B] %s ARC fails exactly: every %s-run < M(%d,%d) = %d"
              % (nm, a, alpha[a], beta[a], Mv))
    for a1 in ALPH:
        for a2 in ALPH:
            if a1 == ac.c or a2 == ac.c or alpha[a1] < 15 or beta[a2] < 15:
                continue
            t1, t2 = S.count(a1), S.count(a2)
            check(F15[t1] * F15[t2] * 3 > 60 ** (t1 + t2),
                  "[B] %s SPLITF' fails for (%s,%s)" % (nm, a1, a2))
    for a in ALPH:
        if a == ac.c or not (alpha[a] == 15 and beta[a] == 15):
            continue
        tot = S.count(a)
        for l1 in range(1, tot):
            check(Fclean[l1] * Fclean[tot - l1] * 3 > 60 ** tot,
                  "[B] %s SPLITCLEAN' fails at (%d,%d) of %s" % (nm, l1, tot - l1, a))
# the F_J thresholds used by the merged record
check(F15[291] * 3 > 60 ** 291 and F15[292] * 3 <= 60 ** 292,
      "[B] M(15,0) = 292")
check(Fclean[168] * 3 > 60 ** 168 and Fclean[169] * 3 <= 60 ** 169,
      "[B] M(15,15) = 169")
check(all(F15[m] * 60 >= F15[m + 1] for m in range(300)), "[B] F nonincreasing")
check(all(Fclean[m] * 60 >= Fclean[m + 1] for m in range(174)),
      "[B] Fclean nonincreasing")

# ========================================================================== [C]
print("== [C] exact located masses by CRT over my own prime set below 4.6e6")
PRIME_TOP = 4599999
NEED_BITS = (60 ** 400).bit_length()
PRIMES, PMOD = primes_below(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** 400, "[C] prime product exceeds 60^400 (2363 bits)")
check(min(PRIMES) > 4199989,
      "[C] prime set disjoint from the packet's [4198333, 4199989] (above it)")
check(max(PRIMES) < 5998451,
      "[C] prime set below 5998451, the lowest prime of any O5 set on record")
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()))
for nm in SEL:
    check(ACS[nm].n * max(PRIMES) ** 2 < 2 ** 53,
          "[C] %s exactness bound n p^2 < 2^53 for the matrix products (n = %d)"
          % (nm, ACS[nm].n))
    check(ACS[nm].n ** 2 * max(PRIMES) ** 2 < 2 ** 63,
          "[C] %s int64 trace accumulation n^2 p^2 < 2^63 (never in float64)" % nm)

CACHE_DIR = os.environ.get("O5R9A_CACHE")


def residue_worker(task):
    nm, S, primes, cache_dir = task
    ac = Anchor(S)
    cpath = os.path.join(cache_dir, nm + ".jsonl") if cache_dir else None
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
            r, Wp = mod_trace(ac, p)
            if Wp != known[p]["W"] or list(map(int, r)) != known[p]["res"]:
                known = {}
                break
    fh = None
    if cpath:
        os.makedirs(cache_dir, exist_ok=True)
        fh = open(cpath, "a")
    out = {}
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        r, Wp = mod_trace(ac, p)
        out[p] = (list(map(int, r)), Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": p, "W": Wp, "res": out[p][0]}) + "\n")
            fh.flush()
    if fh:
        fh.close()
    return nm, out


TASKS = [(nm, WORDS[nm], PRIMES, CACHE_DIR) for nm in SEL]
RAW = {}
NWORK = min(2, len(TASKS))
t0 = time.time()
with concurrent.futures.ProcessPoolExecutor(max_workers=NWORK) as ex:
    for nm, out in ex.map(residue_worker, TASKS):
        RAW[nm] = out
print("   residue pass %.1fs with %d worker processes" % (time.time() - t0, NWORK))


def u_star(Lw, X):
    """Least u >= 3 with the union condition at X, or None (rigorous brackets)."""
    if X <= 0:
        return None
    A = 2 * Lw * X * X
    if A <= LN2_LO:
        return None
    check(A > LN2_LO, "[C] u*: A above the ln 2 bracket")
    u = 3
    while u < 10 ** 6 and 2 * Lw * (u + 2) * X * X < LN400_HI + (u + 3) * LN2_HI:
        u += 1
    if u >= 10 ** 6:
        return None
    check(2 * Lw * (u + 2) * X * X >= LN400_HI + (u + 3) * LN2_HI,
          "[C] u* = %d satisfies the union condition" % u)
    if u > 3:
        check(2 * Lw * (u + 1) * X * X < LN400_LO + (u + 2) * LN2_LO,
              "[C] u* = %d is minimal (u*-1 fails)" % u)
    return u


EX = {}
for nm in SEL:
    ac = ACS[nm]
    Lw = ac.L
    D = []
    for o in range(Lw):
        x, M = crt([RAW[nm][p][0][o] for p in PRIMES], PRIMES, 60 ** Lw)
        check(M > 60 ** Lw, "[C] %s origin %d: CRT modulus exceeds 60^L" % (nm, o))
        check(0 <= x < 60 ** Lw, "[C] %s origin %d: value in its a priori range" % (nm, o))
        D.append(x)
    Wint, _ = crt([RAW[nm][p][1] for p in PRIMES], PRIMES, 60 ** Lw)
    check(Wint < 60 ** Lw, "[C] %s W in its a priori range" % nm)
    N = sum(D)
    check(0 < N < 60 ** Lw, "[C] %s 0 < N < 60^L" % nm)
    Pd = {d: Fr(D[d], 60 ** Lw) for d in range(Lw)}
    mg = word_margins(ac, Pd, rmin=16)
    ex = dict(D=D, N=N, W=Wint, P=mg["P"], P0=mg["P0"], psi0=mg["psi0"],
              psi=mg["psi"], M=mg["M"], Gex=mg["Gex"], T_run=mg["T_run"],
              T_exact=mg["T_exact"], Tau=mg["Tau"], argmin=min(mg["M"], key=mg["M"].get))
    EX[nm] = ex
    check(all(mg["M"][r] == mg["psi0"] + 2 * mg["Gex"][r] for r in mg["M"]),
          "[C] %s M_r = Psi_0 + 2 G'_r at every counter" % nm)
    check(mg["psi"] == mg["psi0"] + 2 * mg["T_exact"],
          "[C] %s Psi = Psi_0 + 2 T_exact" % nm)
    check(mg["T_run"] <= mg["T_exact"], "[C] %s T_run <= T_exact" % nm)
    check(mg["Tau"] <= mg["T_run"], "[C] %s Tau <= T_run" % nm)
    ex["u_star"] = u_star(Lw, mg["psi"])
    ex["RED_pos"] = mg["psi0"] > 0
    ex["RED_exact"] = ex["u_star"] is not None
    if 2 * Lw * mg["psi"] ** 2 > LN2_HI:
        check(ex["RED_exact"], "[C] %s 2L Psi^2 > ln 2 implies RED_exact" % nm)
    if 2 * Lw * mg["psi"] ** 2 < LN2_LO:
        check(not ex["RED_exact"], "[C] %s 2L Psi^2 < ln 2 implies not RED_exact" % nm)
    ex["above_gate"] = 3 * N > 60 ** Lw
    if ex["above_gate"]:
        check(mg["psi"] ** 2 > S_HI2,
              "[C] %s above the gate: Psi > s (Psi^2 > ln 2/800)" % nm)
    if mg["psi"] ** 2 < S_LO2:
        check(not ex["above_gate"],
              "[C] %s Psi < s only below the gate (P <= 1/3)" % nm)
    ex["far"] = any(ac.cnt[ac.S[q]] == 1 and q != ac.p
                    and min((q - ac.p) % Lw, (ac.p - q) % Lw) >= 16 for q in range(Lw))
    if ex["far"]:
        check(mg["T_exact"] == 0 and mg["psi"] == mg["psi0"],
              "[C] %s far singleton: T_exact = 0 and Psi = Psi_0" % nm)
    # the exact table row of the note
    row = NOTE_TABLE[nm]
    pin(row[0], ex["P"], 15, "%s table P" % nm)
    pin(row[1], ex["P0"], 15, "%s table P_0" % nm)
    pin(row[2], ex["psi0"], 6, "%s table Psi_0" % nm)
    m = re.match(r"^([+-]\d+\.\d+) \((\d+)\)$", row[3])
    pin(m.group(1), ex["psi"], 6, "%s table Psi" % nm)
    check(int(m.group(2)) == ex["argmin"],
          "[C] %s table Psi argmin r = %d (mine %d)" % (nm, int(m.group(2)), ex["argmin"]))
    pin(row[4], ex["T_run"], 6, "%s table T_run" % nm)
    pin(row[5], ex["T_exact"], 6, "%s table T_exact" % nm)
    check(row[6] == ("none" if ex["u_star"] is None else str(ex["u_star"])),
          "[C] %s table u* = %s (mine %s)" % (nm, row[6], ex["u_star"]))
    print("   %s: P = %s  P_0 = %s  Psi_0 = %s  Psi = %s (r=%d)  T_exact = %s  u* = %s"
          % (nm, dec_str(ex["P"], 9), dec_str(ex["P0"], 9), dec_str(ex["psi0"], 6),
             dec_str(ex["psi"], 6), ex["argmin"], dec_str(ex["T_exact"], 6), ex["u_star"]))

# ========================================================================== [D]
print("== [D] exact S_sum, Phi, Sigma0, S1 by my own DPs")
for nm in SEL:
    ac = ACS[nm]
    Lw = ac.L
    ex = EX[nm]
    hd = HitDP(ac)
    check(hd.f(0) == P_LOC, "[D] %s f(0) = p_loc exactly" % nm)
    S_sum = sum(hd.f(sig) for sig in range(1, Lw))
    Phi = P_LOC - S_sum - Fr(1, 10)
    J_near = sum(hd.joint(ss) for sig in range(1, 31) for ss in (sig, -sig))
    S_far = sum(hd.f(sig) for sig in range(31, Lw - 30))
    Sigma0 = J_near + P_LOC * S_far
    S1 = S_sum - Sigma0
    ex.update(S_sum=S_sum, Phi=Phi, Sigma0=Sigma0, S1=S1)
    check(ex["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % nm)
    check(S1 >= ex["P"] - ex["P0"], "[D] %s S1 >= Q = P - P_0" % nm)
    check(ex["P"] - ex["P0"] <= 1 - P_LOC, "[D] %s Q <= 1 - p_loc" % nm)
    ex["RED"] = False
    ex["u_Phi"] = None
    if Phi > 0 and 2 * Lw * Phi ** 2 > LN2_HI:
        uu = 3
        while uu < 10 ** 6 and 2 * Lw * (uu + 2) * Phi ** 2 < LN400_HI + (uu + 3) * LN2_HI:
            uu += 1
        ex["u_Phi"] = uu
        check(uu < 10 ** 6 and 2 * Lw * (uu + 2) * Phi ** 2 >= LN400_HI + (uu + 3) * LN2_HI,
              "[D] %s the Phi certificate satisfies the union condition at u = %d" % (nm, uu))
        ex["RED"] = True
    if Phi > 0 and 2 * Lw * Phi ** 2 < LN2_LO:
        check(not ex["RED"], "[D] %s Phi > 0 but 2L Phi^2 < ln 2: not RED" % nm)
    ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
    ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
    if ex["RES3"]:
        check(ex["psi0"] <= Fr(29436, 10 ** 6), "[D] %s RES3 => Psi_0 <= s" % nm)
        check(ex["P"] <= Fr(5891, 10000), "[D] %s RES3 => P <= 0.5891" % nm)
        check(ex["P0"] <= Fr(3593, 10000), "[D] %s RES3 => P_0 <= 0.3593" % nm)
        check(2 * Lw * ex["psi"] ** 2 <= LN2_HI, "[D] %s RES3 => 2L Psi^2 <= ln 2" % nm)
    row = NOTE_TABLE2[nm]
    pin(row[0], S_sum, 9, "%s table S_sum" % nm)
    pin(row[1], Phi, 9, "%s table Phi" % nm)
    pin(row[2], Sigma0, 9, "%s table Sigma0" % nm)
    pin(row[3], S1, 9, "%s table S1" % nm)
    pin(row[4], P_LOC - Sigma0, 9, "%s table p_loc - Sigma0" % nm)
    pin(row[5], ex["P0"], 9, "%s table P_0" % nm)
    # the note's classifications
    cell = NOTE_TABLE[nm][7]
    if cell == "no (`RED`)":
        check(ex["RED"], "[D] %s the note's RED cell" % nm)
    else:
        check(("yes" if ex["RES2"] else "no") == cell,
              "[D] %s the note's RES'' cell" % nm)
    check(("yes" if ex["RED_exact"] else "no") == NOTE_TABLE[nm][8],
          "[D] %s the note's RED_exact cell" % nm)
    check(("yes" if ex["RES3"] else "no") == NOTE_TABLE[nm][9],
          "[D] %s the note's RES''' cell" % nm)
    # the note's summary statements, on this word
    if nm == "N_02_160":
        check(ex["P"] < Fr(1, 3), "[D] N_02_160 is below the gate")
        check(ex["psi"] ** 2 > S_HI2, "[D] N_02_160 Psi > s")
        check(Fr(1, 3) - ex["P"] > Fr(19232, 10 ** 6)
              and Fr(1, 3) - ex["P"] < Fr(19233, 10 ** 6),
              "[D] N_02_160 1/3 - P = 0.019232... shows as 0.019233")
        check(ex["psi"] - Fr(294354, 10 ** 7) > Fr(344, 10 ** 6)
              and ex["psi"] - Fr(294352, 10 ** 7) < Fr(345, 10 ** 6),
              "[D] N_02_160 0.000344 < Psi - s < 0.000345 (the note's 0.000346 uses s = 0.029434)")
    if nm == "N_02_168":
        check(ex["P"] < Fr(1, 3), "[D] N_02_168 is below the gate")
        check(ex["psi"] ** 2 < S_LO2, "[D] N_02_168 Psi < s")
    # Remark 3.2a: Tau = T_run, and the condition with room
    ex["tau_eq_trun"] = ex["Tau"] == ex["T_run"]
    ex["cond_room"] = Fr(2, 1) * ex["Tau"] <= Fr(29436, 10 ** 6) - ex["psi0"]
    print("   %s: S_sum = %s  Phi = %s  Sigma0 = %s  S1 = %s"
          % (nm, dec_str(S_sum, 9), dec_str(Phi, 9), dec_str(Sigma0, 9), dec_str(S1, 9)))
    print("       p_loc - Sigma0 = %s  P_0 = %s  RED = %s  RES2 = %s  RED_exact = %s  RES3 = %s  Tau = T_run: %s"
          % (dec_str(P_LOC - Sigma0, 9), dec_str(ex["P0"], 9), ex["RED"], ex["RES2"],
             ex["RED_exact"], ex["RES3"], ex["tau_eq_trun"]))

# ========================================================================== [E]
print("== [E] exact pins of the note's statements and the O5 gap-map paragraph")
ROOT = pathlib.Path(__file__).resolve().parent
NOTE_TEXT = (ROOT / "x10-o5-res9-506.md").read_text()
MAP_TEXT = (ROOT / "m2-gap-map-506.md").read_text()


def table_rows(text, ncols, names=None):
    names = SEL if names is None else names
    rows = {}
    for line in text.splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != ncols:
            continue
        nm = cells[0].strip("`")
        if nm in names:
            rows[nm] = cells
    return rows


def rows_ok(text, ncols, table):
    rows = table_rows(text, ncols)
    if set(rows) != set(SEL):
        return False, "rows %s != %s" % (sorted(rows), sorted(SEL))
    for nm in SEL:
        for i, (a, b) in enumerate(zip(rows[nm], ["`%s`" % nm] + list(table[nm]))):
            if a != b:
                return False, "%s cell %d: %r != %r" % (nm, i, a, b)
    return True, "every cell of %d rows" % len(rows)


ok, msg = rows_ok(NOTE_TEXT, 11, NOTE_TABLE)
check(ok, "[E] note family table: " + msg)
ok, msg = rows_ok(NOTE_TEXT, 7, NOTE_TABLE2)
check(ok, "[E] note second table: " + msg)

# mutations of a pinned cell, of a row name and of a classification cell
def mutate(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


first = SEL[0]
row = NOTE_TABLE[first]
bad = mutate(NOTE_TEXT, "| %s |" % row[1], "| %s |" % (row[1][:-1] + str(int(row[1][-1]) ^ 1)))
ok, _ = rows_ok(bad, 11, NOTE_TABLE)
check(not ok, "[E] M1 a one-digit mutation of a P cell is caught")
bad = mutate(NOTE_TEXT, "| `%s` |" % first, "| `%sZ` |" % first)
ok, _ = rows_ok(bad, 11, NOTE_TABLE)
check(not ok, "[E] M2 a renamed table row is caught")
bad = mutate(NOTE_TEXT, "| %s |" % row[4], "| %s |" % ("%+.6f" % (float(EX[first]["psi"]) + 1e-6)))
ok, _ = rows_ok(bad, 11, NOTE_TABLE)
check(not ok, "[E] M3 a one-digit mutation of a Psi cell is caught")
rowline = "| " + " | ".join(["`%s`" % first] + list(NOTE_TABLE[first])) + " |"
if rowline in NOTE_TEXT and "| no |" in rowline:
    bad = mutate(NOTE_TEXT, rowline, rowline.replace("| no |", "| yes |", 1))
    ok, _ = rows_ok(bad, 11, NOTE_TABLE)
    check(not ok, "[E] M4 a classification cell mutation is caught")


def map_label_ok(text):
    m = re.search(r"^ENTRY E23\n(.*?)(?:\n\n|\Z)", text, re.M | re.S)
    if not m:
        return False, "ENTRY E23 not found"
    lab = re.search(r"^LABEL: (.*)$", m.group(1), re.M)
    node = re.search(r"^NODE: (.*)$", m.group(1), re.M)
    if not lab or not node:
        return False, "E23 has no LABEL/NODE"
    return (node.group(1).strip() == "X10' slice (P-sound) at B=L"
            and lab.group(1).strip() == "OPEN"), "E23 LABEL: %s" % lab.group(1)


ok, msg = map_label_ok(MAP_TEXT)
check(ok, "[E] gap map O5 entry: " + msg)
bad = mutate(MAP_TEXT, "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: OPEN",
             "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: CLOSED")
ok, _ = map_label_ok(bad)
check(not ok, "[E] M5 the O5 LABEL OPEN -> CLOSED mutation is caught")


def gap_decimals(text):
    m = re.search(r"\*\*Progress, not a closure \(2026-12-18, O5 res9 packet; "
                  r"unaudited\)\.\*\*(.*?)(?=\n\n)", text, re.S)
    if not m:
        return None
    return re.findall(r"-?\d+\.\d+", m.group(1))


decs = gap_decimals(MAP_TEXT)
check(decs is not None, "[E] the O5 res9 progress paragraph is found")
if "N_02_160" in EX:
    expected_decs = ["%.6f" % float(EX["N_02_160"]["P"]),
                     "%.6f" % float(EX["N_02_160"]["psi"])]
    check(decs == expected_decs,
          "[E] gap-map res9 decimals %r == %r" % (decs, expected_decs))
    bad = mutate(MAP_TEXT, expected_decs[0], "0.314102")
    check(gap_decimals(bad) != expected_decs,
          "[E] M6 a one-digit mutation of a gap-map decimal is caught")
# the gap-map paragraph is labelled unaudited until the audit paragraph is added
check("O5 res9 packet; unaudited" in MAP_TEXT or "O5 res9 packet; unaudited" in MAP_TEXT,
      "[E] the O5 res9 progress paragraph carries its packet label")

# aggregate pins of the note's summary sentences against its own table (all rows)
tab = table_rows(NOTE_TEXT, 11, WORDS)
above = [nm for nm, c in tab.items() if Fr(c[1]) > Fr(1, 3)]
check(sorted(above) == sorted(["F_26_140", "N5_02_150_12", "ACA_b40", "X6080"]),
      "[E] exactly four family words are above the gate (table): %s" % sorted(above))
check(all(tab[nm][9] == "yes" for nm in above),
      "[E] every above-gate word is displayed as RED_exact")
check(min(Fr(tab[nm][4].split()[0]) for nm in above) == Fr("0.048237"),
      "[E] the smallest above-gate margin displayed is +0.048237")
check(all(tab[nm][10] == "no" for nm in tab),
      "[E] no family word is displayed as RES" + "'''")
check(tab["N_02_160"][1] == "0.314100731893329" and tab["N_02_160"][4].startswith("+0.029780"),
      "[E] N_02_160 displayed as P = 0.314100731893329, Psi = +0.029780")
check(tab["N_02_168"][4].startswith("+0.016513"),
      "[E] N_02_168 displayed as Psi = +0.016513")
tab2 = table_rows(NOTE_TEXT, 7, WORDS)
poor = [nm for nm, c in tab2.items() if Fr(c[5]) <= 0]
check(len(poor) == 7, "[E] p_loc - Sigma0 <= 0 displayed on seven words")
check(tab2["N_02_168"][5] == "-0.120771378",
      "[E] the deepest floor is -0.120771378 on N_02_168")
s1fail = [nm for nm, c in tab2.items() if Fr(c[4]) > 1 - P_LOC]
check(len(s1fail) == 8 and "ACA_b40" not in s1fail,
      "[E] S1 > 1 - p_loc displayed on eight words, ACA_b40 the exception")

# statement-level pins
for phrase in ["O5 stays **OPEN**", "The universal O5 statement stays **OPEN**"]:
    check(phrase in NOTE_TEXT, "[E] the note states %r" % phrase)
check("no member of `RES'''` and no word with `P > 1/3` and `Psi <= s`" in NOTE_TEXT
      or "no member of `RES'''` and no word with `P > 1/3` and\n  `Psi <= s`" in NOTE_TEXT,
      "[E] the note's search conclusion sentence is present")
if "N_02_160" in EX:
    front = "%.6f" % float(Fr(1, 3) - EX["N_02_160"]["P"])
    check(front == "0.019233", "[E] frontier gate distance 1/3 - P = 0.019233")
    check(front in NOTE_TEXT, "[E] the note displays the frontier distance")
    check(EX["N_02_160"]["psi"] ** 2 > S_HI2, "[E] N_02_160 has Psi > s")
    check(EX["N_02_160"]["P"] < Fr(1, 3), "[E] N_02_160 is below the gate")
if "N_02_168" in EX:
    check(EX["N_02_168"]["psi"] ** 2 < S_LO2, "[E] N_02_168 has Psi < s")
    check(EX["N_02_168"]["P"] < Fr(1, 3), "[E] N_02_168 is below the gate")
if "N5_02_150_12" in EX:
    check(EX["N5_02_150_12"]["P"] > Fr(1, 3), "[E] N5_02_150_12 is above the gate")
    check(EX["N5_02_150_12"]["psi"] > Fr(48236, 10 ** 6),
          "[E] N5_02_150_12 Psi = 0.048237 is the above-gate margin")
    check(EX["N5_02_150_12"]["psi"] ** 2 > (1635 ** 2 * S_LO2 / 10 ** 6),
          "[E] 0.048237 is above 1.635 s")
    check(EX["N5_02_150_12"]["psi"] ** 2 < (1645 ** 2 * S_HI2 / 10 ** 6),
          "[E] 0.048237 rounds to 1.64 s (below 1.645 s)")
# the two-sided run bound instance of Remark 3.2a is recorded exactly
for nm in SEL:
    ex = EX[nm]
    print("   %s: Tau = %s  T_run = %s  (Tau = T_run: %s)  (s - Psi_0)/2 = %s"
          % (nm, dec_str(ex["Tau"], 6), dec_str(ex["T_run"], 6), ex["tau_eq_trun"],
             dec_str((Fr(29436, 10 ** 6) - ex["psi0"]) / 2, 6)))

print("%d checks, %d failed" % (CHECKS, len(FAILS)))
print("OK" if not FAILS else "FAILED")
sys.exit(0 if not FAILS else 1)
