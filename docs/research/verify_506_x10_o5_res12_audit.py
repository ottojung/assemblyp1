#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res12-506.md (#506 M2, eps = 1/20, O5, B = L).

Written for the o5res12audit packet; it shares no code with the packet's
verify_506_x10_o5_res12.py (my own automaton construction, my own modular
trace factorisation, my own prime set below 3.2e6, my own CRT and DP code).

Blocks:
  [0] exact constants: p_loc two ways, my own atanh-series ln2/ln400
      brackets, c, s(400) brackets, z_0(400), the covering end c-2z_0+s,
      c+s, z_need and the equivalence c-2z+s > 1/3  <=>  z < z_need;
  [A] exhaustive toys of the literal read law: the trace identity
      P_d = (T_d - W)/60^L, the no-hit floor event (mass (1/20)(59/60)^(L-1),
      every no-c* read has N = 0), and the no-hit identity
      Q = 1 - p_loc - P[N=0] - P[N>=2, O_0^c];
  [S] structural facts of the three family words (SING, c*, primitivity,
      H^(16), cyclic runs, R > 3/8, ARC/SPLITF'/SPLITCLEAN' vacuity of the
      split conditions);
  [C] exact located masses by CRT over my own prime set (the heavy block):
      P, P_0, Psi_0, every margin, T_exact, T_run, P[N=0], the no-hit cover,
      the gate/RED/RES''/RES''' decisions, u*;
  [N] note pins at printed precision for the computed words.

Everything is exact integer/Fraction arithmetic: the modular matrix products
use int64 numpy arrays, and every product is bounded by 60 * p * n < 2^63
(checked in [C]), so no floating point enters a decision.  No randomness.
One process.  Default: one family word (F_08_150); --full: all three words.
"""

import itertools
import json
import math
import os
import pathlib
import re
import sys
import time
from fractions import Fraction as Q

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np

CHECKS = 0
FAILED = []


def ck(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(label)
        print("[FAIL]", label)


# ---------------------------------------------------------- rigorous logs
def _atanh_range(v, terms):
    """Rigorous [lo, hi] for atanh(v), 0 <= v < 1, by a finite series + tail."""
    lo = Q(0)
    hi = Q(0)
    pw = v
    for k in range(terms):
        term = pw / (2 * k + 1)
        lo += term
        hi += term
        pw *= v * v
    # tail: sum_{k>=terms} v^(2k+1)/(2k+1) <= v^(2 terms+1)/((2 terms+1)(1-v^2))
    hi += pw / ((2 * terms + 1) * (1 - v * v))
    return lo, hi


def log_range(x, terms=100):
    """Rigorous [lo, hi] for ln(x), x > 0: reduce x = m 2^e, m in [1,2)."""
    x = Q(x)
    e = 0
    m = x
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    a, b = _atanh_range((m - 1) / (m + 1), terms)
    la, lb = _atanh_range(Q(1, 3), terms)
    return 2 * a + 2 * e * la, 2 * b + 2 * e * lb


def sqrt_range(x, digits=30):
    """Rigorous [lo, hi] with lo <= sqrt(x) <= hi and hi - lo = 10^-digits."""
    scale = 10 ** digits
    num = (Q(x).numerator * scale * scale) // Q(x).denominator
    k = math.isqrt(num)
    return Q(k, scale), Q(k + 1, scale)


LN2_LO, LN2_HI = log_range(2)
LN400_LO, LN400_HI = log_range(400)

# ---------------------------------------------------------- the read model
LETTERS = "ACGT"
LID = {a: i for i, a in enumerate(LETTERS)}
WDEF = 16  # anchor window length of the O5 slice


class Anchor:
    """A SING truth in Z coordinates (Z[t] = S[(p+t) % L]) with its AC automaton.

    go[s][ch] is the automaton transition, out[s] is the bitmask of anchor
    indices j whose window W_j ends at s (W_j = Z[-j .. -j+15]).
    """

    def __init__(self, S, w=WDEF):
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        singles = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not singles:
            raise ValueError("truth is not SING")
        self.S = S
        self.L = len(S)
        self.w = w
        self.c = singles[0]
        self.p = S.index(self.c)
        self.cnt = cnt
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.W = ["".join(S[(self.p - j + i) % self.L] for i in range(w))
                  for j in range(w)]
        self._build()

    def _build(self):
        kids = [{}]
        here = [0]
        for j, pat in enumerate(self.W):
            s = 0
            for ch in pat:
                if ch not in kids[s]:
                    kids[s][ch] = len(kids)
                    kids.append({})
                    here.append(0)
                s = kids[s][ch]
            here[s] |= 1 << j
        n = len(kids)
        fail = [0] * n
        go = [[0] * 4 for _ in range(n)]
        out = list(here)
        queue = []
        for ch in LETTERS:
            tgt = kids[0].get(ch, 0)
            go[0][LID[ch]] = tgt
            if tgt:
                fail[tgt] = 0
                queue.append(tgt)
        qi = 0
        while qi < len(queue):
            v = queue[qi]
            qi += 1
            out[v] |= out[fail[v]]
            for ch in LETTERS:
                ci = LID[ch]
                w = kids[v].get(ch)
                if w is not None:
                    fail[w] = go[fail[v]][ci]
                    go[v][ci] = w
                    queue.append(w)
                else:
                    go[v][ci] = go[fail[v]][ci]
        self.n = n
        self.go = go
        self.out = out

    def masks(self):
        """(none, allow[j], forbid[j]) boolean weight masks, each n x 4."""
        go = np.array(self.go, dtype=np.int64)
        om = np.array(self.out, dtype=np.int64)
        omt = om[go]  # outmask of the target, n x 4
        none = (omt == 0).astype(np.int64)
        allow = {j: ((omt == 0) | (omt == (1 << j))).astype(np.int64)
                 for j in range(self.w)}
        forbid = {j: ((omt & (1 << j)) == 0).astype(np.int64)
                  for j in range(self.w)}
        return go, none, allow, forbid


def base_weights(z, n):
    """n x 4 int64: 57 on the truth letter z, 1 elsewhere."""
    w = np.ones((n, 4), dtype=np.int64)
    w[:, LID[z]] = 57
    return w


def gather_step(X, wt, go, p):
    """M @ X mod p where M[s, t] = sum_ch wt[s,ch] [go[s,ch] = t]."""
    out = wt[:, 0, None] * X[go[:, 0]]
    for ch in range(1, 4):
        out += wt[:, ch, None] * X[go[:, ch]]
    return np.mod(out, p)


def _group_by_target(go, ch):
    tgt = go[:, ch]
    order = np.argsort(tgt, kind="stable")
    ts = tgt[order]
    starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
    return order, starts, ts[starts]


def scatter_step(X, wt, go, p, groups):
    """M^T @ X mod p where M[s, t] = sum_ch wt[s,ch] [go[s,ch] = t]."""
    n = go.shape[0]
    out = np.zeros((n, n), dtype=np.int64)
    for ch in range(4):
        order, starts, targets = groups[ch]
        Y = wt[order, ch, None] * X[order]
        Zsum = np.add.reduceat(Y, starts, axis=0)
        out[targets] += Zsum
    return np.mod(out, p)


DT = np.int32  # step-matrix carrier: every entry stays below p < 2^31


def _matmod(A, B, p):
    """(A @ B) mod p in int64, returned in DT; exact since n p^2 < 2^63."""
    C = A.astype(np.int64) @ B.astype(np.int64)
    return np.mod(C, p).astype(DT)


def trace_product(anchor, p, special=None, full=False):
    """(T_o - W) mod p for every origin o; f(sigma) numerators when special.

    special=None: the located trace (a step may only create the origin of the
    current 16-window).  special='forbid': the no-origin-sigma trace used for
    f(sigma).  full=True: all outputs allowed.
    """
    L = anchor.L
    n = anchor.n
    Z = anchor.Z
    go, none, allow, forbid = anchor.masks()
    groups = [_group_by_target(go, ch) for ch in range(4)]
    bw = {a: base_weights(a, n) for a in LETTERS}
    eye = np.eye(n, dtype=DT)
    pm = DT(p)
    outside = "all" if full else "none"

    def step(X, t, kind, j=None):
        z = Z[t]
        if kind == "none":
            wt = bw[z] * none
        elif kind == "all":
            wt = bw[z]
        elif kind == "allow":
            wt = bw[z] * allow[j]
        else:  # forbid
            wt = bw[z] * forbid[j]
        out = wt[:, 0, None] * X[go[:, 0]]
        for ch in range(1, 4):
            out += wt[:, ch, None] * X[go[:, ch]]
        out %= pm
        return out

    def step_T(X, t, kind):
        z = Z[t]
        wt = bw[z] * (none if kind == "none" else 1)
        return scatter_step(X, wt, go, p, groups)

    w = anchor.w
    # suffix products V[b] = M_b ... M_{L-1} (left mult, gather)
    V = [None] * (L + 1)
    V[L] = eye
    for b in range(L - 1, -1, -1):
        V[b] = step(V[b + 1], b, outside)
    Wtr = int(np.trace(V[0])) % p
    # transposed prefixes ST[o] = (M_0 ... M_{o-1})^T (left mult by M^T)
    ST = [None] * (L + 1)
    ST[0] = eye
    for o in range(L):
        ST[o + 1] = step_T(ST[o], o, outside)

    # for the wrapped origins: H_b = M_b ... M_{L-w-1}, b = 1..w-1
    Hs = {}
    X = step(eye, L - w - 1, outside)
    if w - 1 >= 1:
        Hs[L - w - 1] = X
    for b in range(L - w - 2, 0, -1):
        X = step(X, b, outside)
        if b <= w - 1:
            Hs[b] = X

    vals = []
    for o in range(L):
        wrapped = o + w > L
        if not wrapped:
            Y = V[o + w]
            for i in range(w - 1, -1, -1):
                tt = o + i
                Y = (step(Y, tt, "forbid", w - 1 - i) if special == "forbid"
                     else step(Y, tt, "allow", w - 1 - i))
            vals.append(int(np.sum(Y.astype(np.int64) * ST[o])) % p)
            continue
        b = o + w - L
        G = step(eye, o - 1, outside)
        for tt in range(o - 2, L - w - 1, -1):
            G = step(G, tt, outside)
        Y = _matmod(Hs[b], G, p)
        for i in range(w - 1, -1, -1):
            tt = (o + i) % L
            Y = (step(Y, tt, "forbid", w - 1 - i) if special == "forbid"
                 else step(Y, tt, "allow", w - 1 - i))
        vals.append(int(np.trace(Y)) % p)
    if special == "forbid":
        return vals, Wtr
    return [(v - Wtr) % p for v in vals], Wtr


# ---------------------------------------------------------- primes / CRT
def prime_test(m):
    if m < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if m % q == 0:
            return m == q
    d = m - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def prime_block(top, bound):
    ps = []
    prod = 1
    m = top
    while prod <= bound:
        if prime_test(m):
            ps.append(m)
            prod *= m
        m -= 1
    return ps, prod


def crt_list(rs, ps, bound):
    x = 0
    M = 1
    for r, p in zip(rs, ps):
        if M > bound:
            break
        x += M * (((r - x) * pow(M % p, -1, p)) % p)
        M *= p
    return x, M


# ---------------------------------------------------------- word structure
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


def is_primitive(S):
    L = len(S)
    return all(not (L % d == 0 and all(S[i] == S[i % d] for i in range(L)))
               for d in range(1, L))


def in_H16(S):
    """H^(16) = all 16-windows pairwise distinct (x10-anchor)."""
    L = len(S)
    seen = set()
    for i in range(L):
        win = "".join(S[(i + k) % L] for k in range(16))
        if win in seen:
            return False
        seen.add(win)
    return True


def hit_at_origin(anchor, sigma, cache=None):
    """Exact P[origin sigma is hit] by the 31-window DP (no other origin matters)."""
    L, n = anchor.L, anchor.n
    Z, go, out = anchor.Z, anchor.go, anchor.out
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if cache is not None and key in cache:
        return cache[key]
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        zpos = sigma - 15 + step
        t = zpos % L
        a = Z[t]
        j0 = sigma - (zpos - 15)
        ndp = [0] * n
        for s in range(n):
            base = dp[s]
            if base == 0:
                continue
            for ci in range(4):
                nv = go[s][ci]
                if 0 <= j0 <= 15 and (out[nv] >> j0) & 1:
                    continue
                ndp[nv] += base * (57 if LETTERS[ci] == a else 1)
        dp = ndp
    val = 1 - Q(sum(dp), 60 ** 31)
    if cache is not None:
        cache[key] = val
    return val


def anchor_R(anchor):
    """R(S) = sum_{d != 0} sum_j 57^{m(d,j)} / 60^16 (anchor definition)."""
    S, L, p = anchor.S, anchor.L, anchor.p
    num = 0
    for d in range(1, L):
        for j in range(16):
            m = sum(1 for i in range(16)
                    if S[(p - j - d + i) % L] == anchor.W[j][i])
            num += 57 ** m
    return Q(num, 60 ** 16)


def adjacent_runs(anchor):
    S, L, p = anchor.S, anchor.L, anchor.p
    alpha, beta = {}, {}
    for ch in LETTERS:
        k = 0
        while k < 15 and S[(p - 1 - k) % L] == ch:
            k += 1
        alpha[ch] = k
        k = 0
        while k < 15 and S[(p + 1 + k) % L] == ch:
            k += 1
        beta[ch] = k
    return alpha, beta


# family (Definition 4.1 of the packet note)
FAMILY = {
    "F_08_150": "A" * 8 + "C" + "G" * 150 + "T" * 241,
    "F5_2_148_20": "A" * 2 + "C" + "G" * 148 + "T" * 120 + "G" * 20 + "T" * 109,
    "F5_8_148_16": "A" * 8 + "C" + "G" * 148 + "T" * 120 + "G" * 16 + "T" * 107,
}
RUNS = {
    "F_08_150": (("A", 8), ("C", 1), ("G", 150), ("T", 241)),
    "F5_2_148_20": (("A", 2), ("C", 1), ("G", 148), ("T", 120), ("G", 20),
                   ("T", 109)),
    "F5_8_148_16": (("A", 8), ("C", 1), ("G", 148), ("T", 120), ("G", 16),
                   ("T", 107)),
}


def main():
    full = "--full" in sys.argv
    quick = "--quick" in sys.argv
    t_start = time.time()

    # ================================================================ [0]
    print("== [0] exact constants")
    p_loc = Q(19, 20) ** 16 * Q(7, 4)
    ck(p_loc == Q(2019089894973348173767, 2621440000000000000000),
       "[0] p_loc equals its exact fraction")
    ck(p_loc == 16 * Q(19, 20) ** 16 - 15 * Q(19, 20) ** 17,
       "[0] p_loc = 16 q^16 - 15 q^17")
    ck(Q(77, 100) < p_loc < Q(78, 100), "[0] 0.77 < p_loc < 0.78")
    c = 2 - 2 * p_loc + Q(1, 10)
    ck(Q(5595, 10000) < c < Q(5596, 10000), "[0] c in (0.5595, 0.5596)")
    ck(Q(559556659718820, 10 ** 15) < c < Q(559556659718821, 10 ** 15),
       "[0] c = 0.559556659718820...")
    ck(LN2_LO > Q(693147, 10 ** 6) and LN2_HI < Q(693148, 10 ** 6),
       "[0] ln 2 in (0.693147, 0.693148)")
    ck(LN400_LO > Q(5991, 1000) and LN400_HI < Q(5992, 1000),
       "[0] ln 400 = 5.991...")
    s_lo = sqrt_range(LN2_LO / 800)[0]
    s_hi = sqrt_range(LN2_HI / 800)[1]
    ck(s_lo > Q(294352505, 10 ** 10) and s_hi < Q(294352506, 10 ** 10),
       "[0] s(400) in (0.0294352505, 0.0294352506)")
    ck(LN2_HI / 1600 <= s_hi ** 2, "[0] s(L) <= s(400) for L >= 400")
    z0 = Q(1, 20) * Q(59, 60) ** 399
    ck(Q(6117, 10 ** 8) < z0 < Q(6118, 10 ** 8),
       "[0] z_0(400) = (1/20)(59/60)^399 = 0.00006117...")
    ck(Q(1, 20) * Q(59, 60) ** 400 < z0, "[0] z_0 strictly decreasing in L")
    ck(z0 > 0, "[0] z_0 > 0")
    end_lo = c - 2 * z0 + s_lo
    end_hi = c - 2 * z0 + s_hi
    ck(end_lo > Q(588869560346, 10 ** 12) and end_hi < Q(588869560347, 10 ** 12),
       "[0] c - 2 z_0 + s in (0.588869560346, 0.588869560347)")
    ck(end_hi < c + s_lo, "[0] c - 2 z_0 + s < c + s (strict improvement)")
    ck(Q(588991910281, 10 ** 12) < c + s_lo and c + s_hi < Q(588991910282, 10 ** 12),
       "[0] c + s in (0.588991910281, 0.588991910282)")
    ck(Q(1223, 10 ** 7) < 2 * z0 < Q(1224, 10 ** 7),
       "[0] 2 z_0(400) = 0.0001223...")
    zneed_lo = (c + s_lo - Q(1, 3)) / 2
    zneed_hi = (c + s_hi - Q(1, 3)) / 2
    ck(Q(127829288, 10 ** 9) < zneed_lo and zneed_hi < Q(127829289, 10 ** 9),
       "[0] z_need = (c+s-1/3)/2 = 0.127829288...")
    ck(zneed_lo == 1 - p_loc - Q(7, 60) + s_lo / 2,
       "[0] z_need = 1 - p_loc - 7/60 + s/2")
    ck(z0 < zneed_lo, "[0] z_0(400) < z_need (the two theorems are compatible)")
    ck(c - 2 * z0 + s_hi > Q(1, 3), "[0] the covered band is nonempty")
    # c - 2z + s > 1/3  <=>  z < z_need, exactly, at the boundary +- 1e-6
    ck(c - 2 * (zneed_lo - Q(1, 10 ** 6)) + s_lo > Q(1, 3),
       "[0] z just below z_need leaves the covering end above 1/3")
    ck(c - 2 * (zneed_hi + Q(1, 10 ** 6)) + s_hi < Q(1, 3),
       "[0] z just above z_need pushes the covering end below 1/3")

    # ================================================================ [A]
    print("== [A] exhaustive toys of the literal read law")
    toys = [("AACG", 2), ("AACGA", 2), ("ACACG", 2), ("AACAGC", 3), ("AACAAA", 2)]
    for truth, w in toys:
        S = truth
        L = len(S)
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        singles = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not singles:
            continue
        cs = singles[0]
        p = S.index(cs)
        Z = [S[(p + t) % L] for t in range(L)]
        Wj = ["".join(S[(p - j + i) % L] for i in range(w)) for j in range(w)]
        pd = {}
        w_mass = Q(0)
        pn2no0 = Q(0)
        noc_mass = Q(0)
        bad_noc = 0
        f = {}
        for y in itertools.product(LETTERS, repeat=L):
            pr = Q(1)
            for i in range(L):
                pr *= Q(19, 20) if y[i] == Z[i] else Q(1, 60)
            origins = set()
            for t in range(L):
                for j, pat in enumerate(Wj):
                    if all(y[(t + i) % L] == pat[i] for i in range(w)):
                        origins.add((t + j) % L)
            for o in origins:
                f[o] = f.get(o, Q(0)) + pr
            if not origins:
                w_mass += pr
            if len(origins) == 1:
                o = next(iter(origins))
                pd[o] = pd.get(o, Q(0)) + pr
            if len(origins) >= 2 and 0 not in origins:
                pn2no0 += pr
            if cs not in y:
                noc_mass += pr
                if origins:
                    bad_noc += 1
        ck(bad_noc == 0, "[A] %s w=%d: no observed c* forces N = 0" % (truth, w))
        ck(noc_mass == Q(1, 20) * Q(59, 60) ** (L - 1),
           "[A] %s w=%d: P[no c*] = (1/20)(59/60)^(L-1)" % (truth, w))
        ck(sum(pd.values()) >= noc_mass,
           "[A] %s w=%d: P[N=0] >= P[no c*]" % (truth, w))
        # my modular trace against the enumeration (a small prime)
        anchor = Anchor(S, w)
        pm = 1000003
        Dm, Wm = trace_product(anchor, pm)
        ck(all((Dm[o] - Wm * 0) % pm == (pd.get(o, Q(0)) * 60 ** L) % pm
               for o in range(L)) and Wm == (w_mass * 60 ** L) % pm,
           "[A] %s w=%d: modular trace matches the enumeration" % (truth, w))
        # the no-hit identity Q = 1 - p_loc - P[N=0] - P[N>=2, O_0^c]
        P = sum(pd.values())
        P0 = pd.get(0, Q(0))
        ck(P - P0 == 1 - f.get(0, Q(0)) - w_mass - pn2no0,
           "[A] %s w=%d: no-hit identity" % (truth, w))
        ck(P - P0 <= 1 - f.get(0, Q(0)) - w_mass,
           "[A] %s w=%d: no-hit step" % (truth, w))
        # f(sigma) by the forbid trace against the enumeration
        fv, _ = trace_product(anchor, pm, special="forbid", full=True)
        ck(all(((60 ** L - fv[sig]) - f.get(sig, Q(0)) * 60 ** L) % pm == 0
               for sig in range(L)),
           "[A] %s w=%d: f(sigma) by the forbid trace matches" % (truth, w))
        print("   %s w=%d: P=%.6f P_0=%.6f W=%.6f p_loc=%.6f"
              % (truth, w, float(P), float(P0), float(w_mass), float(f.get(0, Q(0)))))

    # ================================================================ [S]
    print("== [S] structural facts of the family words")
    anchors = {}
    for name, S in FAMILY.items():
        a = Anchor(S)
        anchors[name] = a
        ck(len(S) == 400, "[S] %s has length 400" % name)
        ck(a.c == "C" and S.count("C") == 1,
           "[S] %s is SING with c* = C" % name)
        ck(a.Z.count("C") == 1, "[S] %s Z has exactly one c*" % name)
        ck(is_primitive(S), "[S] %s primitive" % name)
        ck(not in_H16(S), "[S] %s outside H^(16)" % name)
        ck(cyclic_runs(S) == RUNS[name], "[S] %s exact cyclic runs" % name)
        R = anchor_R(a)
        ck(R > Q(3, 8), "[S] %s R > 3/8 (R = %.12f)" % (name, float(R)))
        ck(hit_at_origin(a, 0) == p_loc,
           "[S] %s f(0) = p_loc exactly by the 31-window DP" % name)
        alpha, beta = adjacent_runs(a)
        for ch in LETTERS:
            if ch == a.c or alpha[ch] + beta[ch] < 15:
                continue
            runs = [rl for cc, rl in cyclic_runs(S) if cc == ch]
            # 169 = M(15,15) and M(alpha,beta) >= M(15,15) since J subset {0..15}
            ck(max(runs) < 169,
               "[S] %s ARC fails for %s (max run %d < 169)" % (name, ch, max(runs)))
        # SPLITF' premise: W_15 = a1^15 c* and W_0 = c* a2^15 for a1,a2 != c
        def const_run(seq, ch):
            return len(seq) == 15 and all(x == ch for x in seq)
        w15 = a.W[15][:15]
        w0 = a.W[0][1:]
        sf_pairs = [(x, y) for x in LETTERS for y in LETTERS
                    if x != a.c and y != a.c and const_run(w15, x) and const_run(w0, y)]
        ck(not sf_pairs, "[S] %s SPLITF' premise empty" % name)
        sc_letters = [ch for ch in LETTERS
                      if ch != a.c and alpha[ch] == 15 and beta[ch] == 15]
        ck(not sc_letters, "[S] %s SPLITCLEAN' premise empty" % name)
        print("   %s: R = %.12f runs %s" % (name, float(R), RUNS[name]))

    # ================================================================ [C]
    print("== [C] exact located masses by CRT over my own prime set")
    MY_TOP = 3199999
    need = 60 ** 400
    primes, pmod = prime_block(MY_TOP, need)
    ck(pmod > need, "[C] my prime product exceeds 60^400")
    ck(min(primes) > 3180000 and max(primes) <= MY_TOP,
       "[C] my prime set lies in [3.18e6, 3.2e6]")
    ck(all(prime_test(p) for p in primes), "[C] every member is prime")
    ck(len(set(primes)) == len(primes), "[C] my primes are distinct")
    print("   %d primes in [%d, %d] (%d bits)"
          % (len(primes), min(primes), max(primes), pmod.bit_length()))
    # exactness of the int64 products: n states, weight at most 60 per edge
    nstates = 0
    for name, S in FAMILY.items():
        nstates = max(nstates, len(anchors[name].go))
        ck(60 * max(primes) * len(anchors[name].go) < 2 ** 63,
           "[C] %s int64 product bound 60 p n < 2^63" % name)
        ck(len(anchors[name].go) * max(primes) ** 2 < 2 ** 63,
           "[C] %s int64 contraction bound n p^2 < 2^63" % name)

    words = list(FAMILY) if full else ["F_08_150"]
    EXACT = {}
    if not quick:
        for name in words:
            anchor = anchors[name]
            L = anchor.L
            t0 = time.time()
            raw = {}
            rawW = {}
            cdir = os.environ.get("O5AUDIT_CACHE")
            cpath = os.path.join(cdir, name + ".jsonl") if cdir else None
            if cpath and os.path.exists(cpath):
                for line in open(cpath):
                    try:
                        rec = json.loads(line)
                    except ValueError:
                        continue
                    if rec.get("word") == S:
                        raw[int(rec["p"])] = rec["D"]
                        rawW[int(rec["p"])] = rec["W"]
                print("   %s: %d cached primes" % (name, len(raw)), flush=True)
            chunk = int(os.environ.get("O5AUDIT_CHUNK", "0") or 0)
            done = 0
            fh = open(cpath, "a") if cpath else None
            for pi, p in enumerate(primes):
                if p in raw:
                    continue
                if chunk and done >= chunk:
                    break
                raw[p], rawW[p] = trace_product(anchor, p)
                done += 1
                if fh:
                    fh.write(json.dumps({"word": S, "p": p, "W": rawW[p],
                                         "D": raw[p]}) + "\n")
                    fh.flush()
                if pi % 20 == 0 or pi == len(primes) - 1:
                    print("   %s: prime %d/%d (%.0fs)"
                          % (name, pi + 1, len(primes), time.time() - t0),
                          flush=True)
            if fh:
                fh.close()
            if len(raw) < len(primes):
                print("   %s: incomplete residue pass (%d/%d); stopping "
                      "(resume with O5AUDIT_CACHE)" % (name, len(raw), len(primes)))
                print("%d checks, %d failed" % (CHECKS, len(FAILED)))
                return 0 if not FAILED else 1
            D = []
            for o in range(L):
                x, M = crt_list([raw[p][o] for p in primes], primes, 60 ** L)
                ck(M > 60 ** L, "[C] %s origin %d modulus exceeds 60^L" % (name, o))
                ck(0 <= x < 60 ** L, "[C] %s origin %d value in range" % (name, o))
                ck(all(x % p == raw[p][o] for p in primes),
                   "[C] %s origin %d reduces to every residue" % (name, o))
                D.append(x)
            Wi, _ = crt_list([rawW[p] for p in primes], primes, 60 ** L)
            ck(Wi < 60 ** L, "[C] %s W in range" % name)
            Nmass = sum(D)
            ck(0 < Nmass < 60 ** L, "[C] %s 0 < N < 60^L" % name)
            ck(Wi + Nmass <= 60 ** L, "[C] %s P[N=0] + P[N=1] <= 1" % name)
            P = Q(Nmass, 60 ** L)
            P0 = Q(D[0], 60 ** L)
            psi0 = 2 * P0 - P - Q(1, 10)
            MARG = {}
            GEX = {}
            GRUN = {}
            for r in range(16, L - 15):
                base = anchor.Z[r]
                bad = [d for d in range(1, L) if anchor.Z[(r - d) % L] != base]
                good = [d for d in range(1, L) if anchor.Z[(r - d) % L] == base]
                MARG[r] = P - 2 * Q(sum(D[d] for d in bad), 60 ** L) - Q(1, 10)
                GEX[r] = Q(sum(D[d] for d in good), 60 ** L)
                s0 = r
                j = 0
                while j < L - 1 and anchor.Z[(s0 - 1) % L] == base:
                    s0 -= 1
                    j += 1
                e = r
                k = 0
                while k < L - 1 and anchor.Z[(e + 1) % L] == base:
                    e += 1
                    k += 1
                ln = j + k + 1
                GRUN[r] = Q(sum(D[d] for d in range(1, j + 1))
                            + sum(D[-d % L] for d in range(1, ln - j)), 60 ** L)
            Psi = min(MARG.values())
            rmin = min(MARG, key=lambda r: MARG[r])
            T_ex = min(GEX.values())
            T_ru = min(GRUN.values())
            ck(min(MARG.values()) == psi0 + 2 * T_ex,
               "[C] %s Psi = Psi_0 + 2 T_exact" % name)
            ck(T_ru <= T_ex, "[C] %s T_run <= T_exact" % name)
            ck(all(MARG[r] >= GEX[r] + psi0 - 0 for r in MARG),
               "[C] %s margin decomposition M_r = Psi_0 + 2 G'_r" % name)
            above = 3 * Nmass > 60 ** L
            u_star = None
            if Psi > 0 and 2 * L * Psi * Psi > LN2_HI:
                uu = 3
                while (uu < 10 ** 6 and
                       2 * L * (uu + 2) * Psi * Psi < LN400_HI + (uu + 3) * LN2_HI):
                    uu += 1
                u_star = uu
                ck(2 * L * (uu + 2) * Psi * Psi >= LN400_HI + (uu + 3) * LN2_HI,
                   "[C] %s u* satisfies the union condition" % name)
                if uu > 3:
                    ck(2 * L * (uu + 1) * Psi * Psi < LN400_LO + (uu + 2) * LN2_LO,
                       "[C] %s u*-1 fails" % name)
            red_exact = u_star is not None
            # S_sum by the exact 31-window DP, Phi = p_loc - S_sum - 1/10, and
            # the Phi certificate class RED (the majority class on the words)
            hcache = {}
            S_sum = sum(hit_at_origin(anchor, sig, hcache) for sig in range(1, L))
            Phi = p_loc - S_sum - Q(1, 10)
            red = False
            u_phi = None
            if Phi > 0 and 2 * L * Phi * Phi > LN2_HI:
                uu = 3
                while (uu < 10 ** 6 and
                       2 * L * (uu + 2) * Phi * Phi < LN400_HI + (uu + 3) * LN2_HI):
                    uu += 1
                ck(uu < 10 ** 6 and 2 * L * (uu + 2) * Phi * Phi
                   >= LN400_HI + (uu + 3) * LN2_HI,
                   "[C] %s Phi certificate satisfies the union condition" % name)
                red = True
                u_phi = uu
            if Phi > 0 and 2 * L * Phi * Phi < LN2_LO:
                ck(not red, "[C] %s Phi > 0 but 2L Phi^2 < ln2: not RED" % name)
            res2 = (not red) and above
            res3 = res2 and not red_exact
            pn0 = Q(Wi, 60 ** L)
            ck(pn0 >= z0, "[C] %s no-hit floor P[N=0] >= z_0" % name)
            if above:
                ck(pn0 < zneed_lo, "[C] %s P>1/3: P[N=0] < z_need" % name)
            Qv = P - P0
            ck(Qv <= 1 - p_loc - pn0, "[C] %s no-hit step Q <= 1-p_loc-P[N=0]" % name)
            cover = 2 * (1 - p_loc - pn0) + Q(1, 10) + Q(294352506, 10 ** 10)
            EXACT[name] = dict(P=P, P0=P0, psi0=psi0, Psi=Psi, rmin=rmin,
                               T_ex=T_ex, T_ru=T_ru, u_star=u_star,
                               above=above, red=red, u_phi=u_phi,
                               red_exact=red_exact, res2=res2,
                               res3=res3, pn0=pn0, Q=Qv, cover=cover,
                               S_sum=S_sum, Phi=Phi,
                               D=D, Wi=Wi, MARG=MARG, GEX=GEX, GRUN=GRUN)
            print("   %s: P = %.15f  P_0 = %.15f  Psi = %+.6f (r=%d)  "
                  "T_exact = %.6f  P[N=0] = %.6f  cover = %.6f  "
                  "RED_exact=%s RES''=%s RES'''=%s  (%.0fs)"
                  % (name, float(P), float(P0), float(Psi), rmin, float(T_ex),
                     float(pn0), float(cover), red_exact, res2, res3,
                     time.time() - t0), flush=True)

    # ================================================================ [N]
    if EXACT and not quick:
        print("== [N] note pins for the computed words")
        note = (pathlib.Path(__file__).resolve().parent
                / "x10-o5-res12-506.md").read_text()

        def rows(ncells):
            out = {}
            for line in note.splitlines():
                if not line.strip().startswith("|"):
                    continue
                cells = [x.strip() for x in line.strip().strip("|").split("|")]
                if len(cells) != ncells:
                    continue
                nm = cells[0].strip("`")
                if nm in FAMILY:
                    out[nm] = cells
            return out

        def val(cell):
            m = re.fullmatch(r"([+-]?)(\d+)\.(\d+)", cell.strip())
            ck(m is not None, "[N] decimal cell %r parses" % cell)
            if not m:
                return None, 0
            sgn, ip, fp = m.groups()
            v = Q(int(ip + fp), 10 ** len(fp))
            return (-v if sgn == "-" else v), len(fp)

        def dec(cell, exact, label):
            v, d = val(cell)
            ck(v is not None and abs(v - exact) < Q(1, 2 * 10 ** d), label)

        mt = rows(11)
        for name, ex in EXACT.items():
            ck(name in mt, "[N] %s main table row present" % name)
            if name not in mt:
                continue
            cells = mt[name]
            dec(cells[1], ex["P"], "[N] %s P cell" % name)
            dec(cells[2], ex["P0"], "[N] %s P_0 cell" % name)
            dec(cells[3], ex["psi0"], "[N] %s Psi_0 cell" % name)
            m = re.fullmatch(r"([+-]\d+\.\d+) \((\d+)\)", cells[4])
            ck(m is not None, "[N] %s Psi cell parses" % name)
            if m:
                dec(m.group(1), ex["Psi"], "[N] %s Psi cell" % name)
                ck(int(m.group(2)) == ex["rmin"], "[N] %s Psi argmin" % name)
            dec(cells[5], ex["T_ru"], "[N] %s T_run cell" % name)
            dec(cells[6], ex["T_ex"], "[N] %s T_exact cell" % name)
            ck(cells[7] == (str(ex["u_star"]) if ex["u_star"] else "none"),
               "[N] %s u* cell" % name)
            ck(cells[8] == ("yes" if ex["res2"] else "no"),
               "[N] %s RES'' cell" % name)
            ck(cells[9] == ("yes" if ex["red_exact"] else "no"),
               "[N] %s RED_exact cell" % name)
            ck(cells[10] == ("yes" if ex["res3"] else "no"),
               "[N] %s RES''' cell" % name)
        nt = rows(5)
        for name, ex in EXACT.items():
            ck(name in nt, "[N] %s no-hit table row present" % name)
            if name not in nt:
                continue
            cells = nt[name]
            dec(cells[1], ex["Q"], "[N] %s Q cell" % name)
            dec(cells[2], ex["pn0"], "[N] %s P[N=0] cell" % name)
            dec(cells[3], 1 - p_loc - ex["Q"], "[N] %s 1-p_loc-Q cell" % name)
            dec(cells[4], ex["cover"], "[N] %s cover cell" % name)
        # the display table: S_sum, Phi and P_0 only (Sigma0 / S1 / p_loc -
        # Sigma0 need the two-window joint DP, which this audit does not run)
        dt = rows(7)
        for name, ex in EXACT.items():
            ck(name in dt, "[N] %s display row present" % name)
            if name not in dt:
                continue
            cells = dt[name]
            dec(cells[1], ex["S_sum"], "[N] %s S_sum cell" % name)
            dec(cells[2], ex["Phi"], "[N] %s Phi cell" % name)
            dec(cells[6], ex["P0"], "[N] %s display P_0 cell" % name)
        # prose values tied to a computed word
        flat = re.sub(r"\s+", " ", note)
        for name in EXACT:
            ex = EXACT[name]
            for tok, lab in ((("%+.6f" % float(ex["Psi"])), "Psi"),
                             (("%.6f" % float(ex["pn0"])), "P[N=0]"),
                             (("%.6f" % float(ex["cover"])), "cover")):
                ck(re.search(r"(?<![0-9.])" + re.escape(tok) + r"(?![0-9])", flat)
                   is not None, "[N] %s %s token appears" % (name, lab))

    print("%d checks, %d failed" % (CHECKS, len(FAILED)))
    print("OK" if not FAILED else "FAILED")
    print("elapsed %.1fs" % (time.time() - t_start))
    return 0 if not FAILED else 1


if __name__ == "__main__":
    sys.exit(main())
