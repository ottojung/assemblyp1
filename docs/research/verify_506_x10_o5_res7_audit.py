#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res7-506.md (#506 milestone 2, O5).

This file was written from scratch for the audit.  It shares no code with
verify_506_x10_o5_res7.py: my own Aho-Corasick construction, my own step
application, my own prefix/suffix factorisation, my own CRT and prime set,
my own 31-window hit DP and my own F_J DP.

Usage:
  python3 verify_506_x10_o5_res7_audit.py            # default: the five
                                                    #   above-gate family words
  python3 verify_506_x10_o5_res7_audit.py --full     # all twelve words
  python3 verify_506_x10_o5_res7_audit.py --quick    # small blocks only

Optional development cache: O5R7A_CACHE=<dir> stores per-prime residues as
JSON lines; it is off by default, and when used the first two stored primes
of every word are recomputed and compared, a mismatch discarding the file.
The cache changes no decision; the delivered runs do not need it.

Exactness: exact Fraction/integer arithmetic in every exact decision.  The
dense modular matrix products use numpy float64 only as an integer carrier
under the per-word bound n * p^2 < 2^53 checked below, so every partial sum
is an exactly represented integer; all entries are nonnegative, hence every
intermediate sum is bounded by the final one.
"""

import itertools
import os
import sys
import time
from fractions import Fraction as Fr

# pin BLAS threads before numpy is imported: small matrices are far faster
# single-threaded, and the exactness argument does not depend on threading
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np

ALPH = "ACGT"
AID = {c: i for i, c in enumerate(ALPH)}
W = 16                      # anchor width of the slice

CHECKS = 0
FAILS = []


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# ============================================================ log brackets
def atanh_bounds(z, terms):
    """Rational [lo, hi] brackets of atanh(z) for 0 <= z < 1."""
    zz = z * z
    s = Fr(0)
    pw = z
    for k in range(terms):
        s += pw / (2 * k + 1)
        pw *= zz
    lo = s + pw / (2 * terms + 1)
    hi = s + pw / ((2 * terms + 1) * (1 - zz))
    return lo, hi


def ln2_bounds(terms=140):
    lo, hi = atanh_bounds(Fr(1, 3), terms)
    return 2 * lo, 2 * hi


LN2_LO, LN2_HI = ln2_bounds()


def ln_bounds(x, terms=140):
    """Rational [lo, hi] brackets of ln(x) for a positive rational x."""
    assert x > 0
    num, den = x.numerator, x.denominator
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if Fr(2) ** e > x:
            e -= 1
    else:
        if Fr(2) ** e > x:
            e -= 1
    m = x / Fr(2) ** e
    while m < 1:
        e -= 1
        m = x / Fr(2) ** e
    while m >= 2:
        e += 1
        m = x / Fr(2) ** e
    z = (m - 1) / (m + 1)
    if z == 0:
        lo, hi = Fr(0), Fr(0)
    else:
        lo, hi = atanh_bounds(z, terms)
        lo, hi = 2 * lo, 2 * hi
    return e * LN2_LO + lo, e * LN2_HI + hi


# ============================================================ exact constants
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)


# ============================================================ AC construction
class Truth:
    """A circular word S with its singleton position p in Z coordinates.

    Z[t] = S[(p+t) mod L]; W_j = Z[-j .. -j+W-1] for j = 0..W-1.
    """

    def __init__(self, S, w=W):
        self.S = S
        self.L = len(S)
        self.w = w
        ones = [c for c in set(S) if S.count(c) == 1]
        if len(ones) != 1:
            raise ValueError("not SING")
        self.c = ones[0]
        self.p = S.index(self.c)
        L, p = self.L, self.p
        self.Z = [S[(p + t) % L] for t in range(L)]
        self.W = ["".join(S[(p - j + i) % L] for i in range(w))
                  for j in range(w)]
        self._build()

    def _build(self):
        # plain trie
        nxt = [{}]
        outp = [set()]
        for j, pat in enumerate(self.W):
            v = 0
            for ch in pat:
                if ch not in nxt[v]:
                    nxt[v][ch] = len(nxt)
                    nxt.append({})
                    outp.append(set())
                v = nxt[v][ch]
            outp[v].add(j)
        n = len(nxt)
        fail = [0] * n
        go = [[0] * 4 for _ in range(n)]
        out = [set() for _ in range(n)]
        queue = []
        for ci in range(4):
            u = nxt[0].get(ALPH[ci], 0)
            go[0][ci] = u
            if u:
                queue.append(u)
        for v in queue:
            out[v] = set(outp[v]) | out[fail[v]]
        head = 0
        while head < len(queue):
            v = queue[head]
            head += 1
            for ci in range(4):
                u = nxt[v].get(ALPH[ci])
                if u is None:
                    go[v][ci] = go[fail[v]][ci]
                else:
                    fail[u] = go[fail[v]][ci]
                    go[v][ci] = u
                    out[u] = set(outp[u]) | out[fail[u]]
                    queue.append(u)
        out[0] = set(outp[0])
        self.go = go
        self.out = [frozenset(o) for o in out]
        self.n = n

    # dense integer step matrices (used for toys and for the direct trace)
    def mat_step(self, v, allow, dense_mod=None):
        n = self.n
        M = [[0] * n for _ in range(n)]
        zv = self.Z[v]
        for s in range(n):
            for ci in range(4):
                b = self.go[s][ci]
                ob = self.out[b]
                if ob and not (allow is not None and ob == {allow}):
                    continue
                M[s][b] += 57 if ALPH[ci] == zv else 1
        return M


def matmul(A, B, p=None):
    n = len(A)
    C = [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
         for i in range(n)]
    if p is not None:
        C = [[x % p for x in row] for row in C]
    return C


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def direct_trace(tr, d):
    """trace(M_d) by dense exact multiplication, no factorisation."""
    L = tr.L
    M = [[1 if i == j else 0 for j in range(tr.n)] for i in range(tr.n)]
    for v in range(L):
        o = (v - d) % L
        allow = (tr.w - 1 - o) if o <= tr.w - 1 else None
        M = matmul(M, tr.mat_step(v, allow))
    return trace(M)


# ============================================================ toy brute force
def toy_brute(truth, w):
    """Exact P_d, f(sigma), J(0,sigma) by enumerating every read."""
    tr = Truth(truth, w)
    L = tr.L
    Z = tr.Z
    Pd, f, J = {}, {}, {}
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(19, 20) if y[i] == Z[i] else Fr(1, 60)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(tr.W):
                if all(y[(t + i) % L] == pat[i] for i in range(w)):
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
    return tr, Pd, f, J


def toy_trace(tr):
    L = tr.L
    Wm = [[1 if i == j else 0 for j in range(tr.n)] for i in range(tr.n)]
    for v in range(L):
        Wm = matmul(Wm, tr.mat_step(v, None))
    Wt = trace(Wm)
    D = []
    for d in range(L):
        D.append(direct_trace(tr, d) - Wt)
    return D, Wt, 60 ** L


def margins(wd, mass, rmin=16):
    """(Psi_0, min margin, argmin, T_exact, T_run, every M_r) from masses."""
    L = wd.L
    Z = wd.Z
    P = sum(mass.get(d, Fr(0)) for d in range(L))
    P0 = mass.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    M, gex, grun = {}, {}, {}
    for r in range(rmin, L - rmin + 1):
        base = Z[r]
        B = sum(mass.get(d, Fr(0)) for d in range(1, L)
                if Z[(r - d) % L] != base)
        G = sum(mass.get(d, Fr(0)) for d in range(1, L)
                if Z[(r - d) % L] == base)
        M[r] = P - 2 * B - Fr(1, 10)
        gex[r] = G
        j = 0
        while j < L - 1 and Z[(r - j - 1) % L] == base:
            j += 1
        k = 0
        while k < L - 1 and Z[(r + k + 1) % L] == base:
            k += 1
        ln = j + k + 1
        grun[r] = (sum(mass.get(d, Fr(0)) for d in range(1, j + 1))
                   + sum(mass.get((-d) % L, Fr(0)) for d in range(1, ln - j)))
    T_ex = min(gex.values())
    T_ru = min(grun.values())
    rmin_M = min(M, key=lambda r: (M[r], r))
    return dict(P=P, P0=P0, psi0=psi0, M=M, psi=M[rmin_M], argmin=rmin_M,
                T_exact=T_ex, T_run=T_ru, Gex=gex, Grun=grun)


# ============================================================ [0]
def block0():
    print("== [0] constants, log brackets, ceiling tuple")
    ck(LN2_LO < LN2_HI, "[0] ln2 bracket ordered")
    ck(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
       "[0] ln2 bracket pins 0.693147")
    lo400, hi400 = ln_bounds(Fr(400))
    ck(lo400 > Fr(5991, 1000) and hi400 < Fr(5992, 1000),
       "[0] ln400 bracket pins 5.991...")
    # p_loc = (19/20)^16 * 7/4 and the displayed fraction agree
    ck(Fr(19, 20) ** 16 * Fr(7, 4) == P_LOC, "[0] p_loc = (19/20)^16 * 7/4")
    ck(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")
    ck(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
       "[0] c = 2 - 2 p_loc + 1/10 in (0.5595, 0.5596)")
    # covering constant: ln2/800 < (0.5891 - c)^2 and > (0.5889 - c)^2
    ck(LN2_HI / 800 < (Fr(5891, 10000) - C_THR) ** 2,
       "[0] 2(1-p_loc) + 1/10 + sqrt(ln2/800) < 0.5891")
    ck(LN2_LO / 800 > (Fr(5889, 10000) - C_THR) ** 2,
       "[0] 0.5889 is not enough")
    # ceiling tuple
    P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
    S1_T = SS_T - SG_T
    ck(P0_T >= P_LOC - SG_T, "[0] tuple: P_0 >= p_loc - Sigma0")
    ck(P0_T >= P_T - S1_T, "[0] tuple: P_0 >= P - S1")
    ck(P_T <= P_LOC + S1_T, "[0] tuple: P <= p_loc + S1")
    ck(2 * P0_T - P_T >= P_LOC - SS_T, "[0] tuple: 2P_0 - P >= p_loc - S_sum")
    ck(0 <= P0_T <= min(P_T, P_LOC), "[0] tuple: 0 <= P_0 <= min(P, p_loc)")
    ck(P_T > Fr(1, 3), "[0] tuple: P > 1/3")
    ck(2 * P0_T - P_T - Fr(1, 10) == 0, "[0] tuple: Psi_0 = 0")
    ck(SS_T - SG_T == Fr(3, 20), "[0] tuple: S_sum - Sigma0 = S1 = 3/20")
    ck(S1_T <= 1 - P_LOC, "[0] tuple: S1 <= 1 - p_loc")
    ck(SS_T == SG_T + S1_T, "[0] tuple: S_sum = Sigma0 + S1")
    PHI_T = P_LOC - SS_T - Fr(1, 10)
    ck(PHI_T < 0, "[0] tuple: Phi < 0")
    ck(2 * P0_T - P_T - Fr(1, 10) >= PHI_T,
       "[0] tuple: joint-law inequality 2P_0 - P - 1/10 >= Phi")
    # the conclusion: a chain of these bounds cannot force Psi_0 > 0,
    # since the tuple satisfies every bound in the chain and has Psi_0 = 0.
    ck(not (2 * P0_T - P_T - Fr(1, 10) > 0),
       "[0] tuple: Psi_0 > 0 fails, so no chain of the bounds proves it")


# ============================================================ [A] toys
def blockA():
    print("== [A] trace vs brute force, margin identities, repaired step")
    toys = [("AACAA", 2), ("AACAGC", 3), ("ACACG", 2), ("ACAGG", 2),
            ("ACACCG", 2)]
    for truth, w in toys:
        tr, Pd, f, J = toy_brute(truth, w)
        L = tr.L
        D, Wt, den = toy_trace(tr)
        ck(all(Fr(D[o], den) == Pd.get(o, Fr(0)) for o in range(L)),
           "[A] %s w=%d: trace = P[located at o] for every o" % (truth, w))
        ck(sum(Fr(D[o], den) for o in range(L)) == sum(Pd.values()),
           "[A] %s w=%d: total located mass" % (truth, w))
        P, P0 = sum(Pd.values()), Pd.get(0, Fr(0))
        p_loc = f.get(0, Fr(0))
        S_sum = sum(f.get(s, Fr(0)) for s in range(1, L))
        Sigma0 = sum(J.values())
        S1 = S_sum - Sigma0
        Phi = p_loc - S_sum - Fr(1, 10)
        Q = P - P0
        # repaired located step: Q <= 1 - p_loc by disjointness
        ck(Q <= 1 - p_loc, "[A] %s w=%d: Q <= 1 - p_loc" % (truth, w))
        ck(S1 >= Q, "[A] %s w=%d: S1 >= Q" % (truth, w))
        # joint-law inequality and located bounds at the toy's own values
        ck(2 * P0 - P - Fr(1, 10) >= Phi,
           "[A] %s w=%d: joint law" % (truth, w))
        ck(P0 >= p_loc - Sigma0, "[A] %s w=%d: P_0 >= p_loc - Sigma0"
           % (truth, w))
        ck(P0 >= P - S1, "[A] %s w=%d: P_0 >= P - S1" % (truth, w))
        ck(P <= p_loc + S1, "[A] %s w=%d: P <= p_loc + S1" % (truth, w))
        ck(2 * P0 - P >= p_loc - S_sum,
           "[A] %s w=%d: 2P_0 - P >= p_loc - S_sum" % (truth, w))
        ck(0 <= P0 <= min(P, p_loc),
           "[A] %s w=%d: 0 <= P_0 <= min(P, p_loc)" % (truth, w))
        mg = margins(tr, Pd, rmin=1)
        ck(mg["psi"] == mg["psi0"] + 2 * mg["T_exact"],
           "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (truth, w))
        ck(mg["T_run"] <= mg["T_exact"],
           "[A] %s w=%d: T_run <= T_exact" % (truth, w))
        okdec = all(mg["M"][r] == mg["psi0"] + 2 * mg["Gex"][r]
                    for r in mg["M"])
        ck(okdec, "[A] %s w=%d: M_r = Psi_0 + 2 G'_r at every r"
           % (truth, w))
    # [A2] the optimised modular trace against a direct dense product
    S34 = "A" * 10 + "C" + "G" * 10 + "T" * 13
    for w34 in (2, 16):
        tr = Truth(S34, w34)
        for p in (101, 1009, 1000003):
            res, Wp = modular_residues(tr, p)
            Wd = direct_product_trace(tr, None, p)
            ck(Wp == Wd, "[A] L=34 w=%d p=%d: W mod p agrees" % (w34, p))
            ok = True
            for o in range(tr.L):
                ok = ok and res[o] == (direct_product_trace(tr, o, p) - Wd) % p
            ck(ok, "[A] L=34 w=%d p=%d: every origin residue agrees"
               % (w34, p))


# ============================================================ modular trace
def sparse_noout_np(tr, v, p):
    """Dense N_v mod p, as int64 (used only by the small direct check)."""
    n = tr.n
    zv = tr.Z[v]
    M = np.zeros((n, n), dtype=np.int64)
    for s in range(n):
        for ci in range(4):
            b = tr.go[s][ci]
            if tr.out[b]:
                continue
            M[s, b] += 57 if ALPH[ci] == zv else 1
    return M % p


def sparse_special_np(tr, v, allow, p):
    n = tr.n
    zv = tr.Z[v]
    M = np.zeros((n, n), dtype=np.int64)
    for s in range(n):
        for ci in range(4):
            b = tr.go[s][ci]
            ob = tr.out[b]
            if ob and not (allow is not None and ob == {allow}):
                continue
            M[s, b] += 57 if ALPH[ci] == zv else 1
    return M % p


def direct_product_trace(tr, d, p):
    """trace of M_0 M_1 ... M_{L-1} with allow rules for origin d, mod p."""
    L = tr.L
    X = np.eye(tr.n)
    for v in range(L - 1, -1, -1):
        if d is None:
            M = sparse_noout_np(tr, v, p)
        else:
            o = (v - d) % L
            allow = (tr.w - 1 - o) if o <= tr.w - 1 else None
            M = sparse_special_np(tr, v, allow, p)
        X = M @ X
        X = np.mod(X, p)
    return int(np.trace(X)) % p


class Mod:
    """Dense step application mod p, own construction.

    ``go[s, ch]`` is the AC transition; a step at a position with truth
    letter ``zv`` gives weight 57 to the matching letter and 1 to each other,
    and is allowed only when the target state's output set passes the rule.
    The transition-weight matrix ``D`` has ``D[s, b] = sum of the weights of
    the letters with go[s, ch] = b``; left application is ``D @ X`` and right
    application is ``X @ D``.  Both are BLAS matmuls, exact in float64 under
    the checked per-word bound n * p^2 < 2^53 (entries stay integers below
    p after each reduction, and every partial sum is at most n * p * p).
    """

    def __init__(self, tr, p):
        self.tr = tr
        self.p = p
        n = tr.n
        self.n = n
        go = np.array(tr.go, dtype=np.int64)
        self.D = {}
        for zv in ALPH:
            for allow in list(range(tr.w)) + [None]:
                D = np.zeros((n, n), dtype=np.float64)
                for s in range(n):
                    for ch in range(4):
                        b = go[s, ch]
                        ob = tr.out[b]
                        if ob and not (allow is not None and ob == {allow}):
                            continue
                        D[s, b] += 57 if ALPH[ch] == zv else 1
                self.D[(zv, allow)] = D

    def left(self, X, v, allow):
        return np.fmod(self.D[(self.tr.Z[v], allow)] @ X, self.p)

    def left_noout(self, X, v):
        return np.fmod(self.D[(self.tr.Z[v], None)] @ X, self.p)

    def right_noout(self, X, v):
        return np.fmod(X @ self.D[(self.tr.Z[v], None)], self.p)


def modular_residues(tr, p):
    """(T_o - W) mod p for every origin o, and W mod p.

    Own prefix/suffix factorisation: PREF[b] = N_0...N_{b-1},
    SUF[a] = N_a...N_{L-1}; the complement of the w-block at o is
    SUF[(o+w) % L] @ PREF[o] (PREF[o] alone when o + w == L).
    """
    L = tr.L
    n = tr.n
    w = tr.w
    md = Mod(tr, p)
    PREF = [None] * (L + 1)
    X = np.eye(n)
    PREF[0] = X.copy()
    for b in range(1, L + 1):
        X = md.right_noout(X, b - 1)
        PREF[b] = X.copy()
    SUF = [None] * (L + 1)
    X = np.eye(n)
    SUF[L] = X.copy()
    for a in range(L - 1, -1, -1):
        X = md.left_noout(X, a)
        SUF[a] = X.copy()
    Wp = int(round(np.trace(SUF[0]))) % p
    # wrapped special blocks: the complement is the middle segment a..o-1.
    # LEFT[a] = N_a..N_{w-1}, MID = N_w..N_{L-w-1}, RIGHT[b] = N_{L-w}..N_b.
    LEFT = [None] * w
    X = np.eye(n)
    for a in range(w - 1, -1, -1):
        X = md.left_noout(X, a)
        LEFT[a] = X.copy()
    X = np.eye(n)
    for v in range(L - w - 1, w - 1, -1):
        X = md.left_noout(X, v)
    MID = X.copy()
    RIGHT = {}
    X = np.eye(n)
    for b in range(L - w, L):
        X = md.right_noout(X, b)
        RIGHT[b] = X.copy()
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(tr.Z[(o + i) % L] for i in range(w))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n)
            for i in range(w - 1, -1, -1):
                Seg = md.left(Seg, (o + i) % L, w - 1 - i)
            segcache[key] = Seg
        if o + w < L:
            R = SUF[o + w] @ PREF[o]
        elif o + w == L:
            R = PREF[o]
        else:
            a = o + w - L
            R = np.fmod(LEFT[a] @ MID, p)
            if o - 1 >= L - w:
                R = R @ RIGHT[o - 1]
        R = np.fmod(R, p)
        T = int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64)) % p
        res.append((T - Wp) % p)
    return res, Wp


# ============================================================ primes, CRT
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7):        # deterministic for n < 3.2e9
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


def primes_down(top, need_bits):
    ps = []
    q = top if top % 2 else top - 1
    bits = 0
    while bits < need_bits:
        if is_prime(q):
            ps.append(q)
            bits += q.bit_length() - 1
        q -= 2
    return list(reversed(ps))


def crt_all(rows, primes, bound):
    """CRT over all origins at once; rows[i][o] is the residue at primes[i]."""
    x = [0] * len(rows[0])
    M = 1
    for p, row in zip(primes, rows):
        inv = pow(M % p, -1, p)
        for o, r in enumerate(row):
            k = ((r - x[o]) * inv) % p
            x[o] += M * k
        M *= p
    assert M > bound
    return [v % M for v in x], M


# ============================================================ family
FAMILY_ALL = [
    ("V_02_151", 2, 151), ("V_02_149", 2, 149), ("V_26_140", 26, 140),
    ("V_18_140", 18, 140), ("V_22_140", 22, 140), ("V_30_140", 30, 140),
    ("V_14_152", 14, 152), ("V_02_170", 2, 170), ("V_26_170", 26, 170),
    ("V_30_170", 30, 170), ("V_02_185", 2, 185), ("V_P", 95, 135),
]
DEFAULT_NAMES = ["V_02_151", "V_02_149", "V_26_140", "V_18_140", "V_22_140"]
USE_FULL = "--full" in sys.argv
USE_QUICK = "--quick" in sys.argv
FAMILY = FAMILY_ALL if USE_FULL else [
    t for t in FAMILY_ALL if t[0] in DEFAULT_NAMES]
RESULTS = {}
RESPRIME = {}


def word_of(a, g):
    return "A" * a + "C" + "G" * g + "T" * (399 - a - g)


# ============================================================ [F] F_J DP
def fj_seq(mmax, J):
    """F_J(m) as integer numerators over 60^m, m = 0..mmax (my own DP)."""
    J = tuple(sorted(J))

    def decide(run, pend):
        return pend >= 0 and any(pend >= j and run >= 15 - j for j in J)

    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        tot = 0
        for (run, pend, found), v in dp.items():
            nf = min(2, found + 1) if decide(run, pend) else found
            if nf <= 1:
                tot += v
        seq.append(tot)
        if pos == mmax:
            break
        nd = {}
        for (run, pend, found), v in dp.items():
            nf = min(2, found + 1) if decide(run, pend) else found
            k = (min(15, run + 1), pend, found)
            nd[k] = nd.get(k, 0) + 57 * v
            k = (0, min(15, run), nf)
            nd[k] = nd.get(k, 0) + 1 * v
            k = (0, -1, nf)
            nd[k] = nd.get(k, 0) + 2 * v
        dp = nd
    return seq


_MCACHE = {}


def M_threshold(alpha, beta):
    """Least m with F_{J(alpha,beta)}(m) <= 1/3 (J = [15-beta, alpha])."""
    lo = max(0, 15 - beta)
    hi = min(15, alpha)
    J = frozenset(range(lo, hi + 1))
    if not J:
        return None
    if J not in _MCACHE:
        seq = fj_seq(320, J)
        _MCACHE[J] = next(m for m in range(321) if 3 * seq[m] <= 60 ** m)
    return _MCACHE[J]


def blockB():
    print("== [B] structural RES' facts of the family words")
    F15 = fj_seq(300, frozenset({15}))
    Fclean = fj_seq(174, frozenset(range(16)))
    ck(3 * F15[291] > 60 ** 291 and 3 * F15[292] <= 60 ** 292,
       "[B] F(291) > 1/3 >= F(292), M(15,0) = 292")
    ck(3 * Fclean[168] > 60 ** 168 and 3 * Fclean[169] <= 60 ** 169,
       "[B] Fclean(168) > 1/3 >= Fclean(169), M(15,15) = 169")
    ck(all(F15[m] * 60 >= F15[m + 1] for m in range(300)),
       "[B] F nonincreasing")
    ck(all(Fclean[m] * 60 >= Fclean[m + 1] for m in range(174)),
       "[B] Fclean nonincreasing")
    for name, a, g in FAMILY:
        S = word_of(a, g)
        t = 399 - a - g
        tr = Truth(S)
        L = tr.L
        ck(L == 400, "[B] %s length 400" % name)
        ck(tr.c == "C" and S.count("C") == 1, "[B] %s SING with c* = C" % name)
        ck(tr.p == a, "[B] %s p = a" % name)
        ck(all(not (L % d == 0 and all(S[i] == S[i % d] for i in range(L)))
               for d in range(1, L)), "[B] %s primitive" % name)
        # H^(16) = {k* <= 16}: a word is outside H^(16) when its 16-windows
        # are not all distinct (the same convention as the packet's in_h16)
        wins = set()
        all_distinct = True
        for i in range(L):
            wv = "".join(S[(i + k) % L] for k in range(16))
            if wv in wins:
                all_distinct = False
                break
            wins.add(wv)
        ck(not all_distinct, "[B] %s outside H^(16)" % name)
        ck(len(set(tr.W)) == 16, "[B] %s 16 distinct anchor windows" % name)
        # R(S) = sum_{d != 0} sum_j 57^{m(d,j)} / 60^16  (from (I-R))
        num = 0
        for d in range(1, L):
            for j in range(16):
                m = sum(1 for i in range(16)
                        if S[(tr.p - j - d + i) % L] == tr.W[j][i])
                num += 57 ** m
        R = Fr(num, 60 ** 16)
        ck(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
        runs = []
        i = 0
        while i < L:
            j = i
            while j < L and S[j] == S[i]:
                j += 1
            runs.append((S[i], j - i))
            i = j
        ck(runs == [("A", a), ("C", 1), ("G", g), ("T", t)],
           "[B] %s exact cyclic runs" % name)
        for mut in ("A" * (a + 1) + "C" + "G" * g + "T" * (398 - a - g),
                    "A" * a + "C" + "G" * (g + 1) + "T" * (398 - a - g)):
            mr = []
            i = 0
            while i < L:
                j = i
                while j < L and mut[j] == mut[i]:
                    j += 1
                mr.append((mut[i], j - i))
                i = j
            ck(mut != S and mr != runs,
               "[B] %s run-length mutation caught" % name)

        def rb(q):
            ch = S[q]
            k = 0
            while k < 15 and S[(q - k) % L] == ch:
                k += 1
            return k

        def rf(q):
            ch = S[q]
            k = 0
            while k < 15 and S[(q + k) % L] == ch:
                k += 1
            return k

        alpha = {ch: (rb(tr.p - 1) if S[tr.p - 1] == ch else 0) for ch in "AGT"}
        beta = {ch: (rf(tr.p + 1) if S[(tr.p + 1) % L] == ch else 0)
                for ch in "AGT"}
        arc_ok = True
        for ch in "AGT":
            if alpha[ch] + beta[ch] >= 15:
                M = M_threshold(alpha[ch], beta[ch])
                for ln in (r[1] for r in runs if r[0] == ch):
                    arc_ok = arc_ok and ln < M
        ck(arc_ok, "[B] %s ARC fails (exact M per letter)" % name)
        if a >= 15:
            ck(tr.W[15] == "A" * 15 + "C", "[B] %s W_15 = A^15 C" % name)
            ck(3 * F15[a] * F15[g] > 60 ** (a + g),
               "[B] %s SPLITF fails: F(a)F(g) > 1/3" % name)
        else:
            ck(tr.W[15] != "A" * 15 + "C",
               "[B] %s SPLITF premise vacuous" % name)
        ck(all(not (alpha[ch] == 15 and beta[ch] == 15) for ch in "AGT"),
           "[B] %s SPLITCLEAN vacuous" % name)
        RESPRIME[name] = True


# ============================================================ [C] CRT masses
PRIME_TOP = 7099999
# earlier O5 prime ranges recorded in the accepted notes (mine must avoid all)
EARLIER_RANGES = [(0, 6000000), (5998481, 5999993), (6498343, 6499991),
                  (6548299, 6549979), (6798413, 6799999), (6998357, 6999997),
                  (7298209, 7299961), (7599000, 7601000)]


def cache_path(cache_dir, name):
    return os.path.join(cache_dir, name + ".jsonl") if cache_dir else None


def residue_task(task):
    import json
    name, S, primes, cache_dir = task
    tr = Truth(S)
    known = {}
    cp = cache_path(cache_dir, name)
    if cp and os.path.exists(cp):
        for line in open(cp):
            try:
                rec = json.loads(line)
            except ValueError:
                continue
            if rec.get("word") == S:
                known[int(rec["p"])] = rec
        for p in sorted(known)[:2]:
            res, Wp = modular_residues(tr, p)
            if Wp != known[p]["W"] or list(res) != known[p]["res"]:
                known = {}
                break
    out = {}
    fh = None
    if cache_dir:
        os.makedirs(cache_dir, exist_ok=True)
        fh = open(cp, "a")
    chunk = int(os.environ.get("O5R7A_CHUNK", "0") or 0)
    done = 0
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        if chunk and done >= chunk:
            break
        res, Wp = modular_residues(tr, p)
        done += 1
        out[p] = (res, Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": p, "W": Wp,
                                 "res": list(map(int, res))}) + "\n")
            fh.flush()
    if fh:
        fh.close()
    return name, out


def union_u(L, psi, cap=200):
    """Smallest u >= 3 satisfying the (I-VOTE) union condition at psi."""
    loL, hiL = ln_bounds(L)
    for u in range(3, cap):
        if 2 * L * (u + 2) * psi * psi >= hiL + (u + 3) * LN2_HI:
            return u
    return None


def blockC():
    print("== [C] exact located masses by CRT, my own prime set")
    import multiprocessing
    need = (60 ** 400).bit_length()
    primes = primes_down(PRIME_TOP, need)
    prod = 1
    for p in primes:
        prod *= p
    ck(prod > 60 ** 400, "[C] prime product exceeds 60^400")
    ck(min(primes) > 7090000 and max(primes) <= PRIME_TOP,
       "[C] my prime range [%d, %d]" % (min(primes), max(primes)))
    ck(all(max(primes) < lo or min(primes) > hi
           for lo, hi in EARLIER_RANGES),
       "[C] disjoint from every recorded earlier O5 prime range")
    WDS = {}
    for name, a, g in FAMILY:
        tr = Truth(word_of(a, g))
        WDS[name] = tr
        ck(tr.n * max(primes) ** 2 < 2 ** 53,
           "[C] %s exactness bound n*p^2 < 2^53" % name)
    cache_dir = os.environ.get("O5R7A_CACHE")
    chunks = []
    for name, a, g in FAMILY:
        half = (len(primes) + 1) // 2
        chunks.append((name, word_of(a, g), primes[:half], cache_dir))
        chunks.append((name, word_of(a, g), primes[half:], cache_dir))
    RAW = {}
    nproc = 2 if len(chunks) > 1 else 1
    t0 = time.time()
    with multiprocessing.get_context("fork").Pool(nproc) as pool:
        for name, out in pool.imap_unordered(residue_task, chunks):
            RAW.setdefault(name, {}).update(out)
    print("   residue pass %.1fs with %d processes" % (time.time() - t0, nproc))
    if os.environ.get("O5R7A_CHUNK"):
        print("   chunk mode: stopping before the CRT pass (resume with "
              "the cache)")
        return
    for name, a, g in FAMILY:
        tr = WDS[name]
        L = tr.L
        allp = sorted(RAW[name])
        ck(allp == primes, "[C] %s has every prime" % name)
        rows = [RAW[name][p][0] for p in primes]
        Ws = [RAW[name][p][1] for p in primes]
        ck(all(0 <= r < p for p, row in zip(primes, rows) for r in row),
           "[C] %s residues in range" % name)
        D, modulus = crt_all(rows, primes, 60 ** L)
        Wint = crt_all([[v] for v in Ws], primes, 60 ** L)[0][0]
        ck(modulus > 60 ** L, "[C] %s CRT modulus exceeds 60^400" % name)
        ck(all(0 <= D[o] < 60 ** L for o in range(L)),
           "[C] %s every origin value in its a priori range" % name)
        ck(Wint < 60 ** L, "[C] %s W in its a priori range" % name)
        ck(all(D[o] % p == rows[j][o] for o in range(L)
               for j, p in enumerate(primes)),
           "[C] %s every value reduces to every residue" % name)
        N = sum(D)
        ck(0 < N < 60 ** L, "[C] %s 0 < N < 60^L" % name)
        P = Fr(N, 60 ** L)
        P0 = Fr(D[0], 60 ** L)
        psi0 = 2 * P0 - P - Fr(1, 10)
        M = {}
        Gex = {}
        for r in range(16, L - 15):
            base = tr.Z[r]
            Br = sum(D[d] for d in range(1, L) if tr.Z[(r - d) % L] != base)
            Gr = sum(D[d] for d in range(1, L) if tr.Z[(r - d) % L] == base)
            M[r] = Fr(N - 2 * Br, 60 ** L) - Fr(1, 10)
            Gex[r] = Fr(Gr, 60 ** L)
        argmin = min(M, key=lambda r: (M[r], r))
        psi = M[argmin]
        Tex = min(Gex.values())
        ck(all(M[r] == psi0 + 2 * Gex[r] for r in M),
           "[C] %s M_r = Psi_0 + 2 G'_r at every counter" % name)
        ck(psi == psi0 + 2 * Tex, "[C] %s Psi = Psi_0 + 2 T_exact" % name)
        Trun = None
        for r in range(16, L - 15):
            base = tr.Z[r]
            j = 0
            while j < L - 1 and tr.Z[(r - j - 1) % L] == base:
                j += 1
            k = 0
            while k < L - 1 and tr.Z[(r + k + 1) % L] == base:
                k += 1
            ln = j + k + 1
            gv = Fr(sum(D[d] for d in range(1, j + 1))
                    + sum(D[(-d) % L] for d in range(1, ln - j)), 60 ** L)
            ck(Gex[r] >= gv, "[C] %s r=%d exact G' >= run form" % (name, r))
            Trun = gv if Trun is None else min(Trun, gv)
        ck(Trun <= Tex, "[C] %s T_run <= T_exact" % name)
        ck(psi >= psi0 + 2 * Trun, "[C] %s Psi >= Psi_0 + 2 T_run" % name)
        ck(psi >= psi0, "[C] %s Psi >= Psi_0" % name)
        Q = P - P0
        ck(Q <= 1 - P_LOC, "[C] %s Q = P - P_0 <= 1 - p_loc" % name)
        ck(P0 <= P and P0 <= P_LOC, "[C] %s 0 <= P_0 <= min(P, p_loc)" % name)
        u = union_u(L, psi) if psi > 0 and 2 * L * psi * psi > LN2_HI else None
        if u is not None and u > 3:
            loL, hiL = ln_bounds(L)
            ck(2 * L * (u + 1) * psi * psi < loL + (u + 2) * LN2_LO,
               "[C] %s u = %d minimal" % (name, u))
        RED_pos = psi0 > 0
        RED_exact = bool(psi > 0 and u is not None)
        RES2 = RESPRIME[name] and P > Fr(1, 3)
        RES3 = RES2 and not RED_exact
        RESULTS[name] = dict(D=D, P=P, P0=P0, psi0=psi0, psi=psi, M=M,
                             argmin=argmin, Tex=Tex, Trun=Trun, u=u,
                             RED_pos=RED_pos, RED_exact=RED_exact,
                             RES2=RES2, RES3=RES3)
        print("   %-9s P=%.15f P0=%.15f psi0=%+.6f psi=%+.6f (r=%d) "
              "u*=%s RES2=%s RED_exact=%s RES3=%s"
              % (name, float(P), float(P0), float(psi0), float(psi),
                 argmin, u, RES2, RED_exact, RES3))


# ============================================================ [D] S_sum/Phi
def hit_prob(tr, sigma, cache):
    L = tr.L
    w = tr.w
    key = tuple(tr.Z[(sigma - (w - 1) + i) % L] for i in range(2 * w - 1))
    if key in cache:
        return cache[key]
    n = tr.n
    dp = [0] * n
    dp[0] = 1
    for step in range(2 * w - 1):
        av = AID[key[step]]
        jn = 2 * w - 2 - step
        ndp = [0] * n
        for v in range(n):
            base = dp[v]
            if not base:
                continue
            for ci in range(4):
                nv = tr.go[v][ci]
                if step >= w - 1 and jn in tr.out[nv]:
                    continue
                ndp[nv] += base * (57 if ci == av else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** (2 * w - 1))
    cache[key] = val
    return val


def blockD():
    print("== [D] exact S_sum / Phi, classifications, covering chain")
    for name, a, g in FAMILY:
        tr = Truth(word_of(a, g))
        L = tr.L
        cache = {}
        ck(hit_prob(tr, 0, cache) == P_LOC, "[D] %s f(0) = p_loc exactly" % name)
        S_sum = sum((hit_prob(tr, sig, cache) for sig in range(1, L)), Fr(0))
        Phi = P_LOC - S_sum - Fr(1, 10)
        ex = RESULTS[name]
        ex["S_sum"] = S_sum
        ex["Phi"] = Phi
        ck(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
           "[D] %s joint law" % name)
        ck(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi" % name)
        ck(ex["psi0"] - Phi > Fr(19, 50), "[D] %s joint-law slack > 0.38" % name)
        ck(ex["P0"] >= ex["P"] - (1 - P_LOC),
           "[D] %s P_0 >= P - (1 - p_loc)" % name)
        Q = ex["P"] - ex["P0"]
        if ex["psi0"] <= 0:
            ck(ex["P"] <= 2 * Q + Fr(1, 10),
               "[D] %s P_0-poor: P <= 2Q + 1/10" % name)
            ck(ex["P"] <= C_THR, "[D] %s P_0-poor: P <= c" % name)
        if 0 < ex["psi"] and ex["psi"] ** 2 <= LN2_HI / (2 * L):
            ck(ex["P"] <= 2 * Q + Fr(1, 10) + ex["psi"],
               "[D] %s small margin: P <= 2Q + 1/10 + Psi" % name)
            ck(ex["P"] <= Fr(5891, 10000),
               "[D] %s small margin: P <= 0.5891" % name)
        ck(not (Phi > 0), "[D] %s Phi < 0, not RED" % name)
        print("   %-9s S_sum=%.9f Phi=%+.9f" % (name, float(S_sum), float(Phi)))


# ============================================================ [E] text pins
def blockE():
    print("== [E] note text and gap map")
    here = os.path.dirname(os.path.abspath(__file__))
    note_p = os.path.join(here, "x10-o5-res7-506.md")
    map_p = os.path.join(here, "m2-gap-map-506.md")
    ck(os.path.exists(note_p), "[E] note exists")
    ck(os.path.exists(map_p), "[E] gap map exists")
    text = open(note_p).read()
    ck("O5 stays **OPEN**" in text, "[E] note keeps O5 OPEN")
    for name in RESULTS:
        ex = RESULTS[name]
        ck("%.15f" % float(ex["P"]) in text,
           "[E] note displays P of %s" % name)
        ck("%.15f" % float(ex["P0"]) in text,
           "[E] note displays P_0 of %s" % name)
        ck("%.6f" % float(ex["psi"]) in text,
           "[E] note displays the minimum margin of %s" % name)
        ck("%.9f" % float(ex["S_sum"]) in text,
           "[E] note displays S_sum of %s" % name)
    ag = [nm for nm in RESULTS if RESULTS[nm]["P"] > Fr(1, 3)]
    for nm in ag:
        ck(RESULTS[nm]["RES2"] and RESULTS[nm]["RED_exact"]
           and not RESULTS[nm]["RES3"],
           "[E] %s is in RES2 cap RED_exact, not RES3" % nm)
    for nm in RESULTS:
        if RESULTS[nm]["P"] <= Fr(1, 3):
            ck(not RESULTS[nm]["RES2"], "[E] %s below the gate" % nm)
    if ag:
        mn = min(ag, key=lambda nm: RESULTS[nm]["psi"])
        ck("%.6f" % float(RESULTS[mn]["psi"]) in text,
           "[E] note displays the smallest above-gate margin")
    nm = sorted(RESULTS)[0]
    disp = "%.15f" % float(RESULTS[nm]["P"])
    mut = disp[:-1] + str((int(disp[-1]) + 1) % 10)
    ck(mut != disp and mut not in text,
       "[E] a one-digit mutation of a displayed P is caught")
    m = open(map_p).read()
    ck("x10-o5-res7-506.md" in m, "[E] gap map cites the res7 note")
    i = m.find("### O5.")
    j = m.find("### O6.", i)
    ck(i >= 0 and "OPEN" in m[i:j], "[E] O5 entry still OPEN")

    def o5_open(t):
        x = t.find("### O5.")
        y = t.find("### O6.", x)
        return x >= 0 and "OPEN" in t[x:y]

    ck(o5_open(m), "[E] O5 OPEN pin holds")
    ck(not o5_open(m[:i] + m[i:j].replace("OPEN", "CLOSED") + m[j:]),
       "[E] O5 OPEN pin is sensitive to the label")


# ============================================================ [G] cross pins
def count_primes(lo, hi):
    return [q for q in range(lo, hi + 1) if is_prime(q)]


def blockG():
    print("== [G] cross pins: prime sets, state counts, ratios, families")
    # the packet's prime set, recomputed from its displayed range
    pkt = count_primes(6798413, 6799999)
    ck(len(pkt) == 105, "[G] the packet's range holds 105 primes")
    prod = 1
    for p in pkt:
        prod *= p
    ck(prod.bit_length() == 2384, "[G] the packet's prime product is 2384 bits")
    ck(prod > 60 ** 400, "[G] the packet's prime product exceeds 60^400")
    for lo, hi in EARLIER_RANGES:
        if (lo, hi) == (6798413, 6799999):
            continue        # the packet's own range
        ck(max(pkt) < lo or min(pkt) > hi,
           "[G] the packet's range is disjoint from a recorded earlier set")
    # AC state counts of the twelve family words and of the dropped words
    NS = {}
    for name, a, g in FAMILY_ALL:
        NS[name] = Truth(word_of(a, g)).n
    ck(all(NS[nm] in (152, 166, 178) for nm in NS),
       "[G] every family word has n in {152, 166, 178}")
    ck(all(nm * max(pkt) ** 2 < 2 ** 53 for nm in NS.values()),
       "[G] the exactness bound holds on every family word at the packet's top prime")
    dropped = ["A" * 4 + "C" + "G" * 152 + "T" * 243,
               "A" * 8 + "C" + "G" * 151 + "T" * 240,
               "A" * 8 + "C" + "G" * 170 + "T" * 221]
    nd = [Truth(S).n for S in dropped]
    ck(nd == [196, 208, 208], "[G] the dropped words have n = 196, 208, 208")
    # per-word thresholds: the n=196 word fails only above 6.779e6, the
    # n=208 words above 6.5806e6 (the note says 6.58e6 for all three)
    ck(nd[0] * 6779018 ** 2 < 2 ** 53 < nd[0] * 6779019 ** 2,
       "[G] n=196 threshold is sqrt(2^53/196) = 6.779e6")
    ck(nd[1] * 6580565 ** 2 < 2 ** 53 < nd[1] * 6580566 ** 2,
       "[G] n=208 threshold is sqrt(2^53/208) = 6.5806e6")
    # the ratio 0.046290 / sqrt(ln2/800) rounds to 1.57
    lo, hi = ln_bounds(Fr(2))
    # sqrt(ln2/800) bracketed by squaring
    s_lo, s_hi = Fr(2943, 100000), Fr(2944, 100000)
    ck(s_lo ** 2 < LN2_LO / 800 and LN2_HI / 800 < s_hi ** 2,
       "[G] 0.029431... = sqrt(ln2/800) in (0.02943, 0.02944)")
    r = Fr(46290, 1000000) / s_hi
    ck(Fr(157, 100) <= r < Fr(158, 100),
       "[G] 0.046290 / sqrt(ln2/800) rounds to 1.57")
    # the ceiling tuple also satisfies the repaired step Q <= 1 - p_loc
    ck(Fr(2, 5) - Fr(1, 4) <= 1 - P_LOC,
       "[G] ceiling tuple: Q = P - P_0 = 3/20 <= 1 - p_loc")
    # Cor 2.2(b)'s conclusion with the repaired step: 61/100 - c > 0
    ck(Fr(61, 100) - C_THR > 0, "[G] 61/100 - c > 0")
    # P_0-poor family words stay at P <= 0.2635; above-gate Psi_0 >= 0.0460
    poor = [nm for nm in RESULTS if RESULTS[nm]["psi0"] <= 0]
    ck(all(RESULTS[nm]["P"] <= Fr(2635, 10000) for nm in poor),
       "[G] every P_0-poor family word has P <= 0.2635")
    ag = [nm for nm in RESULTS if RESULTS[nm]["P"] > Fr(1, 3)]
    ck(all(RESULTS[nm]["psi0"] >= Fr(46, 1000) for nm in ag),
       "[G] every above-gate family word has Psi_0 >= 0.0460")
    # the V_P row reproduces the audited res4/res6 values
    ex = RESULTS.get("V_P")
    if ex is not None:
        ck("%.15f" % float(ex["P"]) == "0.214198433334861",
           "[G] V_P P reproduces the res4 value")
        ck("%.15f" % float(ex["P0"]) == "0.141374975047731",
           "[G] V_P P_0 reproduces the res4 value")
        ck("%.6f" % float(ex["psi"]) == "0.028284" and ex["argmin"] == 305,
           "[G] V_P Psi = 0.028284 at r = 305 reproduces the res4 value")
        ck("%.9f" % float(ex["Phi"]) == "-0.876205849",
           "[G] V_P Phi reproduces the res4 value")

# ============================================================ main
def main():
    t0 = time.time()
    block0()
    blockA()
    if not USE_QUICK:
        blockB()
        blockC()
        if os.environ.get("O5R7A_CHUNK"):
            print("   chunk mode: stopping before the CRT pass")
            print()
            print("%d checks, %d failed" % (CHECKS, len(FAILS)))
            if FAILS:
                sys.exit(1)
            print("OK")
            return
        blockD()
        blockG()
        blockE()
    print("   %.1fs" % (time.time() - t0))
    print()
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    if FAILS:
        sys.exit(1)
    print("OK")


if __name__ == "__main__":
    main()
