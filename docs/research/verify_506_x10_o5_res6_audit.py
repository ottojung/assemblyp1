#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res6-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400).

No code is shared with the packet verifier verify_506_x10_o5_res6.py: my own
Aho-Corasick construction, my own step application, my own prefix/suffix
factorisation, my own CRT, my own prime set (the primes in [6.5e6, 6.55e6],
disjoint from the packet's [6498343, 6499991], from the res5 set
[7298209, 7299961], from the res4 set [6998357, 6999997] and from every
earlier O5 set below 6e6), my own 31-window hit DP and my own F_J automaton.
Exact decisions are made on Python integers or fractions.Fraction; float64
is only a carrier for modular matrix products whose every partial sum is an
integer below 2^53 (the bound n*p^2 < 2^53 is checked per word).

Blocks:
  [0] constants: rigorous log brackets; p_loc by my own exact DP;
      c = 2 - 2 p_loc + 1/10, the P >= 61/100 union arithmetic; the
      located-bound ceiling tuple.
  [A] exhaustive exact toys (uniform start, hits relative to the true
      origin): my trace against brute force at every origin; the margin
      decomposition M_r = Psi_0 + 2 G'_r; the run containment in both
      directions (left run via Z[r-d], right run via Z[r+d]); T_run <=
      T_exact and Psi = Psi_0 + 2 T_exact; the located bounds of
      Proposition 2.1; the joint-law identity and inequality.
  [B] structural RES' facts of the family words; the F_J thresholds.
  [C] exact located masses by my own CRT: every origin mass, P, P_0,
      Psi_0, every margin, T_run, T_exact, the RED_pos/RED_exact decisions
      with the minimal u, and the gate decision; every printed cell of the
      note's table is compared.
  [D] exact S_sum / Phi by my own 31-window DP; f(0) = p_loc; the
      RES''/RES''' classifications; the joint-law slack.
  [E] note text and gap map.

Usage: python3 verify_506_x10_o5_res6_audit.py [--full]
The default run covers the four words of the note's table (W_02, W_18,
W_20, W_P); --full is accepted for symmetry and covers the same four (the
note's default table has these four rows).

An optional development cache O5_RES6_AUDIT_CACHE=<dir> stores each prime's
residues per word so an interrupted run resumes; it changes no decision
(cached records are re-validated by the word identity and by two fresh spot
residues).  Off by default.

Prints a check count and OK on success."""
import concurrent.futures as cf
import itertools
import json
import os
import sys
import time
from collections import deque
from fractions import Fraction as Fr

# pin BLAS/OpenMP to one thread per worker: two worker processes share four
# cores, and oversubscription measurably slows the dense step products
for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_var, "1")

import numpy as np

CHECKS = 0
FAILS = []
T0 = time.time()


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


def stamp(tag):
    print("   %s at %s (%.1fs)" % (tag, time.strftime("%H:%M:%S"),
                                   time.time() - T0), flush=True)


# ------------------------------------------------------ rigorous logs
def atanh_bounds(z, terms=90):
    """2 atanh(z) = ln((1+z)/(1-z)) bracketed by its alternating tail."""
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    tail = 2 * zp / ((2 * terms + 1) * (1 - z * z))
    return 2 * s, 2 * s + tail


def ln_bounds(x, terms=90):
    """Rigorous [lo, hi] for ln(x), x an exact positive rational."""
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo, hi = atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = atanh_bounds(Fr(1, 3), terms)
    if m >= 0:
        return lo + m * l2lo, hi + m * l2hi
    return lo + m * l2hi, hi + m * l2lo


# ------------------------------------------------------ constants
def p_loc_dp():
    """P(a clean run of 16 occurs in 31 positions), exact integer DP."""
    dp = {(0, 0): 1}
    for _ in range(31):
        nd = {}
        for (run, ok), v in dp.items():
            nr = min(16, run + 1)
            key = (nr, 1 if (ok or nr == 16) else 0)
            nd[key] = nd.get(key, 0) + 19 * v
            nd[(0, ok)] = nd.get((0, ok), 0) + v
        dp = nd
    return Fr(sum(v for (run, ok), v in dp.items() if ok), 20 ** 31)


print("== [0] constants and log brackets")
LN2_LO, LN2_HI = ln_bounds(2)
LN400_LO, LN400_HI = ln_bounds(400)
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln 2 bracket pins 0.693147")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln 400 bracket pins 5.991")
P_LOC = p_loc_dp()
check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
      "[0] p_loc = 2019089894973348173767/2621440000000000000000")
check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")
check(P_LOC - Fr(1, 10) > Fr(670221, 1000000), "[0] p_loc - 1/10 > 0.670221")
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
check(Fr(5595, 10000) < C_THR < Fr(5596, 10000),
      "[0] c = 2 - 2 p_loc + 1/10 in (0.5595, 0.5596)")
check(Fr(61, 100) - C_THR > 0, "[0] 61/100 > c")
check(10 * 400 * (Fr(61, 100) - C_THR) ** 2 > LN400_HI + 6 * LN2_HI,
      "[0] u = 3 union condition at P = 61/100, L = 400 (upper logs)")
check(10 * (Fr(61, 100) - C_THR) ** 2 > Fr(1, 400),
      "[0] L -> 10 L (61/100-c)^2 - ln L is increasing for L >= 400")
P_T, P0_T, SS_T, SG_T = Fr(2, 5), Fr(1, 4), Fr(7, 10), Fr(11, 20)
S1_T = SS_T - SG_T
check(S1_T == Fr(3, 20), "[0] ceiling tuple: S1 = S_sum - Sigma0 = 3/20")
check(P0_T >= P_LOC - SG_T, "[0] ceiling tuple: P_0 >= p_loc - Sigma0")
check(P0_T >= P_T - S1_T, "[0] ceiling tuple: P_0 >= P - S1")
check(P_T <= P_LOC + S1_T, "[0] ceiling tuple: P <= p_loc + S1")
check(2 * P0_T - P_T >= P_LOC - SS_T,
      "[0] ceiling tuple: 2P_0 - P >= p_loc - S_sum")
check(0 <= P0_T <= min(P_T, P_LOC), "[0] ceiling tuple: P_0 <= min(P, p_loc)")
check(P_T > Fr(1, 3), "[0] ceiling tuple: P > 1/3")
check(2 * P0_T - P_T - Fr(1, 10) == 0, "[0] ceiling tuple: Psi_0 = 0")
check(P_T < C_THR, "[0] ceiling tuple: P < c (the threshold gives nothing)")
stamp("[0] done")

ALPH = "ACGT"


# ------------------------------------------------------ Aho-Corasick
def build_ac(patterns, alph):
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
    trans = [[0] * len(alph) for _ in range(n)]
    outs = [set() for _ in range(n)]
    dq = deque()
    for ci in range(len(alph)):
        w = goto[0].get(alph[ci], 0)
        trans[0][ci] = w
        if w:
            fail[w] = 0
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(len(alph)):
            w = goto[v].get(alph[ci])
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs]


def setup(S, w=16):
    """SING word S: c* least singleton at p, Z[t] = S[p+t], W_j = S[p-j..]."""
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    ones = sorted(a for a in cnt if cnt[a] == 1)
    assert len(ones) == 1, "not SING with a unique least singleton"
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    W = ["".join(S[(p - j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(W, ALPH)
    return dict(S=S, L=L, p=p, c=c, Z=Z, W=W, trans=trans, outs=outs, w=w)


# ------------------------------------------------------ step machinery
def prep_fast(st):
    """Grouped index structures for sparse left/right products."""
    trans, outs = st["trans"], st["outs"]
    n = len(trans)
    IDX = np.array(trans, dtype=np.int64)
    SORT = []
    for ch in range(4):
        tgt = IDX[:, ch]
        perm = np.argsort(tgt, kind="stable")
        ts = tgt[perm]
        starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
        uniq = ts[starts]
        SORT.append((perm, starts, uniq))
    # source-indexed masks: MASK[s, ch] describes the target of (s, ch)
    MASK = np.array([[0.0 if outs[IDX[s, ch]] else 1.0 for ch in range(4)]
                     for s in range(n)])
    ALLOW = {}
    for allow in list(range(st["w"])) + [None]:
        ALLOW[allow] = np.array(
            [[1.0 if ((not outs[IDX[s, ch]])
                      or (allow is not None and outs[IDX[s, ch]] == {allow}))
              else 0.0 for ch in range(4)] for s in range(n)])
    # target-indexed masks: MASK_T[t, ch] describes t itself (right products)
    MASK_T = np.array([[0.0 if outs[t] else 1.0 for ch in range(4)]
                       for t in range(n)])
    ALLOW_T = {}
    for allow in list(range(st["w"])) + [None]:
        ALLOW_T[allow] = np.array(
            [[1.0 if ((not outs[t]) or (allow is not None
                                       and outs[t] == {allow})) else 0.0
              for ch in range(4)] for t in range(n)])
    return dict(IDX=IDX, SORT=SORT, MASK=MASK, ALLOW=ALLOW, MASK_T=MASK_T,
                ALLOW_T=ALLOW_T, n=n)


def noout_w(fast, letter):
    w = [57.0 if ALPH[ch] == letter else 1.0 for ch in range(4)]
    return [w[ch] * fast["MASK"][:, ch] for ch in range(4)]


def spec_w(fast, letter, allow):
    w = [57.0 if ALPH[ch] == letter else 1.0 for ch in range(4)]
    return [w[ch] * fast["ALLOW"][allow][:, ch] for ch in range(4)]


def noout_w_t(fast, letter):
    w = [57.0 if ALPH[ch] == letter else 1.0 for ch in range(4)]
    return [w[ch] * fast["MASK_T"][:, ch] for ch in range(4)]


def left_step(X, fast, wv):
    """(M X) for a step matrix M with column weights wv[ch][s]."""
    IDX = fast["IDX"]
    out = wv[0][:, None] * X[IDX[:, 0]]
    for ch in range(1, 4):
        if wv[ch].any():
            out += wv[ch][:, None] * X[IDX[:, ch]]
    return out


def right_step(X, fast, wv):
    """(X M): Y[:, tgt] += wv[ch][src] X[:, src], grouped by target."""
    out = np.zeros_like(X)
    for ch in range(4):
        if not wv[ch].any():
            continue
        perm, starts, uniq = fast["SORT"][ch]
        Y = np.add.reduceat(X[:, perm], starts, axis=1)
        out[:, uniq] += wv[ch][uniq] * Y
    return out


def matmod(A, B, p):
    """(A @ B) mod p for float64 integer carriers, exact if n p^2 < 2^53."""
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def trace_residues(st, p, fast):
    """(T_o - W) mod p for every origin o, and W mod p.

    T_o = trace(Seg_o MID_o), MID_o = G_{o+w} F_o for o+w <= L and
    G_a F_a (a = o+w-L) otherwise; Seg_o is the 16-step special segment.
    Memory-lean: only the prefix products F_o are stored; the suffix
    products G_{o+w} are maintained by one left multiply per step while o
    decreases.  trace(Seg MID) = sum(Seg * MID) with the int64 sum bounded
    below 2^63 (entries < p^2 = 4.3e13, 208^2 terms).
    """
    L, w, Z = st["L"], st["w"], st["Z"]
    n = len(st["trans"])
    I = np.eye(n, dtype=np.float64)
    F = [None] * L
    cur = I.copy()
    for b in range(L):
        F[b] = cur
        cur = np.mod(right_step(cur, fast, noout_w_t(fast, Z[b])), p)
    Wp = int(round(np.trace(cur))) % p
    segcache = {}
    res = [None] * L

    def seg(o):
        key = "".join(Z[(o + i) % L] for i in range(w))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = I.copy()
            for i in range(w - 1, -1, -1):
                Seg = np.mod(left_step(Seg, fast,
                                       spec_w(fast, Z[(o + i) % L],
                                              w - 1 - i)), p)
            segcache[key] = Seg
        return Seg

    G = I.copy()          # G_L
    for o in range(L - w, -1, -1):
        MID = matmod(G, F[o], p)
        res[o] = (int(np.sum((seg(o) * MID.T).astype(np.int64),
                             dtype=np.int64)) - Wp) % p
        if o > 0:
            G = np.mod(left_step(G, fast, noout_w(fast, Z[o + w - 1])), p)
    # wrapped origins o = L-w+a (a = 1..w-1): MID = A_a CORE C_a with
    # A_a = N_a..N_{w-1}, CORE = N_w..N_{L-w-1}, C_a = N_{L-w}..N_{L-w+a-1}
    CORE = I.copy()
    for v in range(L - w - 1, w - 1, -1):
        CORE = np.mod(left_step(CORE, fast, noout_w(fast, Z[v])), p)
    Aa = {w: I.copy()}
    for a in range(w - 1, 0, -1):
        Aa[a] = np.mod(left_step(Aa[a + 1], fast, noout_w(fast, Z[a])), p)
    Ca = {0: I.copy()}
    for a in range(1, w):
        Ca[a] = np.mod(right_step(Ca[a - 1], fast,
                                  noout_w_t(fast, Z[L - w + a - 1])), p)
    for a in range(1, w):
        o = L - w + a
        MID = matmod(matmod(Aa[a], CORE, p), Ca[a], p)
        res[o] = (int(np.sum((seg(o) * MID.T).astype(np.int64),
                             dtype=np.int64)) - Wp) % p
    return res, Wp


# ------------------------------------------------------ primes / CRT
def is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11):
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


def crt(residues, primes, bound):
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# ------------------------------------------------------ toys
def toy_law(truth, w):
    """Exact (P_d, f_sigma, J(0,sigma), bracket) for one toy truth.

    P_d = P[all hit origins equal d] (origin relative to the true origin),
    f_sigma = P[hit at origin sigma], J = P[hit at 0 and at sigma],
    bracket = E[(N - 2 1_{O_0}) 1_{N>=2}].  Uniform start, exact.
    """
    L = len(truth)
    cnt = {a: truth.count(a) for a in set(truth)}
    cmin = sorted(a for a in cnt if cnt[a] == 1)[0]
    p = truth.index(cmin)
    Wl = ["".join(truth[(p - j + i) % L] for i in range(w)) for j in range(w)]
    Pd = {}
    f = {}
    J = {}
    bracket = Fr(0)
    for y in itertools.product(ALPH, repeat=L):
        for x in range(L):
            pr = Fr(1)
            for i in range(L):
                pr *= Fr(19, 20) if y[i] == truth[(x + i) % L] else Fr(1, 60)
            q = pr / L
            origins = set()
            for t in range(L):
                for j, pat in enumerate(Wl):
                    if all(y[(t + i) % L] == pat[i] for i in range(w)):
                        origins.add((t + j - (p - x)) % L)
            for o in origins:
                f[o] = f.get(o, Fr(0)) + q
            if 0 in origins:
                for o in origins:
                    J[o] = J.get(o, Fr(0)) + q
            N = len(origins)
            if N == 1:
                o = next(iter(origins))
                Pd[o] = Pd.get(o, Fr(0)) + q
            if N >= 2:
                bracket += q * (N - 2 * (1 if 0 in origins else 0))
    return dict(Z=[truth[(p + t) % L] for t in range(L)], p=p, Pd=Pd, f=f,
                J=J, bracket=bracket)


def toy_trace(truth, w):
    """Integer trace numerators (T_o - W) for one toy truth, exact."""
    st = setup(truth, w)
    L, Z, trans, outs = st["L"], st["Z"], st["trans"], st["outs"]
    n = len(trans)

    def step(letter, allow):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = trans[s][ci]
                ob = outs[b]
                if (not ob) or (allow is not None and ob == frozenset({allow})):
                    M[s][b] += 57 if ch == letter else 1
        return M

    def mul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)]

    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Wm = I
    for v in range(L):
        Wm = mul(Wm, step(Z[v], None))
    Wtr = sum(Wm[i][i] for i in range(n))
    D = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            M = mul(M, step(Z[v], (w - 1 - d) if d <= w - 1 else None))
        D.append(sum(M[i][i] for i in range(n)) - Wtr)
    return D, Wtr, 60 ** L


def check_toy(truth, w):
    tl = toy_law(truth, w)
    Z, Pd, f, J = tl["Z"], tl["Pd"], tl["f"], tl["J"]
    L = len(truth)
    ploc = f.get(0, Fr(0))
    D, Wtr, den = toy_trace(truth, w)
    check(all(Fr(D[o], den) == Pd.get(o, Fr(0)) for o in range(L)),
          "[A] %s w=%d: my trace = brute-force located masses at every origin"
          % (truth, w))
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    Phi = ploc - sum(f.get(s, Fr(0)) for s in range(1, L)) - Fr(1, 10)
    check(2 * P0 - P - Fr(1, 10) == Phi + tl["bracket"],
          "[A] %s w=%d: joint-law identity 2P_0-P-1/10 = Phi + bracket"
          % (truth, w))
    check(tl["bracket"] >= 0,
          "[A] %s w=%d: joint-law inequality bracket >= 0" % (truth, w))
    check(psi0 >= Phi, "[A] %s w=%d: Psi_0 >= Phi" % (truth, w))
    S_sum = sum(f.get(s, Fr(0)) for s in range(1, L))
    Sigma0 = sum(J.get(s, Fr(0)) for s in range(1, L))
    S1 = S_sum - Sigma0
    check(P0 >= ploc - Sigma0,
          "[A] %s w=%d: P_0 >= p_loc - Sigma0" % (truth, w))
    check(P0 >= P - S1, "[A] %s w=%d: P_0 >= P - S1" % (truth, w))
    check(P <= ploc + S1, "[A] %s w=%d: P <= p_loc + S1" % (truth, w))
    check(2 * P0 - P >= ploc - S_sum,
          "[A] %s w=%d: 2P_0 - P >= p_loc - S_sum" % (truth, w))
    check(0 <= P0 <= min(P, ploc),
          "[A] %s w=%d: 0 <= P_0 <= min(P, p_loc)" % (truth, w))
    if P > C_THR:
        check(psi0 > 0, "[A] %s w=%d: P > c => Psi_0 > 0" % (truth, w))
    counters = [r for r in range(L) if min(r, L - r) >= w]

    def A(m):
        return sum(Pd.get(d, Fr(0)) for d in range(1, m + 1))

    def B(m):
        return sum(Pd.get(-d % L, Fr(0)) for d in range(1, m + 1))

    Tex = None
    Trun = None
    for r in counters:
        s = r
        while Z[(s - 1) % L] == Z[r]:
            s -= 1
        e = r
        while Z[(e + 1) % L] == Z[r]:
            e += 1
        ln = e - s + 1
        j = r - s
        check(all(Z[(r - d) % L] == Z[r] for d in range(1, j + 1)),
              "[A] %s w=%d r=%d: left run positions agree via Z[r-d]"
              % (truth, w, r))
        check(all(Z[(r + d) % L] == Z[r] for d in range(1, ln - j)),
              "[A] %s w=%d r=%d: right run positions agree via Z[r+d]"
              % (truth, w, r))
        Gp = sum(Pd.get(d, Fr(0)) for d in range(1, L)
                 if Z[(r - d) % L] == Z[r])
        Un = A(j) + B(ln - 1 - j)
        check(Gp >= Un,
              "[A] %s w=%d r=%d: G'_r >= A_j + B_{len-1-j}" % (truth, w, r))
        Mr = P - 2 * sum(Pd.get(d, Fr(0)) for d in range(1, L)
                         if Z[(r - d) % L] != Z[r]) - Fr(1, 10)
        check(Mr == psi0 + 2 * Gp,
              "[A] %s w=%d r=%d: M_r = Psi_0 + 2 G'_r" % (truth, w, r))
        Tex = Gp if Tex is None else min(Tex, Gp)
        Trun = Un if Trun is None else min(Trun, Un)
    check(Trun <= Tex, "[A] %s w=%d: T_run <= T_exact" % (truth, w))
    Psi = min(P - 2 * sum(Pd.get(d, Fr(0)) for d in range(1, L)
                          if Z[(r - d) % L] != Z[r]) - Fr(1, 10)
              for r in counters)
    check(Psi == psi0 + 2 * Tex,
          "[A] %s w=%d: Psi = Psi_0 + 2 T_exact" % (truth, w))


print("== [A] exhaustive exact toys")
for truth, w in [("AACAGC", 3), ("ACAGG", 2), ("AACAGG", 3)]:
    check_toy(truth, w)
stamp("[A] done")


# ------------------------------------------------------ F_J automaton
def fj_sequence(mmax, J):
    """F_J(m) for m = 0..mmax as integer numerators over 60^m (gen Lemma 2.2)."""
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
        seq.append(tot)
        if pos == mmax:
            break
        ndp = {}
        for (run, pend, found), base in dp.items():
            for wt, ch in ((57, "a"), (1, "c"), (2, "x")):
                nrun, npend, nfound = run, pend, found
                if ch == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j
                                         for j in J):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if ch == "c" else -1
                    nrun = 0
                key = (nrun, npend, nfound)
                ndp[key] = ndp.get(key, 0) + base * wt
        dp = ndp
    return seq


print("== [B] structural RES' facts and the F_J thresholds")
F15 = fj_sequence(291, {15})
check(F15[291] * 3 > 60 ** 291, "[B] F(291) > 1/3")
FCLEAN = fj_sequence(169, set(range(16)))
check(FCLEAN[168] * 3 > 60 ** 168 and FCLEAN[169] * 3 <= 60 ** 169,
      "[B] Fclean(168) > 1/3 >= Fclean(169)")
F0 = fj_sequence(291, {0})
check(F0[291] * 3 > 60 ** 291, "[B] F_{0}(291) > 1/3 (reversal of F_{15})")
check(F15[291] * 3 > 60 ** 291, "[B] M(15,0) = 292")

FAMILY = [("W_02", 2, 150), ("W_18", 77, 92), ("W_20", 47, 122),
          ("W_P", 95, 135)]
WORDS = {name: "A" * a + "C" + "G" * g + "T" * (399 - a - g)
         for name, a, g in FAMILY}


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


STS = {}
for name, a, g in FAMILY:
    S = WORDS[name]
    st = setup(S)
    STS[name] = st
    L = st["L"]
    check(L == 400, "[B] %s length 400" % name)
    check(st["c"] == "C" and st["p"] == a, "[B] %s c* = C at p = a" % name)
    check(cyclic_runs(S) == (("A", a), ("C", 1), ("G", g), ("T", 399 - a - g)),
          "[B] %s exact cyclic runs" % name)
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            prim = False
    check(prim, "[B] %s primitive" % name)
    seen = set()
    h16 = True
    for i in range(L):
        wv = "".join(S[(i + k) % L] for k in range(16))
        if wv in seen:
            h16 = False
            break
        seen.add(wv)
    check(not h16, "[B] %s outside H^(16)" % name)
    check(len(set(st["W"])) == 16, "[B] %s 16 distinct anchor windows" % name)
    if a >= 15:
        check(st["W"][15] == "A" * 15 + "C", "[B] %s W_15 = A^15 C" % name)
        check(F15[a] * F15[g] * 3 > 60 ** (a + g),
              "[B] %s SPLITF fails: F(%d)F(%d) > 1/3" % (name, a, g))
    else:
        check(st["W"][15] != "A" * 15 + "C",
              "[B] %s SPLITF premise vacuous (a < 15)" % name)
    check(st["W"][0] == "C" + "G" * 15, "[B] %s W_0 = C G^15" % name)
    check(a < 292 and g < 292, "[B] %s ARC fails (A-run %d, G-run %d < 292)"
          % (name, a, g))
    Rnum = 0
    for d in range(1, L):
        s = 0
        for j in range(16):
            m = sum(1 for i in range(16)
                    if S[(st["p"] - j - d + i) % L] == st["W"][j][i])
            s += 57 ** m
        Rnum += s
    R = Fr(Rnum, 60 ** 16)
    check(R > Fr(3, 8), "[B] %s R > 3/8 (R = %.12f)" % (name, float(R)))
    st["R"] = R
    print("   %s = A^%d C G^%d T^%d: R = %.12f" % (name, a, g, 399 - a - g,
                                                   float(R)))
stamp("[B] done")


# ------------------------------------------------ [C] exact located masses
print("== [C] exact located masses by my own CRT")
L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(6549999, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] my prime product exceeds 60^400")
check(min(PRIMES) > 6500000 and max(PRIMES) <= 6549999,
      "[C] my primes lie in (6.5e6, 6.55e6], above the packet's 6.5e6 top")
# the packet's displayed prime set, recomputed from its stated top 6499999
PKT_PRIMES, PKT_MOD = primes_down(6499999, NEED_BITS)
check(len(PKT_PRIMES) == 105 and min(PKT_PRIMES) == 6498343
      and max(PKT_PRIMES) == 6499991,
      "[C] the packet's 105 primes are exactly [6498343, 6499991]")
check(PKT_MOD > 60 ** L_W, "[C] the packet's prime product exceeds 60^400")
check(set(PRIMES).isdisjoint(PKT_PRIMES),
      "[C] my prime set is disjoint from the packet's")
check(max(PRIMES) < 6998357 and min(PRIMES) > 5999993,
      "[C] disjoint from the res4 [6998357,6999997], res5 [7298209,7299961]"
      " and every earlier set below 6e6")
for name in WORDS:
    st = STS[name]
    check(len(st["trans"]) * max(PRIMES) ** 2 < 2 ** 53,
          "[C] %s exactness bound n*p^2 < 2^53" % name)
print("   %d primes in [%d, %d] (%d bits)"
      % (len(PRIMES), min(PRIMES), max(PRIMES), PMOD.bit_length()), flush=True)

PUB = {
    "W_02": ("0.336786228991910", "0.242404706262352", "+0.048023",
             "+0.048235", "0.000106", "0.000106", "4"),
    "W_18": ("0.333571603143291", "0.242793067744779", "+0.052015",
             "+0.134362", "0.041174", "0.041174", "3"),
    "W_20": ("0.333526345076500", "0.242775323066142", "+0.052024",
             "+0.100563", "0.024269", "0.024269", "3"),
    "W_P": ("0.214198433334861", "0.141374975047731", "-0.031448",
            "+0.028284", "0.029866", "0.029866", "none"),
}
CACHE_DIR = os.environ.get("O5_RES6_AUDIT_CACHE")


def residue_worker(task):
    """All origin residues and W for one word over the given primes.

    The optional cache stores one JSON line per prime; records are re-used
    only after two of them are re-validated against a fresh computation.
    O5_RES6_MAXNEW caps the number of new primes computed per invocation
    (the parent reports an incomplete pass and a rerun resumes).
    """
    name, S, primes = task
    st = setup(S)
    fast = prep_fast(st)
    known = {}
    path = os.path.join(CACHE_DIR, name + ".jsonl") if CACHE_DIR else None
    if path and os.path.exists(path):
        for line in open(path):
            try:
                rec = json.loads(line)
            except ValueError:
                continue
            if rec.get("word") == S:
                known[int(rec["p"])] = rec
        for p in sorted(known)[:2]:
            res, Wp = trace_residues(st, p, fast)
            if Wp != known[p]["W"] or list(map(int, res)) != known[p]["res"]:
                known = {}
                break
    fh = None
    if path:
        os.makedirs(CACHE_DIR, exist_ok=True)
        fh = open(path, "a")
    limit = int(os.environ.get("O5_RES6_MAXNEW", "10**9"))
    budget = limit
    out = {}
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        if budget <= 0:
            continue
        budget -= 1
        res, Wp = trace_residues(st, p, fast)
        out[p] = (res, Wp)
        if fh:
            fh.write(json.dumps({"word": S, "p": int(p), "W": int(Wp),
                                 "res": [int(x) for x in res]}) + "\n")
            fh.flush()
    if fh:
        fh.close()
    return name, out


tC = time.time()
RAW = {}
tasks = [(name, WORDS[name], PRIMES) for name in WORDS]
with cf.ProcessPoolExecutor(max_workers=2) as ex:
    for name, out in ex.map(residue_worker, tasks):
        RAW[name] = out
missing = {name: len([p for p in PRIMES if p not in RAW[name]])
           for name in WORDS}
missing = {name: k for name, k in missing.items() if k}
if missing:
    print("   residue pass incomplete (new primes capped by O5_RES6_MAXNEW):"
          " %s" % missing)
    print("   rerun to resume from the cache")
    sys.exit(3)
print("   residue pass %.1fs" % (time.time() - tC), flush=True)

EXACT = {}
for name in WORDS:
    st = STS[name]
    S = WORDS[name]
    L = st["L"]
    D = []
    for o in range(L):
        x, M = crt([RAW[name][p][0][o] for p in PRIMES], PRIMES, 60 ** L)
        check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^400"
              % (name, o))
        check(0 <= x <= 60 ** L, "[C] %s origin %d: value in range" % (name, o))
        D.append(x)
    Wint, _ = crt([RAW[name][p][1] for p in PRIMES], PRIMES, 60 ** L)
    check(Wint <= 60 ** L, "[C] %s W in its a priori range" % name)
    N = sum(D)
    check(0 <= N <= 60 ** L, "[C] %s 0 <= N <= 60^L" % name)
    check(all(sum(RAW[name][p][0]) % p == N % p for p in PRIMES),
          "[C] %s every prime residue consistent with N" % name)
    P = Fr(N, 60 ** L)
    P0 = Fr(D[0], 60 ** L)
    psi0 = 2 * P0 - P - Fr(1, 10)
    Z = st["Z"]
    MARG = {}
    GVAL = {}
    for r in range(16, L - 15):
        base = Z[r]
        bad = [d for d in range(1, L) if Z[(r - d) % L] != base]
        good = [d for d in range(1, L) if Z[(r - d) % L] == base]
        Brnum = sum(D[d] for d in bad)
        MARG[r] = Fr(N - 2 * Brnum, 60 ** L) - Fr(1, 10)
        GVAL[r] = Fr(sum(D[d] for d in good), 60 ** L)
        check(MARG[r] == psi0 + 2 * GVAL[r],
              "[C] %s r=%d: M_r = Psi_0 + 2 G'_r" % (name, r))
    worst = min(MARG, key=lambda r: MARG[r])
    Tex = min(GVAL.values())
    check(MARG[worst] == psi0 + 2 * Tex,
          "[C] %s min margin = Psi_0 + 2 T_exact" % name)
    Trun = None
    for r in range(16, L - 15):
        s = r
        while Z[(s - 1) % L] == Z[r]:
            s -= 1
        e = r
        while Z[(e + 1) % L] == Z[r]:
            e += 1
        ln = e - s + 1
        j = r - s
        Un = (Fr(sum(D[d] for d in range(1, j + 1)), 60 ** L)
              + Fr(sum(D[-d % L] for d in range(1, ln - j)), 60 ** L))
        check(GVAL[r] >= Un, "[C] %s r=%d: G'_r >= A_j + B_{len-1-j}"
              % (name, r))
        Trun = Un if Trun is None else min(Trun, Un)
    check(Trun <= Tex, "[C] %s T_run <= T_exact" % name)
    check(MARG[worst] >= psi0 + 2 * Trun,
          "[C] %s true margin >= Psi_0 + 2 T_run" % name)
    ex = dict(N=N, D=D, W=Wint, P=P, P0=P0, psi0=psi0, Psi=MARG[worst],
              min_r=worst, T_exact=Tex, T_run=Trun)
    EXACT[name] = ex
    print("   %s: P=%.15f P0=%.15f psi0=%+.9f Psi=%+.9f (r=%d)"
          % (name, float(P), float(P0), float(psi0), float(MARG[worst]),
             worst), flush=True)
    ex["u_star"] = None
    if ex["Psi"] > 0 and 2 * L * ex["Psi"] ** 2 > LN2_HI:
        for uu in range(3, 60):
            if (2 * L * (uu + 2) * ex["Psi"] ** 2
                    >= LN400_HI + (uu + 3) * LN2_HI):
                ex["u_star"] = uu
                break
        check(ex["u_star"] is not None,
              "[C] %s some u >= 3 satisfies the union condition" % name)
        if ex["u_star"] is not None and ex["u_star"] > 3:
            check(2 * L * (ex["u_star"] + 1) * ex["Psi"] ** 2
                  < LN400_LO + (ex["u_star"] + 2) * LN2_LO,
                  "[C] %s u = %d is minimal" % (name, ex["u_star"]))
    ex["RED_pos"] = psi0 > 0
    ex["RED_exact"] = bool(ex["Psi"] > 0 and ex["u_star"] is not None)
    if name == "W_P":
        check(3 * N <= 60 ** L, "[C] W_P P <= 1/3 exactly (below the gate)")
        check(psi0 < 0, "[C] W_P is P_0-poor (Psi_0 < 0)")
        check(ex["u_star"] is None, "[C] W_P has no admissible u")
        check(not ex["RED_exact"], "[C] W_P not in RED_exact")
    else:
        check(3 * N > 60 ** L, "[C] %s P > 1/3 exactly" % name)
        check(psi0 > 0, "[C] %s Psi_0 > 0" % name)
        check(ex["RED_exact"], "[C] %s in RED_exact" % name)
    pP, pP0, ppsi0, pmin, ptrun, ptex, pu = PUB[name]
    check("%.15f" % float(P) == pP, "[C] %s P matches the note" % name)
    check("%.15f" % float(P0) == pP0, "[C] %s P_0 matches the note" % name)
    check("%+.6f" % float(psi0) == ppsi0,
          "[C] %s Psi_0 matches the note" % name)
    check("%+.6f" % float(ex["Psi"]) == pmin,
          "[C] %s Psi matches the note" % name)
    check("%.6f" % float(Trun) == ptrun,
          "[C] %s T_run matches the note" % name)
    check("%.6f" % float(Tex) == ptex,
          "[C] %s T_exact matches the note" % name)
    check(("none" if ex["u_star"] is None else str(ex["u_star"])) == pu,
          "[C] %s u* matches the note" % name)
print("   [C] %.1fs" % (time.time() - tC), flush=True)
stamp("[C] done")


# ------------------------------------------------ [D] exact S_sum / Phi
print("== [D] exact S_sum / Phi by my own 31-window DP")


def hit_prob(st, sigma, cache):
    """P[hit at origin sigma] exactly, by a 31-position AC DP over 60^31.

    A hit at sigma is a window [t, t+15] = W_j with t+j = sigma, i.e. t in
    [sigma-15, sigma] and anchor j = sigma-t.  The DP scans the 31 truth
    positions sigma-15..sigma+15 in Z coordinates and forbids completing a
    hit at sigma only in the last 16 steps.
    """
    L = st["L"]
    Zi = st["Z"]
    key = "".join(Zi[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans = st["trans"]
    outs = st["outs"]
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        a = key[step]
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
                    ndp[nv] += base * (57 if ci == ALPH.index(a) else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == ALPH.index(a) else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 1) / Fr(60) ** 31
    cache[key] = val
    return val


for name in WORDS:
    st = STS[name]
    L = st["L"]
    cache = {}
    S_sum = Fr(0)
    fl = hit_prob(st, 0, cache)
    check(fl == P_LOC, "[D] %s f(0) = p_loc exactly" % name)
    for sig in range(1, L):
        S_sum += hit_prob(st, sig, cache)
    Phi = P_LOC - S_sum - Fr(1, 10)
    ex = EXACT[name]
    ex["S_sum"] = S_sum
    ex["Phi"] = Phi
    print("   %s: S_sum = %.9f  Phi = %+.9f" % (name, float(S_sum),
                                                 float(Phi)))
    check(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
          "[D] %s 2P_0 - P - 1/10 >= Phi" % name)
    check(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi" % name)
    check(ex["P0"] >= ex["P"] - (1 - P_LOC),
          "[D] %s P_0 >= P - (1 - p_loc)" % name)
    check(0 <= ex["P0"] <= min(ex["P"], P_LOC),
          "[D] %s 0 <= P_0 <= min(P, p_loc)" % name)
    check(Phi < 0, "[D] %s Phi < 0" % name)
    check(ex["psi0"] - Phi > Fr(2, 5),
          "[D] %s joint-law slack Psi_0 - Phi > 0.4" % name)
    check(ex["P"] < C_THR, "[D] %s P < c" % name)
    check(Phi < ex["P"] - C_THR < ex["psi0"],
          "[D] %s Phi < P - c < Psi_0" % name)
    ex["RED"] = False       # Phi < 0 on every word
    ex["RES2"] = (not ex["RED"]) and ex["P"] > Fr(1, 3)
    ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
    check(not ex["RES3"], "[D] %s is not in RES'''" % name)
    if name == "W_P":
        check(not ex["RES2"], "[D] W_P not in RES'' (P <= 1/3)")
    else:
        check(ex["RES2"], "[D] %s in RES''" % name)
    print("       RED=%s  RES''=%s  RED_exact=%s  RES'''=%s  (u*=%s)"
          % (ex["RED"], ex["RES2"], ex["RED_exact"], ex["RES3"],
             ex["u_star"]))
stamp("[D] done")


# ------------------------------------------------ [E] note text
print("== [E] note text and gap map")
import pathlib
NOTE = pathlib.Path(__file__).with_name("x10-o5-res6-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[E] note x10-o5-res6-506.md exists")
check(MAP.exists(), "[E] gap map exists")
if NOTE.exists():
    _t = NOTE.read_text()
    check("O5 stays **OPEN**" in _t, "[E] note keeps O5 OPEN")
    check("verify_506_x10_o5_res6.py" in _t, "[E] note cites its verifier")
    check("RES'''" in _t, "[E] note addresses RES'''")
    for name in EXACT:
        ex = EXACT[name]
        check("%.15f" % float(ex["P"]) in _t,
              "[E] note displays the exact P of %s" % name)
        check("%.15f" % float(ex["P0"]) in _t,
              "[E] note displays the exact P_0 of %s" % name)
        check("%+.6f" % float(ex["Psi"]) in _t,
              "[E] note displays the exact minimum margin of %s" % name)
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-res6-506.md" in _m, "[E] gap map cites the res6 note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[E] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
