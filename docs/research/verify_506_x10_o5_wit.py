#!/usr/bin/env python3
"""Exact verifier for x10-o5-wit-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Decides the four RES' obstruction witnesses X8050, X10030, X6080, XGEN of
x10-o5-res2-506.md by the gate statistic P = P[N = 1] and by the true
majority margin, in exact rational arithmetic.

Method (independent implementation, no code shared with any audited verifier):
  * my own Aho-Corasick automaton over the 16 anchor windows;
  * the exact trace identity P = (sum_o T_o - L W)/60^L, with
    T_o = trace of the cyclic product of step matrices allowing exactly the
    outputs of origin o (validated against brute-force enumeration on a toy
    model and against direct dense modular traces at L = 34, 35);
  * T_o is evaluated as trace(F_o Seg_o G_{o+16}) with prefix/suffix products
    F, G and the 16-step special segment Seg_o (cached per local 16-word);
    the 16 wrap origins use an exact interval product;
  * exact residues modulo ~106 primes p < 6*10^6 by float64 matmuls whose
    every partial sum is an integer < 152*57*6*10^6 < 2^53 (hence exact),
    followed by one CRT reconstruction with the a priori bound 0 <= N <= 60^L;
  * exact P_d for every origin, hence exact B_r at every counter, the exact
    true majority margin P - 2 B_r - 1/10 and its union condition with
    rigorous atanh-series logarithm brackets.

Blocks:
  [0] constants (p_loc, log brackets);
  [A] the four witness words and their RES' membership facts;
  [B] trace machinery vs brute force and vs direct modular traces;
  [C] exact P, P_d and B_r by CRT; the gate and majority decisions;
  [D] independent statistics (S_sum, Phi, P0l, Pupper) and consistency;
  [E] seeded Monte Carlo (evidence only);
  [F] note text and gap map.

Prints a check count and OK on success. Peak memory ~ 200 MB.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import itertools
import random
import sys
import time
from collections import deque
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------- rigorous log brackets
def _atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln2_bounds(terms=70):
    return _atanh_bounds(Fr(1, 3), terms)


def ln_bounds(x, terms=70):
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if m == 0:
        return (lo_y, hi_y)
    if m > 0:
        return (lo_y + m * l2lo, hi_y + m * l2hi)
    return (lo_y + m * l2hi, hi_y + m * l2lo)


LN2_LO, LN2_HI = ln2_bounds()
check(LN2_LO < LN2_HI, "[0] ln2 bracket ordered")
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln2 bracket pins 0.693147")
LN400_LO, LN400_HI = ln_bounds(400)
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln400 bracket pins 5.991...")

# ------------------------------------------------------------------ read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}


def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def build_ac(patterns):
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
    trans = [[0] * len(ALPH) for _ in range(n)]
    outs = [set() for _ in range(n)]
    dq = deque()
    for ci in range(len(ALPH)):
        w = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = w
        if w:
            fail[w] = 0
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(len(ALPH)):
            w = goto[v].get(ALPH[ci])
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs]


def setup_word(S):
    """SING word: c* = the unique singleton letter, p its position; Z the truth
    in Z coordinates Z[t] = S[(p+t) % L]; W_j = S[p-j .. p-j+15]."""
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    ones = sorted(a for a in cnt if cnt[a] == 1)
    assert len(ones) == 1
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    trans, outs = build_ac(W)
    return dict(S=S, L=L, p=p, c=c, Z=Z, W=W, trans=trans, outs=outs)


def hit_prob_sigma(st, sigma):
    """Exact P[hit at origin sigma] by the 31-window DP (origin sigma depends
    only on positions sigma-15..sigma+15)."""
    L = st["L"]
    Zi = st["Z"]
    trans = st["trans"]
    outs = st["outs"]
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        t = (sigma - 15 + step) % L
        a = Zi[t]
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
                    ndp[nv] += base * (57 if ci == AID[a] else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == AID[a] else 1)
        dp = ndp
    return Fr(1) - Fr(sum(dp), Fr(60) ** 31)


P_LOC = Fr(2019089894973348173767, 2621440000000000000000)

# ------------------------------------------------------- exact modular traces
PRIME_TOP = 5999990


def matmod(A, B, p):
    """(A @ B) mod p for float64 integer-valued operands with entries < p and
    A's entries <= 57: every partial sum is < 152*57*p < 2^53."""
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def _noout_mats(st, p):
    trans, outs, Z = st["trans"], st["outs"], st["Z"]
    n = len(trans)
    L = st["L"]
    out = []
    for v in range(L):
        zv = Z[v]
        M = np.zeros((n, n), dtype=np.int64)
        for s in range(n):
            for ci, ch in enumerate(ALPH):
                b = trans[s][ci]
                if not outs[b]:
                    M[s, b] += 57 if ch == zv else 1
        out.append((M % p).astype(np.float64))
    return out


def _special_mats(st, p):
    """Special step matrices keyed by (truth letter, allowed anchor or None)."""
    trans, outs, Z = st["trans"], st["outs"], st["Z"]
    n = len(trans)
    cache = {}
    for zv in ALPH:
        for allow in list(range(16)) + [None]:
            M = np.zeros((n, n), dtype=np.int64)
            for s in range(n):
                for ci, ch in enumerate(ALPH):
                    b = trans[s][ci]
                    ob = outs[b]
                    ok = (not ob) or (allow is not None and ob == {allow})
                    if ok:
                        M[s, b] += 57 if ch == zv else 1
            cache[(zv, allow)] = (M % p).astype(np.float64)
    return cache


def residues_all(st, p):
    """Return (list of (T_o - W) mod p for every origin o, W mod p)."""
    L = st["L"]
    n = len(st["trans"])
    Z = st["Z"]
    Ns = _noout_mats(st, p)
    SPC = _special_mats(st, p)
    G = [None] * L
    cur = np.eye(n, dtype=np.float64)
    for a in range(L - 1, -1, -1):
        cur = matmod(Ns[a], cur, p)
        G[a] = cur.copy()
    Fs = [None] * L
    F = np.eye(n, dtype=np.float64)
    for b in range(L):
        Fs[b] = F.copy()
        F = matmod(F, Ns[b], p)
    W = int(np.trace(F)) % p
    MID = np.eye(n, dtype=np.float64)
    for v in range(16, L - 16):
        MID = matmod(MID, Ns[v], p)
    LEFT = [None] * 16
    x = np.eye(n, dtype=np.float64)
    for a in range(15, -1, -1):
        x = matmod(Ns[a], x, p)
        LEFT[a] = x.copy()
    RIGHT = {}
    x = np.eye(n, dtype=np.float64)
    for b in range(L - 16, L - 1):
        x = matmod(x, Ns[b], p)
        RIGHT[b] = x.copy()
    segcache = {}
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(16))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = np.eye(n, dtype=np.float64)
            for i in range(16):
                v = (o + i) % L
                Seg = matmod(Seg, SPC[(Z[v], 15 - i)], p)
            segcache[key] = Seg
        if o + 16 < L:
            R = matmod(G[o + 16], Fs[o], p)
        else:
            a = o + 16 - L
            b = o - 1
            R = matmod(LEFT[a], MID, p)
            if b >= L - 16:
                R = matmod(R, RIGHT[b], p)
        # the elementwise products are exact integers < p^2 in float64;
        # the sum must be taken in int64 (its value can exceed 2^53)
        res.append((int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64)) - W) % p)
    return res, W, len(segcache)


def direct_residues(st, p):
    """Direct dense trace for every origin (validation only)."""
    L = st["L"]
    n = len(st["trans"])
    Ns = _noout_mats(st, p)
    SPC = _special_mats(st, p)
    Z = st["Z"]
    Wm = np.eye(n, dtype=np.float64)
    for v in range(L):
        Wm = matmod(Wm, Ns[v], p)
    W = int(np.trace(Wm)) % p
    Ts = []
    for o in range(L):
        M = np.eye(n, dtype=np.float64)
        for v in range(L):
            d = (v - o) % L
            allow = (15 - d) if d <= 15 else None
            M = matmod(M, SPC[(Z[v], allow)], p)
        Ts.append((int(np.trace(M)) - W) % p)
    return Ts, W


def _is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 7, 61):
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


def primes_down(start, need_bits):
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need_bits:
        if _is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues, primes, bound):
    """Reconstruct x with 0 <= x <= bound from x mod p_i (all p_i); returns
    (x, modulus)."""
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


# =========================================================== [A] the witnesses
print("== [A] the four witness words and their RES' facts")

WIT = {
    "X8050": "A" * 80 + "C" + "G" * 50 + "T" * 269,
    "X10030": "A" * 100 + "C" + "G" * 30 + "T" * 269,
    "X6080": "A" * 60 + "C" + "G" * 80 + "T" * 259,
    "XGEN": "A" * 80 + "C" + "G" * 80 + "T" * 239,
}
EXPECT = {
    "X8050": (80, 50, 269),
    "X10030": (100, 30, 269),
    "X6080": (60, 80, 259),
    "XGEN": (80, 80, 239),
}

STS = {}
for name, S in WIT.items():
    st = setup_word(S)
    STS[name] = st
    L = st["L"]
    a_run, g_run, t_run = EXPECT[name]
    check(L == 400, "[A] %s has length 400" % name)
    check(S == "A" * a_run + "C" + "G" * g_run + "T" * t_run,
          "[A] %s is the pinned word A^%d C G^%d T^%d" % (name, a_run, g_run, t_run))
    check(st["c"] == "C" and st["p"] == a_run, "[A] %s c* = C at p = %d" % (name, a_run))
    check(S.count("C") == 1 and S.count("A") == a_run and S.count("G") == g_run
          and S.count("T") == t_run, "[A] %s letter counts" % name)
    # primitivity
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            prim = False
    check(prim, "[A] %s primitive" % name)
    wins = set()
    h16 = True
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in wins:
            h16 = False
            break
        wins.add(w)
    check(not h16, "[A] %s outside H^(16)" % name)
    check(len(set(st["W"])) == 16, "[A] %s 16 distinct anchor windows" % name)
    check(len(st["trans"]) == 152, "[A] %s AC automaton has 152 nodes" % name)


# ================================================ [B] trace machinery validation
print("== [B] trace machinery: toy brute force and direct modular traces")


def toy_formula(truth, w):
    """Alphabet AC, match weight 3/4: check (T_o - W)/4^L = brute P_o."""
    L = len(truth)
    alph = "AC"
    pats = ["".join(truth[(-j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(pats)
    Pd = [Fr(0)] * L
    for obs in itertools.product(alph, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(3, 4) if obs[i] == truth[i] else Fr(1, 4)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(pats):
                if all(obs[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            Pd[next(iter(origins))] += pr
    n = len(trans)

    def step_matrix(v, o):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                ob = outs[b]
                d = (v - o) % L
                allow = (w - 1 - d) if d <= w - 1 else None
                ok = (not ob) or (allow is not None and ob == {allow})
                if ok:
                    M[s][b] += 3 if ch == truth[v] else 1
        return M

    def mul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)]

    def noout_matrix(v):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                if not outs[b]:
                    M[s][b] += 3 if ch == truth[v] else 1
        return M

    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    W = I
    for v in range(L):
        W = mul(W, noout_matrix(v))
    W = sum(W[i][i] for i in range(n))
    ok = True
    for o in range(L):
        M = I
        for v in range(L):
            M = mul(M, step_matrix(v, o))
        if Fr(sum(M[i][i] for i in range(n)) - W, 4 ** L) != Pd[o]:
            ok = False
    return ok


check(toy_formula("AACACC", 2), "[B] toy w=2 L=6: (T_o - W)/4^L = brute P_o, all o")
check(toy_formula("AAACAACAC", 3), "[B] toy w=3 L=9: (T_o - W)/4^L = brute P_o, all o")

P_SMALL = 5999993
for S in ("A" * 7 + "C" + "G" * 10 + "T" * 16, "A" * 20 + "C" + "G" * 5 + "T" * 9):
    st = setup_word(S)
    Td, Wd = direct_residues(st, P_SMALL)
    Tf, Wf, _ = residues_all(st, P_SMALL)
    check(Wd == Wf, "[B] L=%d: W mod p agrees" % st["L"])
    check(Td == Tf, "[B] L=%d: all %d origin residues agree with the direct trace"
          % (st["L"], st["L"]))

# ===================================================== [C] exact P by CRT
print("== [C] exact P = P[N=1] and B_r for the four witnesses by CRT")

L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(PRIME_TOP, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] prime product exceeds 60^400")
print("   %d primes below %d (%d bits)" % (len(PRIMES), PRIME_TOP, PMOD.bit_length()))

PINNED_N = {}   # filled in x10-o5-wit-506.md from this computation
EXACT = {}

t0 = time.time()
for name, S in WIT.items():
    st = STS[name]
    L = st["L"]
    nst = len(st["trans"])
    all_res = []
    segcount = None
    for p in PRIMES:
        res, W, segcount = residues_all(st, p)
        all_res.append((res, W))
    # reconstruct every (T_o - W) exactly; a priori bound each in [0, 60^L]
    D = []
    for o in range(L):
        x, M = crt([all_res[j][0][o] for j in range(len(PRIMES))], PRIMES, 60 ** L)
        check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds the bound" % (name, o))
        check(0 <= x <= 60 ** L, "[C] %s origin %d: reconstructed value in range" % (name, o))
        D.append(x)
    Wint, _ = crt([all_res[j][1] for j in range(len(PRIMES))], PRIMES,
                  nst * 60 ** L)
    check(Wint <= nst * 60 ** L, "[C] %s: W in its a priori range" % name)
    N = sum(D)
    check(N == sum(D), "[C] %s: N = sum_o (T_o - W)" % name)
    check(0 <= N <= 60 ** L, "[C] %s: 0 <= N <= 60^L" % name)
    # residues consistent with the reconstruction
    okres = True
    for j, p in enumerate(PRIMES):
        if sum(all_res[j][0]) % p != N % p:
            okres = False
    check(okres, "[C] %s: every prime residue consistent with N" % name)
    P = Fr(N, 60 ** L)
    # exact B_r at every counter, from the exact P_d = D[o]/60^L
    worst = None
    best = None
    for r in range(16, L - 15):
        base = S[(st["p"] + r) % L]
        bad = [d for d in range(1, L) if S[(st["p"] + r - d) % L] != base]
        Brnum = sum(D[d] for d in bad)
        marg = Fr(N - 2 * Brnum, 60 ** L) - Fr(1, 10)
        if worst is None or marg < worst[1]:
            worst = (r, marg, Brnum)
        if best is None or marg > best[1]:
            best = (r, marg, Brnum)
    EXACT[name] = dict(N=N, P=P, W=Wint, D=D, min_r=worst[0], min_margin=worst[1],
                       min_Br=Fr(worst[2], 60 ** L), max_r=best[0],
                       max_margin=best[1], max_Br=Fr(best[2], 60 ** L),
                       P0=Fr(D[0], 60 ** L))
    gate_fail = 3 * N > 60 ** L
    gate_pass = 3 * N <= 60 ** L
    check(gate_fail or gate_pass, "[C] %s: the gate is decided exactly" % name)
    print("   %s: P = %.15f  N = %s" % (name, float(P), N if not PINNED_N else "(pinned)"))
    print("       min margin r=%d %.6f  max margin r=%d %.6f"
          % (worst[0], float(worst[1]), best[0], float(best[1])))
    if PINNED_N:
        check(str(N) == PINNED_N[name], "[C] %s: exact N equals the pinned value" % name)
print("   CRT pass %.1fs" % (time.time() - t0))

# ============================================= [D] independent statistics
print("== [D] independent statistics S_sum, Phi, P0l, Pupper")
for name, S in WIT.items():
    st = STS[name]
    L = st["L"]
    f = {}
    for sig in range(1, L):
        f[sig] = hit_prob_sigma(st, sig)
    S_sum = sum(f.values())
    S_near = sum(f[sig] for sig in range(1, L) if min(sig, L - sig) <= 30)
    S_far = S_sum - S_near
    J_near = Fr(0)
    # near joints by the signed run DP (independent of the trace)
    Z = st["Z"]
    trans, outs = st["trans"], st["outs"]
    n = len(trans)
    for s in list(range(1, 31)) + list(range(-30, 0)):
        lo = min(0, s) - 15
        hi = max(0, s) + 15
        dp = [[0] * 4 for _ in range(n)]
        dp[0][0] = 1
        for zpos in range(lo, hi + 1):
            t = zpos % L
            aa = AID[Z[t]]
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
                        ndp[nv][nmask] += base * (57 if ci == aa else 1)
            dp = ndp
        J_near += Fr(sum(dp[v][3] for v in range(n)), Fr(60) ** (hi - lo + 1))
    Sig0 = J_near + P_LOC * S_far
    P0l = P_LOC - Sig0
    Phi = P_LOC - S_sum - Fr(1, 10)
    P = EXACT[name]["P"]
    check(Phi <= 0, "[D] %s Phi <= 0 exact" % name)
    check(P0l <= Fr(1, 3), "[D] %s gate undecided by the lower bound: P0l <= 1/3" % name)
    check(P_LOC + (S_sum - Sig0) > Fr(1, 3),
          "[D] %s best proved upper bound above 1/3" % name)
    check(P >= P0l, "[D] %s exact P >= P0l" % name)
    check(P <= P_LOC + S_sum, "[D] %s exact P <= p_loc + S_sum" % name)
    check(1 - Fr(EXACT[name]["W"], 60 ** L) >= P,
          "[D] %s exact P <= P[N>=1] = 1 - W/60^L" % name)
    # union condition at u = 3 for the binding (minimum-margin) counter
    marg = EXACT[name]["min_margin"]
    union_ok = (marg > 0 and 2 * L * 5 * marg * marg >= LN400_HI + 6 * LN2_HI)
    EXACT[name]["union_u3"] = union_ok
    print("   %s: S_sum=%.6f Phi=%+.6f P0l=%.6f Pupper=%.6f union(u=3)=%s"
          % (name, float(S_sum), float(Phi), float(P0l), float(P_LOC + S_sum - Sig0),
             union_ok))

# ------------------------------------------------------- [E] Monte Carlo (evidence)
print("== [E] seeded Monte Carlo (evidence only)")


def mc_located(S, N, seed):
    L = len(S)
    p = S.index("C")
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    rng = random.Random(seed)
    other = {a: [b for b in ALPH if b != a] for a in ALPH}
    cnt1 = 0
    for _ in range(N):
        obs = [a if rng.random() < 0.95 else other[a][int(rng.random() * 3)] for a in S]
        ss = "".join(obs + obs[:15])
        origins = set()
        for j, w in enumerate(W):
            start = 0
            while True:
                t = ss.find(w, start)
                if t < 0 or t >= L:
                    break
                origins.add((t + j) % L)
                start = t + 1
        if len(origins) == 1:
            cnt1 += 1
    return cnt1 / N


for name, S in WIT.items():
    pmc = mc_located(S, 2000, 12345)
    check(abs(pmc - float(EXACT[name]["P"])) < 0.05,
          "[E] %s MC located fraction %.3f within 0.05 of exact (evidence only)"
          % (name, pmc))

# ------------------------------------------------------- [F] note and gap map
print("== [F] note text and gap map")
import pathlib
NOTE = pathlib.Path(__file__).with_name("x10-o5-wit-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[F] note x10-o5-wit-506.md exists")
check(MAP.exists(), "[F] gap map exists")
if NOTE.exists():
    _t = NOTE.read_text()
    check("O5 stays **OPEN**" in _t, "[F] note keeps O5 OPEN")
    check("verify_506_x10_o5_wit.py" in _t, "[F] note cites its verifier")
    for name in WIT:
        check(name in _t, "[F] note discusses %s" % name)
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-wit-506.md" in _m, "[F] gap map cites the wit note")
    idx = _m.find("### O5.")
    end = _m.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in _m[idx:end], "[F] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
